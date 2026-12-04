"""Regression tests for the compiled release command, with no model or account."""
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from reply_codex import SealedDiscoveryAttempt, ask as ask_sealed, record_excerpt, search_records
from reply_closeout_note import question_groups, render
from reply_facts import apply_citations, citation_task
from reply_inventory import eligible as inventory_eligible, requirements as inventory_requirements
from reply_scope import DRAFT_SOURCE, scope_data
from reply_scope import scope_reading_schema
from reply_round_plan import apply_plan, planning_request
from reply_ownership import apply_presentation, bind_round_prompts, eligible_choices, numbered_sections, question_occurrences, render_round_rows
from reply_history import consolidate_closeouts, import_pages, linked_procedures, merge_exports, repair_source_roles
from reply_history import apply_closeout_evidence, closeout_evidence, confirmations_with_owner_sources
from reply_gate import LEDGER, Blocks, active_items, audit_reason, continue_from, correction_subset, current_explanations, extend_register, local_edit_ok, merge_correction, merge_redundant_duties, rule_reading_schema, run, save
from reply_gate import BLOCK_READING, finding_schema
from reply_closeout_note import eligible as compact_note_allowed, resuming_closeouts
from reply_ownership import requested_choices
from reply_ownership import complete_round_prompts


BINARY = Path(os.environ.get("LANGLIB", Path(__file__).resolve().parents[1] / ".lake/build/bin" /
                             ("langlib.exe" if os.name == "nt" else "langlib")))


class ReleaseTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.context = {"messages": [
            {"id": "u1", "role": "user", "text": "How are late arrivals handled? Leave seating open."},
            {"id": "p1", "role": "assistant", "text": "Balcony seating would be possible."}], "carry": []}
        self.items = [
            {"id": "arrival", "kind": "question", "need": "Explain the late-arrival procedure.",
             "sources": [{"source": "u1", "quote": "late arrivals"}]},
            {"id": "seats", "kind": "decision", "need": "Keep the seating decision with the owner.",
             "sources": [{"source": "u1", "quote": "Leave seating open."}]}]
        for item in self.items:
            item["alternatives"] = []
            item["guards"] = []
            item["usable"] = False
        self.ledger = {"items": self.items, "lastTurn":[
            {"text":"How are late arrivals handled?", "items":["arrival"]},
            {"text":"Leave seating open.", "items":["seats"]}]}
        self.draft = "The usher waits for the interval.\r\nSeating is still open.\r\n"
        self.rows = [
            {"id": "arrival", "status": "answered", "quotes": ["usher waits for the interval"],
             "authority": [], "reason": "Names the person and time."},
            {"id": "seats", "status": "open", "quotes": ["Seating is still open."],
             "authority": [], "reason": "Preserves the explicit deferral."}]
        self.reading = {"findings": self.rows, "unlisted": []}

    def inputs(self):
        ctx, reg, draft, receipt = (self.root / n for n in ("context.json","ledger.json","draft.md","receipt.json"))
        save(ctx, self.context)
        save(reg, self.ledger)
        draft.write_bytes(self.draft.encode())
        save(receipt, {"context": self.context, "ledger": self.ledger, "draft": self.draft, "review": self.reading})
        return [ctx,reg,draft,receipt]

    def release(self, paths=None):
        return subprocess.run([str(BINARY), "reply-release", *(paths or self.inputs())], capture_output=True)

    def held(self, code):
        p = self.release()
        self.assertEqual(p.returncode, 1, p.stderr)
        self.assertEqual(p.stdout, b"")
        self.assertIn(code, [x["code"] for x in json.loads(p.stderr)["issues"]])

    def test_release_exact_crlf_bytes(self):
        p = self.release()
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(p.stdout, self.draft.encode())

    def test_handoff_check_binds_scope_to_owner_and_the_exact_recipient_document(self):
        messages=[{"id":"owner","role":"user","text":"Keep a copy of the sample packet for reference."},
                  {"id":"proposal","role":"assistant","text":"Put the sample in our published handbook."}]
        ctx={"messages":messages,"observations":[{"id":"memo","role":"observation","text":"Publish it as the handbook.",
                                                 "scopeTarget":True}]}
        draft="The recipient should publish the sample as our handbook.\r\n"
        payload,sources,targets=scope_data(ctx,draft)
        self.assertEqual(set(targets),{DRAFT_SOURCE,"memo"})
        self.assertEqual(payload["ownerMessages"][0]["text"],messages[0]["text"])
        context_file=self.root/"context.json";path=self.root/"handoff.md";record=self.root/"scope.json"
        save(context_file,ctx);path.write_bytes(draft.encode())
        def inspect(rows,cmd="reply-scope-check"):
            save(record,{"context":ctx,"draft":draft,"findings":rows})
            return subprocess.run([str(BINARY),cmd,context_file,path,record],capture_output=True)
        finding={"target":{"source":DRAFT_SOURCE,"quote":"publish the sample as our handbook"},
                 "owner":{"source":"owner","quote":"for reference"},"supported":"Keep a reference.",
                 "overreach":"Publishing was an assistant proposal.","correction":"Record publication as open.",
                 "affectedRecord":{"source":"memo","quote":"Publish it as the handbook."},
                 "reference":[{"source":"proposal","quote":"our published handbook"}]}
        self.assertEqual(json.loads(inspect([finding]).stdout)["issues"][0]["code"],"scope-gap")
        self.assertEqual(inspect([finding],"reply-scope-release").stdout,b"")
        wrong=dict(finding,owner={"source":"proposal","quote":"our published handbook"})
        self.assertEqual(json.loads(inspect([wrong]).stdout)["issues"][0]["code"],"scope-reading")
        self.assertEqual(inspect([],"reply-scope-release").stdout,draft.encode())
        path.write_bytes((draft+"Changed after review.").encode())
        self.assertEqual(json.loads(inspect([]).stdout)["issues"][0]["code"],"stale-review")

    def test_scope_reading_preserves_the_marked_outputs_and_the_proposal_answered_by_yes(self):
        from reply_gate import INSTRUCTION_SCOPE
        draft="Publish the reference copy as the handbook."
        owner={"id":"u","role":"user","text":"Sure."}
        proposal={"id":"a","role":"assistant","text":"Shall I keep one copy for reference?"}
        record={"id":"note","role":"observation","text":"Publish the copy."}
        ctx={"messages":[proposal,owner],"observations":[record]}
        payload,_,targets=scope_data(ctx,draft)
        shape=scope_reading_schema(INSTRUCTION_SCOPE,targets,payload["ownerMessages"])["properties"]["findings"]["items"]["properties"]
        self.assertEqual(shape["target"]["properties"]["source"]["enum"],[DRAFT_SOURCE])
        self.assertEqual(shape["affectedRecord"]["properties"]["source"]["enum"],[""])
        self.assertEqual(shape["owner"]["properties"]["source"]["enum"],["u"])
        self.assertNotIn("enum",shape["reference"]["items"]["properties"]["source"])
        paths=[self.root/name for name in ("context.json","proposed.md","scope.json")]
        paths[1].write_bytes(draft.encode())
        support={"source":"note","quote":record["text"]}
        finding={"target":{"source":DRAFT_SOURCE,"quote":draft},"owner":{"source":"u","quote":"Sure."},
                 "supported":"Keep a reference.","overreach":"Publication is an extra commitment.",
                 "correction":"Describe the sample as a reference only.","affectedRecord":{"source":"","quote":""},
                 "reference":[support]}
        def verdict(actual,reviewed):
            save(paths[0],actual)
            save(paths[2],{"context":reviewed,"draft":draft,"findings":[finding]})
            p=subprocess.run([BINARY,"reply-scope-check",*paths],capture_output=True)
            return json.loads(p.stdout)["issues"][0]["code"]
        self.assertEqual(verdict(ctx,ctx),"scope-reading")
        finding["reference"].append({"source":"a","quote":proposal["text"]})
        self.assertEqual(verdict(ctx,ctx),"scope-gap")
        finding["affectedRecord"]=support
        self.assertEqual(verdict(ctx,ctx),"scope-reading")
        marked=dict(ctx,observations=[dict(record,scopeTarget=True)])
        self.assertEqual(verdict(marked,ctx),"stale-review")
        self.assertEqual(verdict(marked,marked),"scope-gap")

    def test_rule_reading_constrains_names_and_preserves_only_redundant_duty_evidence(self):
        rules = [{"id":"handoff","duties":[{"id":"next-step","requirement":"Give the next step."}]}]
        application = {"rule":"handoff","applies":True,"reason":"The project continues.",
                       "sources":[{"source":"a","quote":"handoff"}]}
        detail = dict(application, rule="next-step", sources=[{"source":"b","quote":"when we resume"}])
        shape = rule_reading_schema(LEDGER,"applications",rules)["properties"]["applications"]
        self.assertEqual(shape["items"]["properties"]["rule"]["enum"],["handoff"])
        self.assertEqual(shape["minItems"],shape["maxItems"])
        result = merge_redundant_duties({"applications":[detail,application]},rules)["applications"]
        self.assertEqual(result,[dict(application,sources=application["sources"]+detail["sources"])])
        opposed=dict(detail,applies=False)
        self.assertEqual(merge_redundant_duties({"applications":[application,opposed]},rules)["applications"],[application,opposed])
        self.assertEqual(merge_redundant_duties({"applications":[detail]},rules)["applications"],[detail])

    def test_missing_options_in_a_resumed_round_do_not_disable_its_scope_check(self):
        ledger={"items":self.items, "applications":[{"rule":r,"applies":True} for r in
                    ("continuing-decisions","named-workflow")]}
        self.assertTrue(audit_reason(ledger,self.context["messages"]))
        self.assertFalse(audit_reason(ledger,[self.context["messages"][0]]))
        self.assertFalse(audit_reason(dict(ledger,items=self.items[:1]), self.context["messages"]))

    def test_link_query_marks_and_the_question_after_a_link_keep_distinct_positions(self):
        text='You asked “What fits?” See [offers](https://example.test/list?q=x) and <https://example.test/a?b=c>. Which works?'
        syntax,prose=question_occurrences(text)
        self.assertEqual([q["number"] for q in syntax],[2,3])
        self.assertEqual([q["number"] for q in prose],[1,4])
        self.assertTrue(prose[0]["after"].startswith('”'))
        self.assertTrue(prose[-1]["before"].endswith("Which works"))

    def test_explicit_numbered_owner_round_requires_each_open_choice_to_be_answerable(self):
        self.context["messages"].append({"id":"request","role":"user","text":"Give all choices and a recommendation for each."})
        self.ledger["lastTurn"]=[{"text":"Give all choices and a recommendation for each.","items":["arrival","seats"]}]
        self.ledger["ownerRound"]={"source":"request","quote":"Give all choices"}
        for item in self.items:item["kind"]="decision"
        for row in self.rows:row["status"]="open"
        self.reading.update(ballotInspected=True,questions=[],roundPrompts=[])
        self.draft+="\n\nYou can accept all the recommendations."
        self.held("gap")
        rows=[{"topics":["arrival"],"question":"Should late guests enter at the interval?","decisionContext":"I recommend the interval to avoid interrupting."},
              {"topics":["seats"],"question":"Should we reserve the rear seats?","decisionContext":"I recommend the rear row because it is near the entrance."}]
        slate=render_round_rows(rows,["arrival","seats"])
        self.draft=slate+"\n\n"+self.draft
        self.reading["questions"]=[{"number":i+1,"audience":"owner","topics":row["topics"],"reason":"Requested choice."} for i,row in enumerate(rows)]
        prompts=[{"section":i+1,"topics":row["topics"],"question":row["question"]} for i,row in enumerate(rows)]
        self.reading["roundPrompts"]=bind_round_prompts(prompts,numbered_sections(self.draft),["arrival","seats"])
        self.assertEqual(self.release().returncode,0)
        with self.assertRaises(ValueError):
            bind_round_prompts([dict(prompts[0],section=2)],numbered_sections(self.draft),["arrival","seats"])
        self.ledger["ownerRound"]={"source":"p1","quote":"Balcony seating would be possible."}
        self.held("round-authority")

    def test_citation_recheck_cannot_turn_an_assistant_stock_claim_into_independent_evidence(self):
        ctx={"messages":[{"id":"u","role":"user","text":"Can I order the hinged holder?"},
                         {"id":"a","role":"assistant","text":"The hinged holder is in stock."},
                         {"id":"catalog","role":"record","text":"Item 37 is the hinged holder."}]}
        n={"id":"offers","guards":[{"id":"available","purpose":"access","test":"Available to order"}]}
        fact={"id":"available","truth":"yes","support":[{"source":"catalog","quote":"hinged holder"},
                                                       {"source":"a","quote":"in stock"}]}
        claim="The hinged holder is in stock."
        f={"id":"offers","status":"answered","candidates":[{"name":"Holder 37","status":"qualifies","passage":claim,"checks":[fact]}]}
        review={"findings":[f]}
        task=citation_task(ctx,{"items":[n]},review,[{"code":"fact-source","item":"offers"}],claim)
        request,records,locations=task
        self.assertEqual([x["source"] for x in request["eligibleSources"]],["u","catalog"])
        corrected={"checks":[{"slot":1,"truth":"unknown","support":[],"unsupportedClaim":claim,"reason":"The catalog shows identity only."}]}
        after=apply_citations(review,corrected,request,records,locations)
        self.assertEqual(after["findings"][0]["status"],"gap")
        self.assertEqual(after["findings"][0]["candidates"][0]["checks"][0]["truth"],"unknown")
        self.assertEqual(review["findings"][0]["status"],"answered")
        corrected["checks"][0].update(truth="yes",support=[{"sourceNumber":2,"quote":"in stock"}])
        with self.assertRaises(ValueError):
            apply_citations(review,corrected,request,records,locations)

    def test_delegating_a_choice_preserves_a_current_factual_question_about_the_result(self):
        self.context["messages"] += [{"id":"asked","role":"assistant","text":"Which desk should the usher use?"},
            {"id":"owner","role":"user","text":"The usher can choose. When will late guests actually enter?"},
            {"id":"terms","role":"record","text":"The usher admits waiting guests during the interval."}]
        self.items[0]["sources"].append({"source":"terms","quote":"during the interval"})
        prior={"id":"arrival","raised":{"source":"asked","quote":"Which desk should the usher use?"},
               "state":"settled","owner":[{"source":"owner","quote":"The usher can choose."}],"resolution":"The usher chooses the desk."}
        self.ledger["closeouts"]=[prior]
        self.ledger["currentExplanations"]=current_explanations(self.ledger,self.context)
        self.assertEqual(self.ledger["currentExplanations"],["arrival"])
        entry=next(n for n in active_items(self.ledger,[]) if n["id"]=="arrival")
        self.assertIn("late-arrival procedure",entry["need"])
        self.assertEqual(entry["priorDecision"]["disposition"],"The usher chooses the desk.")
        prior["state"]="deferred"
        self.assertEqual(current_explanations(self.ledger,self.context),[])

    def test_owner_inventory_uses_the_original_person_and_stays_out_of_simple_closeouts(self):
        messages=[{"id":"u","role":"user","text":"A system like the town appointment service is what I have in mind."},
                  {"id":"a","role":"assistant","text":"The owner chose the town system."},
                  {"id":"terms","role":"record","text":"Invitations require an operator account."}]
        dependency={"namedByOwner":{"source":"u","quote":"like the town appointment service"},
            "purpose":"Understand invitation delivery.","adoption":"A comparison example.","status":"Access is unverified.",
            "evidence":[{"source":"terms","quote":"require an operator account"}],"workStillNeeded":"Check the available access."}
        impersonated=dict(dependency,namedByOwner={"source":"a","quote":"The owner chose the town system."})
        reading={"dependencies":[dependency,impersonated],"commitments":[]}
        items=inventory_requirements(reading,messages,[])
        self.assertEqual(len(items),1)
        self.assertEqual(items[0]["kind"],"question")
        self.assertEqual(inventory_requirements(reading,messages,items),[])
        ledger={"applications":[{"rule":r,"applies":True} for r in ("named-workflow","continuing-decisions")]}
        self.assertTrue(inventory_eligible(ledger,[messages[0]]*4,False))
        self.assertFalse(inventory_eligible(ledger,[messages[0]]*4,True))
        self.assertFalse(inventory_eligible(ledger,[messages[0]]*4+[{"text":"Yes."}],False))

    def test_explaining_a_version_choice_leaves_the_original_owner_decision_open(self):
        self.context["messages"].insert(0, {"id":"house","role":"record",
                                            "text":"The usher can wait for the interval or admit people immediately."})
        disposition = "The house team proposes waiting for the interval."
        reading = {"dependencies":[], "commitments":[{
            "subject":"Admission during a performance",
            "ownerScope":{"source":"u1","quote":"How are late arrivals handled?"},
            "evidence":[{"source":"house","quote":"wait for the interval or admit people immediately"}],
            "defaultOrRoute":"Wait for the interval.", "otherRoute":"Admit people immediately.",
            "observableDifference":"A late arrival can enter during the performance.",
            "firstVersionDisposition":disposition}]}
        item, = inventory_requirements(reading, self.context["messages"], self.items)
        self.assertIn(disposition, item["need"])
        self.items.append(item)
        self.draft += disposition
        self.rows.append({"id":item["id"],"status":"answered","quotes":[disposition],
                          "authority":[],"reason":"The owner can see the proposed arrangement."})
        self.assertEqual(self.release().returncode, 0)
        self.rows[1]["status"] = "answered"
        self.held("decision-status")

    def test_guide_can_explain_a_task_requirement_without_authorizing_a_decision(self):
        self.context["workingGuide"] = "Explain the procedure in ordinary terms."
        guide = {"source":"workingGuide","quote":"in ordinary terms"}
        self.items[0]["sources"].append(guide)
        self.assertEqual(self.release().returncode, 0)
        self.items[0]["sources"] = [guide]
        self.held("missing-source")
        self.items[0]["sources"].append({"source":"u1","quote":"late arrivals"})
        self.rows[1].update(status="closed",authority=[guide])
        self.assertNotEqual(self.release().returncode, 0)

    def test_conceptual_fact_is_independent_of_candidate_eligibility_and_owner_permission(self):
        self.context["messages"].append({"id":"house","role":"record","text":"The door opens at the interval."})
        condition={"id":"interval","purpose":"eligibility","test":"Opens at the interval",
                   "source":{"source":"house","quote":"opens at the interval"}}
        self.items[0].update(guards=[condition],qualifyingSet=False)
        self.rows[0]["conditions"]=[{"id":"interval","truth":"yes","support":[condition["source"]]}]
        self.assertEqual(self.release().returncode,0)
        self.rows[0]["conditions"][0]["support"]=[{"source":"p1","quote":"Balcony seating would be possible."}]
        self.held("fact-source")
        self.rows[0]["conditions"][0]["support"]=[condition["source"]]
        self.items[0].update(kind="decision")
        self.items[0]["guards"].append({"id":"permission","purpose":"authorization","test":"Owner agrees to change the doors.",
                                        "source":self.items[0]["sources"][0]})
        self.rows[0].update(status="closed",authority=[self.items[0]["sources"][0]])
        self.held("gap")

    def test_new_factual_option_from_task_work_stays_tied_to_owner_scope(self):
        observed = {"id":"site-visit","role":"observation","text":"The staffed entrance is at the desk."}
        self.context["observations"] = [observed]
        anchor = {"source":observed["id"],"quote":observed["text"]}
        self.items[0]["alternatives"] = [{"id":"desk","name":"Staffed desk","source":anchor}]
        self.items[0]["sources"].append(anchor)
        def check():
            ctx, ledger, _, _ = self.inputs()
            p = subprocess.run([str(BINARY),"reply-ledger",ctx,ledger], capture_output=True)
            return json.loads(p.stdout)
        self.assertTrue(check()["ok"])
        self.items[0]["sources"] = [anchor]
        self.assertFalse(check()["ok"])
        self.items[0]["sources"].append({"source":"u1","quote":"late arrivals"})
        self.items[0].update(kind="decision", guards=[{"id":"authorize","purpose":"authorization",
                                                      "test":"Owner allows use of the desk","source":anchor}])
        self.assertIn("invalid-guard", [i["code"] for i in check()["issues"]])

    def test_frozen_owner_round_survives_history_annotations_and_new_work(self):
        user = {"id":"u","role":"user","text":"Let me choose the place. Let me choose the time."}
        source = {"source":"u","quote":"Let me choose"}
        ctx = {"messages":[{"id":"a","role":"assistant","text":"Where and when shall we meet?"},user],
               "historyOrigins":[{"id":"u","role":"user","thread":"meeting","turn":"two","item":"u","replyTo":"a"}],
               "rules":[{"id":"who-must-decide","trigger":"The owner has choices.",
                         "duties":[{"id":"choices","requirement":"Preserve the owner's choices."}]}]}
        records = [dict(self.items[1], id=key, need="Ask the owner about the "+key, sources=[source])
                   for key in ("place","time")]
        register = {"items":records,"lastTurn":[{"text":"Let me choose the place.","items":["place"]},
                    {"text":"Let me choose the time.","items":["time"]}],
                    "applications":[{"rule":"who-must-decide","applies":True,"sources":[source],"reason":"The owner asked to choose."}]}
        ordinary = {"activeRound":{"explicit":True,"source":source,"reason":"Explicit existing owner round."},"topics":[]}
        history = {"topics":[{"id":key,"state":"active","raised":{"source":"","quote":""},"owner":[],
                              "resolution":"","reason":"Owner decision.","covers":[]} for key in ("place","time")],
                   "earlierQuestions":[]}
        path=self.root/"task.json"
        save(path,ctx)
        prepared=self.root/"prepared"
        prepared.mkdir()
        args=SimpleNamespace(context=path,run_dir=prepared,previous_run=None,guide=None,rules=None,ledger_from=None,
                             prepare_only=True,draft=None,max_repairs=0,model="test",effort="high",timeout=10,binary=BINARY)
        with patch("reply_gate.ask",side_effect=[(register,{}),(ordinary,{}),(history,{})]):
            self.assertEqual(run(args),0)
        frozen=(prepared/"ledger-0.json").read_bytes()
        self.assertIn("ownerDirections",json.loads(frozen))
        ctx["observations"]=[{"id":"visit","role":"observation","text":"The entrance is open."}]
        save(path,ctx)
        args.ledger_from=prepared
        marker=prepared/"source-manifest.json"
        meta=json.loads(marker.read_bytes())
        for version in (2,1):
            if version==1:
                meta.pop("sourceStageFormat")
                save(marker,meta)
            args.run_dir=self.root/f"frozen-{version}"
            args.run_dir.mkdir()
            with patch("reply_gate.ask",side_effect=AssertionError("The owner's existing round was read again.")):
                self.assertEqual(run(args),0)
            self.assertEqual((args.run_dir/"ledger-0.json").read_bytes(),frozen)
        meta["ownershipPolicy"]="older policy"
        save(marker,meta)
        args.run_dir=self.root/"updated-policy"
        args.run_dir.mkdir()
        with patch("reply_gate.ask",side_effect=[(ordinary,{}),(history,{})]) as asked:
            self.assertEqual(run(args),0)
            self.assertEqual(asked.call_count,2)

    def test_gap_even_with_a_matching_heading(self):
        self.rows[0].update(status="gap", reason="The cited sentence does not establish who may enter.")
        self.held("gap")

    def test_work_handoff_requires_a_gap_and_real_task_evidence(self):
        self.context["observations"]=[{"id":"status","role":"observation","text":"The seating plan is still a draft."}]
        request={"item":"arrival","action":"Verify the published arrival procedure.",
                 "evidence":{"source":"status","quote":"The seating plan is still a draft."}}
        self.reading["work"]=[request]
        self.held("work-source")
        self.rows[0].update(status="gap",reason="The requested publication has not been observed.")
        result=subprocess.run([str(BINARY),"reply-check",*self.inputs()],capture_output=True)
        self.assertEqual(json.loads(result.stdout)["work"],[request])
        self.assertEqual(self.release().stdout,b"")
        request["evidence"]["quote"]="Already published."
        self.held("work-source")

    def test_blocked_progress_reply_requires_an_actual_attempt_on_that_item(self):
        self.draft="The destination refused the upload. Grant the editor role to resume. Seating is still open."
        self.rows[0].update(status="blocked",quotes=["The destination refused the upload."],
                            reason="The acting environment returned a permission error.")
        blocker={"item":"arrival","attempt":{"source":"upload","quote":"Editor role required"},
                 "limitPassage":"The destination refused the upload.","resumePassage":"Grant the editor role to resume."}
        self.reading["blockers"]=[blocker]
        self.held("blocker-proof")

        attempt={"id":"upload","item":"arrival","operation":"Publish the arrival procedure.",
                 "result":"Upload refused. Editor role required for this destination."}
        self.context["blockedAttempts"]=[attempt]
        checked=subprocess.run([str(BINARY),"reply-check",*self.inputs()],capture_output=True)
        self.assertEqual(checked.returncode,0,checked.stderr)
        report=json.loads(checked.stdout)
        self.assertEqual(report["pendingWork"],["arrival"])
        self.assertIn("arrival",[n["id"] for n in report["carry"]])
        self.draft+=" The backup destination is also read-only."
        self.context["blockedAttempts"].append({"id":"backup","item":"arrival","operation":"Try the backup upload.",
                                                "result":"The backup route requires the same editor permission."})
        self.reading["blockers"].append({"item":"arrival","attempt":{"source":"backup","quote":"requires the same editor permission"},
            "limitPassage":"The backup destination is also read-only.","resumePassage":"Grant the editor role to resume."})
        result=subprocess.run([str(BINARY),"reply-check",*self.inputs()],capture_output=True)
        self.assertEqual(result.returncode,0,result.stdout)
        self.assertEqual(json.loads(result.stdout)["pendingWork"],["arrival"])
        attempt["item"]="seats"
        self.held("blocker-proof")
        attempt["item"]="arrival"
        blocker["resumePassage"]="It is finished."
        self.held("blocker-proof")

    def test_outgoing_questions_cannot_put_agent_handled_topics_back_on_the_ballot(self):
        self.ledger["presentation"]=[
            {"id":"arrival","mode":"handle","basis":{"source":"u1","quote":"How are late arrivals handled?"}},
            {"id":"seats","mode":"ask","basis":{"source":"u1","quote":"Leave seating open."}}]
        self.draft+="Should the usher wait for the interval? Which seating would you like?"
        self.held("question-coverage")
        self.reading["ballotInspected"]=True
        self.reading["questions"]=[
            {"number":1,"audience":"owner","topics":["arrival"],"reason":"Asks for the owner's approval of the usher policy."},
            {"number":2,"audience":"owner","topics":["seats"],"reason":"Asks which seating the owner wants."}]
        self.held("gap")
        self.draft=self.draft.replace("Should the usher wait for the interval?","The usher asks the guest, “Do you have a pass?”")
        self.reading["questions"][0].update(audience="example",reason="Quoted question to the guest.")
        self.assertEqual(self.release().returncode,0)
        self.ledger["presentation"][1]["mode"]="propose"
        self.held("gap")
        self.ledger["presentation"][1]["mode"]="ask"
        self.draft+=" You can approve both decisions together."
        self.reading["groupApprovals"]=[{"passage":"You can approve both decisions together.","topics":["arrival","seats"]}]
        self.held("gap")

    def test_visible_closeout_accepts_a_quick_confirmation_of_a_previously_asked_detail(self):
        earlier={"id":"earlier","role":"assistant","text":"Should I ask the usher to wait for the interval?"}
        self.context["messages"].insert(0,earlier)
        raised={"source":"earlier","quote":earlier["text"]}
        self.ledger["presentation"]=[{"id":"arrival","mode":"handle","basis":self.items[0]["sources"][0]}]
        closeout={"id":"arrival","raised":raised,"state":"confirm","resolution":"Wait exactly eight minutes for every late arrival.","owner":[]}
        self.ledger["closeouts"]=[closeout]
        self.draft+="I made this an unnecessary choice. Let the usher use the house procedure. OK to close it?"
        self.reading["questions"]=[{"number":1,"audience":"owner","topics":["arrival"],"reason":"Quick closure of the earlier question."}]
        self.reading["ballotInspected"]=True
        self.held("gap")
        self.reading["closeoutPassages"]=[{"id":"arrival","acknowledgement":"I made this an unnecessary choice.",
              "disposition":"Let the usher use the house procedure.","confirmation":"OK to close it?"}]
        result=subprocess.run([str(BINARY),"reply-check",*self.inputs()],capture_output=True)
        self.assertEqual(result.returncode,0,result.stdout)
        visible = dict(closeout, resolution="Let the usher use the house procedure.")
        self.assertEqual(json.loads(result.stdout)["closeouts"],[visible])
        self.draft+=" Should I change the arrival policy again?"
        self.reading["questions"].append(dict(self.reading["questions"][0],number=2))
        self.held("gap")

    def test_grouped_disposition_covers_subtopics_without_an_extra_policy_vote(self):
        earlier = {"source": "assistant-round", "quote": "Who should handle late arrivals?"}
        first = {"id": "ushers", "state": "confirm", "raised": earlier, "owner": [], "covers": ["desk"]}
        second = dict(first, id="seating", raised=dict(earlier, quote="Which seats?"), covers=[])
        groups = question_groups([first, second])
        self.assertEqual(len(groups), 1)
        plan = {"acknowledgement": "I asked two routine questions.", "dispositions": {"group1": "The house can handle both."},
                "confirmation": "OK to close those questions?", "nextStep": "I’ll check how the first performance goes."}
        self.assertIn("house can handle both", render(plan, groups))
        with self.assertRaises(ValueError):
            render(dict(plan, dispositions={}), groups)

    def test_resuming_a_longer_task_keeps_the_same_scope_for_retiring_its_old_questions(self):
        ledger={"closeouts":[{"id":"sign","state":"confirm"},{"id":"route","state":"confirm"}],
                "items":[{"id":str(i),"kind":"question","guards":[]} for i in range(5)]}
        context={"messages":[{"role":"user","text":"Okay."}]}
        self.assertTrue(resuming_closeouts(ledger, context))
        self.assertFalse(compact_note_allowed(ledger, context))
        context["messages"].append({"role":"user","text":"Put the options for a new route to me."})
        self.assertFalse(resuming_closeouts(ledger, context))

    def test_yes_to_retiring_a_question_keeps_the_scope_of_the_delivered_offer(self):
        question = {"id":"old","role":"assistant","text":"Should I prescribe the exact path for the usher?"}
        reply = {"id":"sent","role":"assistant","text":"Let the usher use ordinary judgment. OK to retire the path question?"}
        self.context["messages"].extend([question, reply, {"id":"yes","role":"user","text":"Yes."}])
        prior = {"id":"arrival","raised":{"source":"old","quote":question["text"]},"state":"confirm",
                 "resolution":"Let the usher use ordinary judgment.","owner":[]}
        self.context["previousCloseouts"] = [prior]
        self.context["closeoutPrompts"] = [{"id":"arrival","invitation":{"source":"sent","quote":"OK to retire the path question?"}}]
        self.ledger["lastTurn"] = [{"text":"Yes.","items":["arrival"]}]
        self.ledger["closeouts"] = [dict(prior, state="settled", owner=[{"source":"yes","quote":"Yes."}],
                                          resolution="Always use the left-hand aisle.")]
        self.draft += " You've retired the earlier path question. Let the usher use ordinary judgment."
        self.reading.update(ballotInspected=True, closeoutPassages=[{"id":"arrival",
            "acknowledgement":"You've retired the earlier path question.","disposition":prior["resolution"],"confirmation":""}])
        result = subprocess.run([str(BINARY),"reply-check",*self.inputs()], capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual(json.loads(result.stdout)["closeouts"][0]["resolution"], prior["resolution"])

    def test_one_unrelated_yes_does_not_erase_the_direct_answer_to_the_question(self):
        self.context["messages"][:0] = [
            {"id":"ask","role":"assistant","text":"Should the usher wait for the interval?"},
            {"id":"first","role":"user","text":"Yes."},
            {"id":"other","role":"assistant","text":"Use red labels for refreshments?"},
            {"id":"second","role":"user","text":"Yes."}]
        agreed = {"source":"first","quote":"Yes."}
        other = {"source":"second","quote":"Yes."}
        original = {"id":"arrival","raised":{"source":"ask","quote":"Should the usher wait for the interval?"},
                    "state":"settled","owner":[agreed,other],"resolution":"Wait for the interval; use red labels.","covers":[]}
        self.ledger["closeouts"] = [original]
        self.held("closeout-authority")
        request, records = closeout_evidence(self.context, self.ledger, {"arrival"})
        topic, = request["topics"]
        self.assertEqual([m["id"] for m in topic["directReplies"]], ["first"])
        self.assertEqual(topic["originalCitations"][1]["respondedTo"], "other")
        self.assertEqual(records["ask"], topic["proposal"])
        correction = {"id":"arrival","state":"settled","owner":[agreed],"basis":original["raised"],"proposal":"","covers":[]}
        self.ledger["closeouts"] = apply_closeout_evidence([original], {"arrival"}, [correction], self.context)
        self.assertIn('replied “Yes.”', self.ledger["closeouts"][0]["resolution"])
        ctx, ledger, _, _ = self.inputs()
        report = json.loads(subprocess.run([BINARY,"reply-ledger",ctx,ledger],capture_output=True).stdout)
        self.assertTrue(report["ok"])
        self.assertIn("arrival", current_explanations(self.ledger, self.context))
        with self.assertRaises(ValueError):
            apply_closeout_evidence([original],{"arrival"},[dict(correction,covers=["seats"])],self.context)
        with self.assertRaises(ValueError):
            apply_closeout_evidence([original], {"arrival"}, [dict(correction,basis={"source":"other","quote":"red labels"})], self.context)

    def test_a_ticket_and_a_bare_ok_to_an_unrelated_update_cannot_settle_a_closeout(self):
        self.context["messages"]+=[
            {"id":"a2","role":"assistant","text":"Which house procedure should we use?"},
            {"id":"u2","role":"user","text":"First update the seating diagram."},
            {"id":"a3","role":"assistant","text":"The seating diagram was updated."},
            {"id":"u3","role":"user","text":"OK"}]
        self.ledger["lastTurn"]=[{"text":"OK","items":["arrival"]}]
        closeout={"id":"arrival","raised":{"source":"a2","quote":"Which house procedure should we use?"},
                 "resolution":"Use the house procedure.","state":"settled","owner":[{"source":"u3","quote":"OK"}]}
        self.ledger["closeouts"]=[closeout]
        self.reading["ballotInspected"]=True
        self.reading["closeoutPassages"]=[{"id":"arrival","acknowledgement":"The usher waits for the interval.",
                                         "disposition":"usher waits for the interval","confirmation":""}]
        self.held("closeout-authority")
        closeout["owner"]=[{"source":"a3","quote":"The seating diagram was updated."}]
        self.held("closeout-authority")
        self.context["messages"].append({"id":"u4","role":"user","text":"Use the house procedure for arrivals."})
        self.ledger["lastTurn"]=[{"text":"Use the house procedure for arrivals.","items":["arrival"]}]
        closeout["owner"]=[{"source":"u4","quote":"Use the house procedure for arrivals."}]
        self.assertEqual(self.release().returncode,0)
        self.context["messages"][2]["role"]="record"
        self.held("closeout-authority")

    def test_the_grilling_skill_heading_preserves_the_actual_owner_question(self):
        draft=("❓ **Q1** - **Audience**: Who should receive this edition?\n\n➡️ I recommend members.\n\n---\n\n"
               "❓ **Q2 — Bylines.** Would you like optional signatures?\n\n➡️ I recommend optional signatures.")
        sections=numbered_sections(draft)
        self.assertEqual([s["label"] for s in sections],["Q1","Q2"])
        marks=[{"number":i,"audience":"owner","topics":[key]} for i,key in enumerate(["audience","bylines"],1)]
        proof=complete_round_prompts(draft,sections,marks,[],["audience","bylines"])
        self.assertEqual([r["topics"] for r in proof],[["audience"],["bylines"]])
        self.assertTrue(all(r["passage"] in draft and r["passage"].endswith("?") for r in proof))
        self.assertEqual(complete_round_prompts(draft,sections,marks,proof,["audience","bylines"]),proof)
        marks[1]["audience"]="exposition"
        self.assertEqual(len(complete_round_prompts(draft,sections,marks,[],["audience","bylines"])),1)

    def test_a_numbered_round_asks_its_ready_choices_and_keeps_downstream_choices_open(self):
        user = {"id":"u","role":"user","text":"Put the ready choices to me together."}
        terms = {"id":"terms","role":"record","text":"A paper edition needs a postal service. Email has no postage."}
        self.context = {"messages":[terms,user],"carry":[]}
        basis = {"source":"u","quote":user["text"]}
        ids = ["format","bylines","postage"]
        self.items = [{"id":i,"kind":"decision","need":"Decide "+i,"sources":[basis],"guards":[],
                       "alternatives":[],"usable":False} for i in ids]
        edge = {"dependent":"postage","prerequisite":"format","firstBranch":"Paper requires postage.",
                "otherBranch":"Email has no postage.","relationship":{"source":"terms","quote":terms["text"]},
                "stillOpen":basis}
        self.ledger = {"items":self.items,"lastTurn":[{"text":user["text"],"items":ids}],
                       "ownerRound":basis,"decisionPrerequisites":[edge]}
        lines = ["1. Email or paper?", "2. Would you like bylines?", "Postal service remains open for the paper edition."]
        self.draft = "\n\n".join(lines)
        self.rows = [{"id":key,"status":"open","quotes":[line],"authority":[],"reason":"Retains the choice."}
                     for key,line in zip(ids,lines)]
        self.reading = {"findings":self.rows,"unlisted":[],"ballotInspected":True,"groupApprovals":[],
                        "questions":[{"number":i,"audience":"owner","topics":[key],"reason":"Binding choice."}
                                     for i,key in enumerate(ids[:2],1)],
                        "roundPrompts":[{"label":str(i)+".","passage":lines[i-1],"topics":[key]}
                                        for i,key in enumerate(ids[:2],1)]}
        self.assertEqual(requested_choices(self.ledger,self.reading),["format","bylines"])
        audit={"items":[],"extend":[],"decisionPrerequisites":[],"removeDecisionPrerequisites":[]}
        self.assertEqual(extend_register(self.ledger,audit,self.context)["decisionPrerequisites"],[edge])
        advance={"id":"advance","role":"user","text":"I want to choose postage now in case we pick paper."}
        changed_context=dict(self.context,messages=[*self.context["messages"],advance])
        remove={"dependent":"postage","prerequisite":"format","reason":"The owner requested a conditional decision now.",
                "source":{"source":"advance","quote":advance["text"]}}
        self.assertEqual(extend_register(self.ledger,dict(audit,removeDecisionPrerequisites=[remove]),changed_context)["decisionPrerequisites"],[])
        with self.assertRaises(ValueError):
            extend_register(self.ledger,dict(audit,removeDecisionPrerequisites=[dict(remove,source={"source":"terms","quote":"invented"})]),self.context)
        self.assertEqual(self.release().returncode,0)
        check = json.loads(subprocess.run([BINARY,"reply-check",*self.inputs()],capture_output=True).stdout)
        self.assertEqual({n["id"] for n in check["carry"]},set(ids))
        initial = self.draft
        invitation = "Approve the recommendations for all three choices?"
        self.draft += "\n\n" + invitation
        self.reading["questions"].append({"number":3,"audience":"owner","topics":["format"],"reason":"Grouped approval."})
        self.reading["groupApprovals"]=[{"passage":invitation,"topics":ids,"questionNumbers":[3]}]
        self.held("gap")
        self.reading["groupApprovals"]=[]
        self.reading["questions"].pop()
        self.draft=initial
        self.draft += "\n\n3. Should we use tracked post?"
        self.reading["questions"].append({"number":3,"audience":"owner","topics":["postage"],"reason":"Requests a choice."})
        self.reading["roundPrompts"].append({"label":"3.","passage":"3. Should we use tracked post?","topics":["postage"]})
        self.held("gap")
        answer={"id":"next","role":"user","text":"Use a paper edition."}
        self.context["messages"].append(answer)
        self.ledger["lastTurn"]=[{"text":answer["text"],"items":["format"]}]
        self.draft=self.draft.replace(lines[0],"A paper edition is agreed.")
        self.rows[0].update(status="closed",quotes=["A paper edition is agreed."],authority=[{"source":"next","quote":answer["text"]}])
        self.reading["questions"]=self.reading["questions"][1:]
        for i,q in enumerate(self.reading["questions"],1):
            q["number"]=i
        self.reading["roundPrompts"]=self.reading["roundPrompts"][1:]
        self.assertEqual(requested_choices(self.ledger,self.reading),["bylines","postage"])
        self.assertEqual(self.release().returncode,0)
        self.ledger["decisionPrerequisites"].append(dict(edge,dependent="format",prerequisite="postage"))
        self.held("decision-order")

    def test_a_group_invitation_cannot_ask_for_an_already_grounded_decision(self):
        question={"id":"prior","role":"assistant","text":"Which late arrival procedure should we use?"}
        answer={"id":"answer","role":"user","text":"Use the house procedure for late arrivals."}
        self.context["messages"][:0]=[question,answer]
        anchor={"source":"answer","quote":answer["text"]}
        self.items[0]["sources"].append(anchor)
        pending={"id":"arrival","state":"confirm","raised":{"source":"prior","quote":question["text"]},
                 "owner":[],"resolution":"Use the house procedure.","covers":[]}
        self.ledger["closeouts"]=[pending]
        self.assertEqual(confirmations_with_owner_sources(self.context,self.ledger),{"arrival"})
        proposed={"id":"arrival","state":"confirm","owner":[],"basis":{"source":"","quote":""},
                  "proposal":"Always use the west staircase after seven seconds.","covers":[]}
        revised,=apply_closeout_evidence([pending],{"arrival"},[proposed],self.context,{"arrival"})
        self.assertIn("retiring this earlier question",revised["resolution"])
        self.assertNotIn("seven seconds",revised["resolution"])
        proposed["basis"]=anchor
        proposed_default,=apply_closeout_evidence([pending],{"arrival"},[proposed],self.context,{"arrival"})
        self.assertIn(answer["text"],proposed_default["resolution"])
        self.assertEqual(proposed_default["state"],"confirm")
        self.ledger["closeouts"]=[dict(pending,state="settled",owner=[anchor])]
        self.assertFalse(confirmations_with_owner_sources(self.context,self.ledger))
        mixed="Approve both the seating choice and the house procedure?"
        self.draft+="I asked about arrivals. You chose the house procedure. "+mixed
        self.reading.update(ballotInspected=True,
            questions=[{"number":1,"audience":"owner","topics":["seats"],"reason":"A combined vote."}],
            groupApprovals=[{"topics":["seats","arrival"],"passage":mixed,"questionNumbers":[1]}],
            closeoutPassages=[{"id":"arrival","acknowledgement":"I asked about arrivals.",
                              "disposition":"You chose the house procedure.","confirmation":"","restaged":[]}])
        self.held("gap")

    def test_one_group_mark_can_be_proved_by_each_pending_question_it_closes(self):
        self.context["messages"][:0] = [
            {"id":"route","role":"assistant","text":"Which route should the usher take?"},
            {"id":"sign","role":"assistant","text":"Which sign should go on the desk?"}]
        self.items.append(dict(self.items[0],id="desk"))
        self.rows.append(dict(self.rows[0],id="desk"))
        self.ledger["closeouts"] = [
            {"id":key,"raised":{"source":msg["id"],"quote":msg["text"]},"state":"confirm",
             "resolution":"Let the house choose.","owner":[],"covers":[]}
            for key,msg in zip(("arrival","desk"),self.context["messages"][:2])]
        invitation = "OK to retire both questions?"
        phrase = "I asked about the route and sign. I propose the house procedure for both. " + invitation
        self.draft += phrase
        self.reading.update(ballotInspected=True,
            questions=[{"number":1,"audience":"owner","topics":["unspecified"],"reason":"One invitation covers both."}],
            closeoutPassages=[{"id":key,"acknowledgement":"I asked about the route and sign.",
                              "disposition":"I propose the house procedure for both.","confirmation":invitation,"restaged":[]}
                              for key in ("arrival","desk")],
            groupApprovals=[{"topics":["arrival","desk"],"passage":phrase,"questionNumbers":[1]}])
        self.assertEqual(self.release().returncode,0)
        result = subprocess.run([BINARY,"reply-check",*self.inputs()],capture_output=True)
        self.assertEqual([c["state"] for c in json.loads(result.stdout)["closeouts"]],["confirm","confirm"])
        self.reading["groupApprovals"][0]["topics"].append("seats")
        self.held("gap")
        self.reading["groupApprovals"][0]["topics"] = ["desk","desk"]
        self.held("gap")

    def test_shared_confirmation_can_cover_a_subtopic_of_the_same_prior_question(self):
        earlier={"id":"prior","role":"assistant","text":"Should I make a separate rule for the usher and the desk?"}
        self.context["messages"].insert(0,earlier)
        self.items.append(dict(self.items[0],id="desk"))
        self.rows.append(dict(self.rows[0],id="desk"))
        self.ledger["presentation"]=[{"id":"desk","mode":"handle","basis":self.items[0]["sources"][0]}]
        c={"id":"arrival","raised":{"source":"prior","quote":earlier["text"]},"resolution":"Use the house procedure.",
           "state":"confirm","owner":[],"covers":["desk"]}
        self.ledger["closeouts"]=[c]
        self.draft+="I made two routine details an issue. The house procedure covers both. Close those together?"
        self.reading.update(ballotInspected=True,questions=[{"number":1,"audience":"owner","topics":["desk"],"reason":"One quick joint closure."}],
            groupApprovals=[{"passage":"Close those together?","topics":["arrival"],"questionNumbers":[1]}],
            closeoutPassages=[{"id":"arrival","acknowledgement":"I made two routine details an issue.",
                "disposition":"The house procedure covers both.","confirmation":"Close those together?"}])
        self.assertEqual(self.release().returncode,0)
        c["covers"]=[]
        self.held("gap")

    def test_off_switch_persists_without_model_calls_and_binds_the_actual_reply(self):
        shortcut=Path(__file__).resolve().parents[1]/"checked_discovery.py"
        source=self.root/"task.json"
        save(source,dict(self.context,carry=[self.items[1]]))
        draft=self.root/"draft.md"
        draft.write_bytes(b"Private working reply.\r\n")
        off=self.root/"off"
        def launch(*args):
            return subprocess.run([sys.executable,str(shortcut),*map(str,args)],capture_output=True)
        first=launch(source,off,"--check","off","--draft",draft,"--binary",self.root/"absent")
        self.assertEqual((first.returncode,first.stdout),(0,draft.read_bytes()),first.stderr)
        self.assertFalse((off/"calls.json").exists())
        self.assertFalse((off/"released.json").exists())
        delta={"messages":[{"id":"u2","role":"user","text":"Use the balcony."}]}
        save(source,delta)
        next_run=self.root/"continuation"
        second=launch(source,next_run,"--previous-run",off,"--draft",draft,"--binary",self.root/"absent")
        self.assertEqual(second.returncode,0,second.stderr)
        self.assertTrue((next_run/"unreviewed.json").is_file())
        resumed=continue_from(BINARY,next_run,{"messages":[{"id":"u3","role":"user","text":"Resume checking."}]},
                              allow_unreviewed=True)
        self.assertEqual(resumed["carry"],[self.items[1]])
        self.assertIn(delta["messages"][0],resumed["messages"])
        with self.assertRaises(FileNotFoundError):
            continue_from(BINARY,off,delta)
        (off/"unreviewed.md").write_text("Different reply.",encoding="utf8")
        rejected=launch(source,self.root/"rejected","--previous-run",off,"--draft",draft)
        self.assertEqual((rejected.returncode,rejected.stdout),(2,b""))

    def test_duplicate_cannot_replace_an_omission(self):
        self.rows[1] = copy.deepcopy(self.rows[0])
        self.held("duplicate-finding")
        self.held("missing-finding")

    def test_unknown_id(self):
        self.rows[0]["id"] = "something-else"
        self.held("unknown-finding")

    def test_unlisted_blocks_release(self):
        self.reading["unlisted"] = [dict(self.items[0], id="extra")]
        self.held("unlisted")

    def test_empty_ledger(self):
        self.ledger["items"] = []
        self.reading["findings"] = []
        self.held("empty-ledger")

    def test_fabricated_anchor(self):
        self.items[0]["sources"][0]["quote"] = "early arrivals"
        self.held("source-quote")

    def test_fabricated_draft_evidence(self):
        self.rows[0]["quotes"] = ["ushers wait"]
        self.held("draft-quote")

    def test_word_fragment_is_not_evidence(self):
        self.rows[0]["quotes"] = ["she"]
        self.held("draft-quote")

    def test_token_boundary_on_a_later_overlapping_occurrence(self):
        self.draft += "ba a a"
        self.rows[0]["quotes"] = ["a a"]
        self.assertEqual(self.release().returncode, 0)

    def test_approval_requires_owner_evidence(self):
        self.rows[1].update(status="closed")
        self.held("missing-authority")
        self.rows[1]["authority"] = [{"source": "p1", "quote": "Balcony seating would be possible."}]
        self.held("owner-quote")
        self.rows[1]["authority"] = [{"source": "u1", "quote": "Leave seating open."}]
        self.rows[1].update(status="deferred", reason="The owner explicitly deferred the current choice.")
        self.assertEqual(self.release().returncode, 0)

    def test_decision_cannot_be_silently_answered(self):
        self.rows[1]["status"] = "answered"
        self.held("decision-status")

    def test_deferred_state_and_later_authority(self):
        old = {"source": "u1", "quote": "Leave seating open."}
        self.context["deferred"] = [{"item": self.items[1], "authority": [old]}]
        self.rows[1]["authority"] = [old]
        self.held("deferred-scope")
        self.context["messages"].append({"id":"u2", "role":"user", "text":"Let's decide seating now."})
        self.ledger["lastTurn"] = [{"text":"Let's decide seating now.", "items":["seats"]}]
        self.rows[1]["authority"] = [{"source":"u2", "quote":"decide seating now."}]
        self.assertEqual(self.release().returncode, 0)

    def test_parked_item_survives_an_unrelated_reply(self):
        parked = {"item": self.items[1], "authority": [{"source":"u1", "quote":"Leave seating open."}]}
        self.context["deferred"] = [parked]
        self.ledger["items"] = self.items[:1]
        self.context["messages"].append({"id":"u2","role":"user","text":"What about late arrivals?"})
        self.ledger["lastTurn"] = [{"text":"What about late arrivals?", "items":["arrival"]}]
        self.reading["findings"] = self.rows[:1]
        p = subprocess.run([str(BINARY), "reply-check", *self.inputs()], capture_output=True)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(json.loads(p.stdout)["deferred"], [parked])

    def test_unlisted_cannot_replace_a_frozen_id(self):
        self.reading["unlisted"] = [dict(self.items[0], need="A new requirement under an existing id")]
        self.held("reused-id")

    def test_dropped_or_reordered_owner_words(self):
        self.ledger["lastTurn"] = self.ledger["lastTurn"][::-1]
        self.held("request-coverage")
        self.ledger["lastTurn"] = self.ledger["lastTurn"][:1]
        self.held("request-coverage")

    def test_every_owner_passage_points_to_a_known_item(self):
        self.ledger["lastTurn"][0]["items"] = ["unknown"]
        self.held("request-link")

    def test_observed_work_is_not_owner_authority(self):
        self.context["observations"] = [{"id":"receipt","role":"observation","text":"Balcony approved."}]
        self.rows[1].update(status="closed", authority=[{"source":"receipt", "quote":"Balcony approved."}])
        self.held("owner-quote")

    def test_changed_observation_requires_a_fresh_reading(self):
        paths = self.inputs()
        save(paths[0], dict(self.context, observations=[{"id":"proof", "role":"observation", "text":"New result."}]))
        p = self.release(paths)
        self.assertEqual(p.stdout, b"")
        self.assertEqual(json.loads(p.stderr)["issues"][0]["code"], "stale-review")

    def test_alternative_needs_its_own_positive_and_negative_case(self):
        self.items[1]["alternatives"] = [{"id":"balcony","name":"Balcony",
            "source":{"source":"p1","quote":"Balcony seating"}}]
        self.held("option-finding")
        self.rows[1]["tradeoffs"]=[{"id":"balcony","status":"tradeoff","gain":"good view",
                                    "cost":"extra stairs","qualification":""}]
        self.held("option-evidence")
        self.draft += "The balcony offers a good view and involves extra stairs."
        self.assertEqual(self.release().returncode,0)
        self.rows[1]["tradeoffs"][0].update(status="qualified",qualification="unavailable today")
        self.held("option-evidence")
        self.draft += " It is unavailable today."
        self.assertEqual(self.release().returncode,0)

    def test_unknown_condition_cannot_authorize_a_closure(self):
        self.context["messages"].append({"id":"u2","role":"user","text":"If the lift works, use the balcony."})
        self.ledger["lastTurn"]=[{"text":"If the lift works, use the balcony.","items":["seats"]}]
        assent={"source":"u2","quote":"If the lift works, use the balcony."}
        self.items[1]["guards"]=[{"id":"lift","purpose":"authorization","test":"Lift works.","source":assent}]
        fact={"id":"lift","truth":"unknown","support":[]}
        self.draft=self.draft.replace("Seating is still open.","You chose the balcony.")
        self.rows[1].update(status="closed",quotes=["You chose the balcony."],authority=[assent],conditions=[fact])
        self.held("gap")
        fact.update(truth="yes",support=[assent])
        self.held("fact-source")
        fact["support"]=[{"source":"u2","quote":"the lift works"}]
        self.held("fact-source")
        self.context["observations"]=[{"id":"trial","role":"observation","text":"Lift passed the operational test."}]
        fact["support"]=[{"source":"trial","quote":"Lift passed the operational test."}]
        self.assertEqual(self.release().returncode,0)

    def test_earlier_permission_cannot_waive_a_later_condition(self):
        self.context["messages"].append({"id":"u2","role":"user","text":"Only choose it if the lift is working."})
        self.ledger["lastTurn"]=[{"text":"Only choose it if the lift is working.","items":["seats"]}]
        self.items[1]["guards"]=[{"id":"lift","purpose":"authorization","test":"Lift works.",
            "source":{"source":"u2","quote":"if the lift is working"}}]
        old={"source":"u1","quote":"Leave seating open."}
        self.rows[1].update(status="closed",authority=[old],conditions=[{"id":"lift","truth":"waived","support":[old]}])
        self.held("waiver-source")
        later={"source":"u3","quote":"Use the balcony regardless of the lift."}
        self.context["messages"].append({"id":"u3","role":"user","text":later["quote"]})
        self.ledger["lastTurn"]=[{"text":later["quote"],"items":["seats"]}]
        self.rows[1].update(authority=[later],conditions=[{"id":"lift","truth":"waived","support":[later]}])
        self.assertEqual(self.release().returncode,0)

    def test_named_removal_needs_owner_authority_and_no_invented_failed_filter(self):
        self.context["messages"].insert(0, {"id":"limit","role":"user",
                                            "text":"Only show confirmed seats. Drop the balcony."})
        self.items[1]["guards"] = [{"id":"available","purpose":"eligibility","test":"A seat is confirmed.",
                                    "source":{"source":"limit","quote":"Only show confirmed seats."}}]
        exclusion = {"id":"skip-balcony","items":["seats"],"subject":"balcony",
                     "owner":{"source":"limit","quote":"Drop the balcony."},"referent":[]}
        self.ledger["excludedByOwner"] = [exclusion]
        self.draft += "You ruled out the balcony. No other seat is confirmed."
        candidate = {"name":"Balcony","status":"removed","passage":"You ruled out the balcony.",
                     "checks":[],"removalId":"skip-balcony"}
        self.rows[1].update(candidates=[candidate], noneVerified="No other seat is confirmed.")
        self.assertEqual(self.release().returncode, 0)
        self.assertEqual(active_items(self.ledger, [])[1]["excludedByOwner"], [exclusion])
        self.draft = self.draft.replace("You ruled out the balcony.","I took the upper-level seats off your list.")
        candidate["passage"] = "I took the upper-level seats off your list."
        self.assertEqual(self.release().returncode, 0)
        candidate["name"] = "floor seats"
        self.held("candidate-scope")
        candidate["name"] = "Balcony"
        candidate.update(status="excluded", removalId="")
        self.held("gap")
        candidate.update(status="removed", removalId="unrelated")
        self.held("candidate-scope")
        candidate["removalId"] = "skip-balcony"
        exclusion["owner"] = {"source":"p1","quote":"Balcony seating would be possible."}
        self.held("owner-exclusion")

    def test_referenced_removal_uses_the_proposal_the_owner_answered(self):
        self.context["messages"][:0] = [
            {"id":"older","role":"assistant","text":"The balcony has a view."},
            {"id":"offer","role":"assistant","text":"Shall I remove the balcony?"},
            {"id":"answer","role":"user","text":"Yes."}]
        exclusion = {"id":"withdraw","items":["seats"],"subject":"balcony",
                     "owner":{"source":"answer","quote":"Yes."},
                     "referent":[{"source":"offer","quote":"Shall I remove the balcony?"}]}
        self.ledger["excludedByOwner"] = [exclusion]
        self.rows[1]["candidates"] = [{"name":"balcony","status":"removed","passage":"The balcony is off the list.",
                                       "checks":[],"removalId":"withdraw"}]
        self.draft += "The balcony is off the list."
        self.assertEqual(self.release().returncode, 0)
        exclusion["referent"] = [{"source":"older","quote":"The balcony has a view."}]
        self.held("owner-exclusion")
        self.ledger["excludedByOwner"] = []
        self.held("candidate-scope")

    def test_a_scoped_access_condition_needs_evidence_for_the_other_route(self):
        record = {"id":"office","role":"record","text":
                  "Balcony admission requires a lift. The studio is on the ground floor. The office offers studio seats."}
        self.context["messages"].insert(0,record)
        lift = {"source":"office","quote":"Balcony admission requires a lift."}
        studio = {"source":"office","quote":"The studio is on the ground floor."}
        offer = {"source":"office","quote":"The office offers studio seats."}
        self.items[1].update(usable=True, guards=[
            {"id":"access","purpose":"access","test":"Is the candidate offered?","source":offer},
            {"id":"lift","purpose":"access","test":"Is the balcony lift available?","source":lift,"onlyFor":[lift]}])
        self.draft += "The studio is on the ground floor and the office offers seats."
        candidate = {"name":"studio","status":"qualifies","passage":"the office offers seats",
                     "checks":[{"id":"access","truth":"yes","support":[offer]},
                               {"id":"lift","truth":"inapplicable","support":[studio]}]}
        self.rows[1]["candidates"]=[candidate]
        self.assertEqual(self.release().returncode,0)
        candidate["checks"][1]["support"] = [lift]
        self.held("guard-applicability")
        candidate["checks"][1]["support"] = [studio]
        self.items[1]["guards"][1]["onlyFor"] = []
        self.held("guard-applicability")
        self.items[1]["guards"][1]["onlyFor"] = [lift]
        self.items[1]["guards"] = self.items[1]["guards"][1:]
        candidate["checks"] = candidate["checks"][1:]
        self.held("gap")

    def test_filter_names_and_owner_removals_use_separate_fields_in_the_reader(self):
        ledger={"items":[{"guards":[{"id":"available","purpose":"access"},{"id":"permission","purpose":"authorization"}]}],
                "excludedByOwner":[{"id":"withdrawn-offer"}]}
        bound=finding_schema(BLOCK_READING,ledger)
        fields=bound["properties"]["findings"]["items"]["properties"]
        candidate=fields["candidates"]["items"]["properties"]
        self.assertEqual(fields["conditions"]["items"]["properties"]["id"]["enum"],["available","permission"])
        self.assertEqual(candidate["checks"]["items"]["properties"]["id"]["enum"],["available"])
        self.assertEqual(candidate["removalId"]["enum"],["","withdrawn-offer"])
        self.assertNotIn("enum",BLOCK_READING["properties"]["findings"]["items"]["properties"]["conditions"]["items"]["properties"]["id"])
        empty=finding_schema(BLOCK_READING,{"items":[]})["properties"]["findings"]["items"]["properties"]
        self.assertEqual(empty["conditions"]["maxItems"],0)
        self.assertNotIn("removed",empty["candidates"]["items"]["properties"]["status"]["enum"])

    def test_candidate_requires_every_hard_filter(self):
        self.context["messages"].insert(0,{"id":"limit","role":"user","text":"Only count confirmed seats."})
        self.items[1]["guards"]=[{"id":"capacity","purpose":"eligibility","test":"Seat available.",
                                  "source":{"source":"limit","quote":"Only count confirmed seats."}}]
        self.draft += "The balcony qualifies."
        fact={"id":"capacity","truth":"unknown","support":[]}
        candidate={"name":"balcony","status":"qualifies","passage":"The balcony qualifies.","checks":[fact]}
        self.rows[1]["candidates"]=[candidate]
        self.held("gap")
        candidate["checks"]=[]
        self.held("gap")
        self.draft=self.draft.replace("The balcony qualifies.","Balcony availability is unverified.")
        candidate.update(status="unverified",passage="Balcony availability is unverified.")
        self.held("gap")
        self.draft += " No qualifying seat has been verified."
        self.rows[1]["noneVerified"]="No qualifying seat has been verified."
        self.assertEqual(self.release().returncode,0)
        candidate["checks"]=[fact,fact]
        self.held("guard-finding")
        candidate["checks"]=[fact]
        self.context["observations"]=[{"id":"stock","role":"observation","text":"Balcony has two available seats."}]
        fact.update(truth="yes",support=[{"source":"stock","quote":"two available seats"}])
        self.draft=self.draft.replace("Balcony availability is unverified. No qualifying seat has been verified.",
                                      "The balcony qualifies.")
        candidate.update(status="qualifies",passage="The balcony qualifies.")
        self.rows[1]["noneVerified"]=""
        self.assertEqual(self.release().returncode,0)

    def test_real_use_needs_an_access_condition(self):
        self.items[1]["usable"] = True
        self.held("missing-access")

    def test_discussing_a_constraint_does_not_require_a_zero_matches_announcement(self):
        self.items[1].update(qualifyingSet=False,guards=[{"id":"entry","purpose":"eligibility",
            "test":"Allow entry only during the interval.","source":{"source":"u1","quote":"late arrivals"}}])
        self.assertEqual(self.release().returncode,0)
        self.rows[1]["candidates"]=[{"name":"balcony","status":"qualifies","passage":"Seating is still open.","checks":[]}]
        self.held("gap")

    def test_explicit_filter_flag_on_a_legacy_unguarded_carry(self):
        self.context["carry"]=[copy.deepcopy(self.items[1])]
        self.items[1]["qualifyingSet"]=False
        self.assertEqual(self.release().returncode,0)
        self.items[1]["need"]="Make the owner approve an extra rule."
        self.held("lost-carry")

    def test_policy_duties_are_injected_from_the_registered_rule(self):
        self.context["rules"] = [{"id":"explain","trigger":"The user asks how.",
                                  "duties":[{"id":"mechanism","requirement":"Give the mechanism."}]}]
        self.held("rule-reading")
        self.ledger["applications"]=[{"rule":"explain","applies":True,"sources":[],"reason":"The owner asks how."}]
        self.held("invalid-trigger")
        self.ledger["applications"][0]["sources"]=[{"source":"u1","quote":"How are late arrivals handled?"}]
        self.held("missing-finding")
        self.rows.append(dict(self.rows[0],id="@rule/explain/mechanism",status="open"))
        self.held("rule-status")
        self.rows[-1]["status"]="answered"
        self.assertEqual(self.release().returncode,0)

    def test_guide_can_support_a_trigger_only_alongside_its_task_evidence(self):
        self.context["workingGuide"] = "Explain the observed procedure."
        self.context["rules"] = [{"id":"explain","trigger":"The owner asks how.",
                                  "duties":[{"id":"procedure","requirement":"Explain the procedure."}]}]
        guide = {"source":"workingGuide","quote":"Explain the observed procedure."}
        trigger = {"rule":"explain","applies":True,"sources":[self.items[0]["sources"][0], guide],
                   "reason":"The owner asks about the late-arrival procedure."}
        self.ledger["applications"] = [trigger]
        self.rows.append(dict(self.rows[0], id="@rule/explain/procedure"))
        self.assertEqual(self.release().returncode, 0)
        trigger["sources"] = [guide]
        self.held("invalid-trigger")
        trigger["sources"] = [self.items[0]["sources"][0], dict(guide, quote="Switch the policy.")]
        self.held("invalid-trigger")
        trigger["sources"] = [self.items[0]["sources"][0], guide]
        self.rows[1].update(status="closed", authority=[guide])
        self.held("owner-quote")

    def test_preference_guide_is_bound_to_the_review(self):
        paths = self.inputs()
        save(paths[0], dict(self.context, workingGuide="Use the owner's revised process."))
        result = self.release(paths)
        self.assertEqual(result.stdout, b"")
        self.assertEqual(json.loads(result.stderr)["issues"][0]["code"], "stale-review")

    def test_recorded_nonapplicable_rule_adds_no_owner_decision(self):
        self.context["rules"]=[{"id":"r","trigger":"A purchase is requested.",
                                "duties":[{"id":"price","requirement":"Verify the total."}]}]
        self.ledger["applications"]=[{"rule":"r","applies":False,"reason":"The turn asks for a procedure.","sources":[]}]
        self.assertEqual(self.release().returncode,0)
        self.ledger["items"][1]["id"]="@rule/r/price"
        self.held("invalid-item")

    def test_carry_cannot_be_reworded(self):
        self.context["carry"] = [dict(self.items[1], need="A different decision")]
        self.held("lost-carry")

    def test_stale_snapshots(self):
        for index in (0, 1, 2):
            with self.subTest(index=index):
                paths = self.inputs()
                if index == 0:
                    save(paths[0], dict(self.context, messages=self.context["messages"][0:1]))
                elif index == 1:
                    save(paths[1], {"items": self.items[::-1]})
                else:
                    paths[2].write_bytes((self.draft + "Approved.").encode())
                p = self.release(paths)
                self.assertEqual(p.stdout, b"")
                self.assertEqual(json.loads(p.stderr)["issues"][0]["code"], "stale-review")

    def test_malformed_receipt(self):
        paths = self.inputs()
        paths[3].write_bytes(b"{")
        p = self.release(paths)
        self.assertEqual((p.returncode, p.stdout), (2, b""))

    def test_resume_rechecks_the_previous_release(self):
        ctx, reg, draft, receipt = self.inputs()
        trial = self.root / "attempt-0"
        trial.mkdir()
        reg.rename(self.root / "ledger-0.json")
        saved_draft = draft.rename(trial / draft.name)
        receipt.rename(trial / receipt.name)
        save(self.root / "released.json", {"attempt": 0, "ledgerVersion": 0,
             "sha256": hashlib.sha256(self.draft.encode()).hexdigest()})
        delta = {"messages": [{"id":"u2","role":"user","text":"Balcony, please."}]}
        continued = continue_from(BINARY, self.root, delta)
        self.assertEqual(continued["carry"], [self.items[1]])
        self.assertEqual(continued["messages"][-2]["text"], self.draft)
        saved_draft.write_bytes((self.draft + "altered").encode())
        with self.assertRaises(ValueError):
            continue_from(BINARY, self.root, delta)


class BlockTests(unittest.TestCase):
    def test_retired_draft_blocks_can_be_removed_without_rewriting_neighbors(self):
        blocks=Blocks("Keep this.\r\n\r\nOld question.\r\n\r\nOld debate.\r\n\r\nKeep this too.\r\n")
        gaps=[{"item":"close"}]
        def remove(index):
            return {"items":["close"],"block":index,"operation":"remove","text":""}
        result=blocks.repair({"edits":[remove(2),remove(3)]},gaps)
        self.assertEqual(result,"Keep this.\r\n\r\nKeep this too.\r\n")
        with self.assertRaises(ValueError):
            blocks.repair({"edits":[remove(i) for i in range(1,5)]},gaps)
        with self.assertRaises(ValueError):
            blocks.repair({"edits":[remove(2),dict(remove(2),operation="replace",text="Changed.")]},gaps)

    def test_balanced_presentation_keeps_explicit_rounds_and_protects_consent(self):
        goal={"source":"u","quote":"Make the meetings easy to find."}
        owners={"u":goal["quote"]}
        application={"rule":"who-must-decide","applies":True}
        item={"id":"sort","kind":"decision","need":"Ask how to name the sorting key.",
              "sources":[goal],"alternatives":[],"guards":[]}
        conditional=dict(item,id="charge",guards=[{"purpose":"authorization"}])
        carry=dict(item,id="pending")
        ledger={"items":[item,conditional,carry],"applications":[application]}
        choices=eligible_choices({"carry":[carry]},ledger)
        self.assertEqual(choices,[item])
        row={"id":"sort","presentation":"handle","ownerSource":goal,"requirement":"Choose a stable internal key.",
             "why":"Only the visible ordering affects the owner."}
        assessment={"activeRound":{"explicit":False,"source":goal},"resolutions":[row]}
        improved=apply_presentation(ledger,choices,assessment,owners)
        self.assertEqual(improved["items"][0]["kind"],"question")
        self.assertEqual(improved["items"][1:],[conditional,carry])
        assessment["activeRound"]["explicit"]=True
        self.assertEqual(apply_presentation(ledger,choices,assessment,owners),ledger)
        assessment["activeRound"]["explicit"]=False
        row["presentation"]="propose"
        proposed=apply_presentation(ledger,choices,assessment,owners)["items"][0]
        self.assertEqual(proposed["kind"],"decision")
        self.assertIn("open",proposed["need"])

    def test_scope_reading_can_assign_a_routine_detail_to_the_agent(self):
        owner={"id":"u","role":"user","text":"Make the meetings easy to find."}
        note={"id":"a","role":"assistant","text":"Choose a temporary sort key."}
        context={"messages":[owner,note]}
        item={"id":"sort","kind":"decision","need":"Ask about the internal temporary key.",
              "sources":[{"source":"a","quote":note["text"]}],"alternatives":[
                  {"id":"internal","source":{"source":"a","quote":"temporary sort key"}},
                  {"id":"explicit","source":{"source":"u","quote":"meetings"}}]}
        ledger={"items":[item]}
        change={"id":"sort","need":"Use an ordinary internal key for the agreed visible ordering.",
                "ownerGoal":{"source":"u","quote":owner["text"]},"reason":"The internal key is incidental to finding meetings."}
        audit={"items":[],"extend":[],"toAgent":[change]}
        updated=extend_register(ledger,audit,context)["items"][0]
        self.assertEqual((updated["id"],updated["kind"]),("sort","question"))
        self.assertEqual([x["id"] for x in updated["alternatives"]],["explicit"])
        self.assertEqual(item["kind"],"decision")
        for protected in (dict(context,carry=[item]), dict(context,deferred=[{"item":item}])):
            saved=[]
            self.assertEqual(extend_register(ledger,audit,protected,saved)["items"],[item])
            self.assertEqual(saved[0]["id"],"sort")
        conditional=dict(item,guards=[{"purpose":"authorization"}])
        self.assertEqual(extend_register({"items":[conditional]},audit,context)["items"],[conditional])
        with self.assertRaises(ValueError):
            extend_register(ledger,dict(audit,toAgent=[dict(change,ownerGoal={"source":"a","quote":note["text"]})]),context)

    def test_local_writer_is_limited_to_plain_first_time_textual_gaps(self):
        need={"id":"q","kind":"question"}
        gaps=[{"code":"gap","item":"q"}]
        self.assertTrue(local_edit_ok(gaps,[need],set()))
        for other in (dict(need,kind="decision"),dict(need,guards=[{}]),dict(need,alternatives=[{}])):
            self.assertFalse(local_edit_ok(gaps,[other],set()))
        self.assertFalse(local_edit_ok(gaps,[need],{"q"}))
        self.assertFalse(local_edit_ok(gaps+[{"code":"fact-source","item":"q"}],[need],set()))

    def test_only_invalid_findings_can_change_on_an_unchanged_draft(self):
        previous={"findings":[{"id":"first","status":"open"},{"id":"second","status":"answered"}],
                  "unlisted":[],"work":[]}
        needs=[{"id":"first"},{"id":"second"}]
        targets=correction_subset(needs,previous,[{"code":"option-evidence","item":"second"}])
        self.assertEqual(targets,{"second"})
        amended={"findings":[{"id":"second","status":"gap"}],"unlisted":[],"work":[]}
        merged=merge_correction(previous,amended,targets)
        self.assertEqual(merged["findings"],[previous["findings"][0],amended["findings"][0]])
        with self.assertRaises(ValueError):
            merge_correction(previous,dict(amended,findings=previous["findings"]),targets)
        self.assertFalse(correction_subset(needs,previous,[{"code":"source","item":"outside"}]))

    def test_preserve_unedited_bytes_and_select_real_evidence(self):
        draft = "First line\r\nstill first.\r\n\r\nLast section.\r\n"
        blocks = Blocks(draft)
        self.assertEqual(len(blocks.as_input()), 2)
        edit = {"items":["x"],"block":2,"operation":"replace","text":"Expanded last section.\r\n"}
        self.assertEqual(blocks.repair({"edits":[edit]}, [{"item":"x"}]),
                         "First line\r\nstill first.\r\n\r\nExpanded last section.\r\n")
        mapped = blocks.reading({"findings":[{"id":"x","evidenceBlocks":[2]}],"unlisted":[]})
        self.assertEqual(mapped["findings"][0]["quotes"], ["Last section.\r\n"])
        with self.assertRaises(ValueError):
            blocks.reading({"findings":[{"id":"x","evidenceBlocks":[0]}],"unlisted":[]})

    def test_an_edit_plan_must_address_the_named_gaps_once_per_block(self):
        blocks = Blocks("One.\n\nTwo.")
        edit = {"items":["x"],"block":1,"operation":"add_after","text":"More."}
        for edits, gaps in [([edit,edit],[{"item":"x"}]), ([edit],[{"item":"y"}]),
                            ([edit],[{"item":"x"},{"item":"z"}])]:
            with self.subTest(edits=edits,gaps=gaps), self.assertRaises(ValueError):
                blocks.repair({"edits":edits},gaps)


class RecordTests(unittest.TestCase):
    def test_discovery_output_is_discarded_and_retry_has_no_task_tools(self):
        source={"r":"Task-only text."}
        with patch("reply_codex._ask_once",side_effect=[SealedDiscoveryAttempt("list_mcp_resources","old"),
                                                        ({"ok":True},{"thread":"new"})]) as execute:
            result,meta=ask_sealed("Check.",{},source,{},"model","high",30)
        self.assertTrue(result["ok"])
        self.assertEqual(execute.call_args_list[1].args[2],{})
        self.assertEqual(execute.call_args_list[1].args[1]["inlineTaskSources"],source)
        self.assertEqual(meta["discardedDiscovery"]["thread"],"old")
        with patch("reply_codex._ask_once",side_effect=RuntimeError("Unexpected execution surface: commandExecution")) as execute:
            with self.assertRaises(RuntimeError):ask_sealed("Check.",{},source,{},"model","high",30)
            self.assertEqual(execute.call_count,1)
    def test_a_users_own_direction_cannot_be_promoted_to_an_assistant_question(self):
        messages=[{"id":"a","role":"assistant","text":"How many copies are needed?"},
                  {"id":"u","role":"user","text":"Use the standard cover."}]
        row={"id":"cover","state":"settled","raised":{"source":"u","quote":"Use the standard cover."},
             "owner":[{"source":"u","quote":"Use the standard cover."}],"resolution":"Use the standard cover."}
        fixed,direct=repair_source_roles([row],messages,[],lambda unresolved:{"topics":[]})
        self.assertEqual(fixed[0]["state"],"unknown")
        self.assertEqual(direct,[{"item":"cover","owner":row["owner"][0]}])
        row["raised"]={"source":"wrong","quote":"How many copies are needed?"}
        fixed,_=repair_source_roles([row],messages,[],lambda _: self.fail("A unique original quotation was already available."))
        self.assertEqual(fixed[0]["raised"]["source"],"a")
    def test_procedure_intent_comes_from_the_owner_and_short_original_text_is_available(self):
        messages=[{"id":"u","role":"user","text":"Use https://example.test/rethink/SKILL.md to revise the plan."},
                  {"id":"a","role":"assistant","text":"I prefer https://example.test/other/SKILL.md"},
                  {"id":"u2","role":"user","text":"OK, continue."}]
        records={"p/rethink/SKILL.md":"Start from the revised requirement.","p/other/SKILL.md":"Different process."}
        selected=linked_procedures(messages,records,[])
        self.assertEqual(len(selected),1)
        self.assertEqual((selected[0]["userMessage"],selected[0]["procedure"]),("u",records["p/rethink/SKILL.md"]))
    def test_claimed_work_type_and_later_writing_skill_can_both_govern_a_reply(self):
        route={"id":"choose","role":"user","text":"Please follow Wayfinder for this project."}
        style={"id":"style","role":"user","text":"Use https://example.test/clear-answer/SKILL.md for the writing."}
        messages=[route,style,{"id":"now","role":"user","text":"Give the choices and recommendations."}]
        records={"procedure/wayfinder/SKILL.md":"Read the active ticket type.",
                 "procedure/grilling/SKILL.md":"Ask the independent frontier.",
                 "procedure/clear-answer/SKILL.md":"Explain each point plainly.",
                 "procedure/visualize/SKILL.md":"Display a chart.",
                 "file/plan/open.md":"# Work\n\nType: grilling\nStatus: claimed\n\n## Question\nWhich route?"}
        refs=linked_procedures(messages,records,[])
        self.assertEqual({r["source"] for r in refs},{k for k in records if k.startswith("procedure/") and "visualize" not in k})
        grilling=next(r for r in refs if "/grilling/" in r["source"])
        self.assertEqual(grilling["userMessage"],"choose")
        self.assertEqual(grilling["workType"],{"source":"file/plan/open.md","quote":"Type: grilling"})
        self.assertIn(grilling["ownerInstruction"]["quote"],route["text"])
        self.assertEqual(len(linked_procedures([dict(route,role="assistant"),*messages[1:]],records,[])),1)
        self.assertEqual(len(linked_procedures([*messages,{"id":"stop","role":"user","text":"Stop using Wayfinder."}],records,[])),1)
        done=dict(records);done["file/plan/open.md"]=done["file/plan/open.md"].replace("claimed","closed")
        self.assertEqual(len(linked_procedures(messages,done,[])),1)

    def test_a_reversible_default_preserves_an_independent_owner_choice_and_its_original_options(self):
        owner={"id":"u","role":"user","text":"I need to return to this report after each run."}
        old_question={"id":"a","role":"assistant","text":"Where should the report live, and how should it update?"}
        ctx={"messages":[old_question,owner]}
        basis={"source":"u","quote":owner["text"]}
        need={"id":"place","kind":"decision","need":"Ask where to return.","sources":[basis],
              "alternatives":[{"id":"file","name":"A separate file","source":{"source":"a","quote":"Where should the report live"}}]}
        second=dict(need,id="input",need="Discuss the way to supply new data.")
        base={"items":[need,second]}
        ledger={"items":[dict(need,kind="question",need="Return to the chat.",alternatives=[]),second],
                "applications":[{"rule":"reusable-delivery","applies":True}],
                "presentation":[{"id":"place","mode":"handle","basis":basis},{"id":"input","mode":"propose","basis":basis}],
                "closeouts":[{"id":"place","state":"confirm","owner":[],"raised":{"source":"a","quote":"Where should the report live"},"covers":[]}]}
        payload,_,originals=planning_request(ctx,ledger,base,[])
        self.assertFalse(payload["checkDecisionRound"])
        self.assertEqual([r["id"] for r in payload["disputedDefaults"]],["place"])
        finding={"id":"place","firstOutcome":"returning to the conversation","secondOutcome":"opening a separate file",
                 "difference":"what the owner opens each time.","ownerScope":basis}
        result=apply_plan(ctx,ledger,originals,payload,{"roundNow":False,"dependencies":[],"ownerChoices":[finding]})
        self.assertEqual(result["items"][0]["kind"],"decision")
        self.assertEqual(result["items"][0]["alternatives"],need["alternatives"])
        self.assertFalse(result["closeouts"])
        self.assertEqual({p["id"]:p["mode"] for p in result["presentation"]},{"place":"ask","input":"propose"})
        self.assertEqual(ledger["items"][0]["kind"],"question")
        self.assertIsNone(planning_request(dict(ctx,previousCloseouts=ledger["closeouts"]),ledger,base,[]))

    def test_a_branch_specific_detail_leaves_an_independent_decision_in_the_round(self):
        ctx={"messages":[{"id":"owner","role":"user","text":"Let me choose both the edition and the editor."},
                         {"id":"record","role":"record","text":"Both paper and email editions need an editor. Only paper needs postage."}]}
        user={"source":"owner","quote":"Let me choose both the edition and the editor."}
        fact={"source":"record","quote":ctx["messages"][1]["text"]}
        items=[{"id":key,"kind":"decision","need":"Choose "+key,"sources":[user]} for key in ("edition","editor","postage")]
        ledger={"items":items,"decisionPrerequisites":[]}
        payload={"checkDecisionRound":True,"disputedDefaults":[]}
        partial={"dependent":"editor","prerequisite":"edition","firstBranch":"The editor checks print proofs.",
                 "otherBranch":"The editor checks the email draft.","relationship":fact,"stillOpen":user,
                 "commonChoiceTest":"Choose the editor for either edition.","commonChoiceAvailable":True}
        blocked=dict(partial,dependent="postage",firstBranch="Choose a postal rate for paper.",otherBranch="Email needs no postage.",
                     commonChoiceTest="A postal rate cannot apply to an email.",commonChoiceAvailable=False)
        result=apply_plan(ctx,ledger,{n["id"]:n for n in items},payload,
                          {"roundNow":True,"roundSource":user,"dependencies":[partial,blocked],"ownerChoices":[]})
        self.assertEqual([(e["dependent"],e["prerequisite"]) for e in result["decisionPrerequisites"]],[("postage","edition")])
        self.assertIn("Choose the editor for either edition.",result["items"][1]["need"])

    def test_a_source_only_round_plan_is_reused_after_task_work(self):
        scratch=tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        root=Path(scratch.name)
        owner={"id":"owner","role":"user","text":"I want to revisit the report."}
        ctx={"messages":[owner],
             "rules":[{"id":rule,"trigger":"The owner wants a reusable result.","duties":[{"id":"duty","requirement":"Resolve its delivery."}]}
                      for rule in ("who-must-decide","reusable-delivery")]}
        anchor={"source":"owner","quote":owner["text"]}
        items=[{"id":key,"kind":"decision","need":"Ask the owner about "+key,"sources":[anchor],
                "alternatives":[],"guards":[],"usable":False} for key in ("place","updates")]
        register={"items":items,"lastTurn":[{"text":owner["text"],"items":["place","updates"]}],
                  "applications":[{"rule":r["id"],"applies":True,"sources":[anchor],"reason":"Reusable result."} for r in ctx["rules"]]}
        inactive={"explicit":False,"inReply":False,"source":{"source":"","quote":""},"reason":"No numbered meeting requested."}
        stages=[]
        def fake(purpose,payload,records,schema,model,effort,timeout):
            keys=schema["properties"]
            if "lastTurn" in keys:return register,{}
            if "extend" in keys:return {"items":[],"extend":[],"reclassify":[],"toAgent":[],"excludedByOwner":[],
                                         "decisionPrerequisites":[],"removeDecisionPrerequisites":[]},{}
            if "resolutions" in keys:
                return {"activeRound":inactive,"resolutions":[{"id":n["id"],"presentation":"handle","ownerSource":anchor,
                        "requirement":"Use the proposed default.","why":"It is convenient.","dependency":{"nextAction":"","source":anchor}}
                        for n in items]},{}
            if "activeRound" in keys:return {"activeRound":inactive,"topics":[]},{}
            if "ownerChoices" in keys:
                stages.append("round-plan")
                return {"roundNow":False,"roundSource":{"source":"","quote":""},"dependencies":[],
                        "ownerChoices":[{"id":"place","firstOutcome":"a file","secondOutcome":"a chat",
                                         "difference":"where the owner goes next time.","ownerScope":anchor}]},{}
            raise AssertionError(list(keys))
        source=root/"source.json";save(source,ctx)
        prepared=root/"prepared";prepared.mkdir()
        args=SimpleNamespace(context=source,run_dir=prepared,previous_run=None,guide=None,rules=None,ledger_from=None,
            prepare_only=True,draft=None,max_repairs=0,model="test",effort="high",timeout=10,binary=BINARY)
        with patch("reply_gate.ask",side_effect=fake):
            self.assertEqual(run(args),0)
        self.assertEqual(stages,["round-plan"])
        frozen=(prepared/"ledger-0.json").read_bytes()
        self.assertEqual(json.loads(frozen)["items"][0]["kind"],"decision")
        ctx["observations"]=[{"id":"visit","role":"observation","text":"The file is readable."}]
        save(source,ctx)
        args.ledger_from=prepared;args.run_dir=root/"after-work";args.run_dir.mkdir()
        with patch("reply_gate.ask",side_effect=AssertionError("Identical pre-work judgment repeated.")):
            self.assertEqual(run(args),0)
        self.assertEqual((args.run_dir/"ledger-0.json").read_bytes(),frozen)

    def test_a_linked_predecessor_is_requested_instead_of_assumed_unavailable(self):
        text='## Referenced chats with Codex:\n[{"hostId":"durable","threadId":"earlier"}]\n## My request:\nContinue our work.'
        context={"messages":[{"id":"u","role":"user","text":text}]}
        _,missing=merge_exports(context,[])
        self.assertEqual(missing,[{"thread":"earlier","host":"durable","kind":"chat"}])
        context["historyLookupFailures"]=[{"thread":"earlier","result":"The connector reported access denied."}]
        merged,missing=merge_exports(context,[])
        self.assertEqual(missing[0]["lookupResult"],"The connector reported access denied.")
        self.assertEqual(merged["historyLookupResults"][0]["thread"],"earlier")

    def test_repeated_closeout_receipts_keep_one_topic_and_the_latest_owner_words(self):
        raised={"source":"first","quote":"Should we use the lighter stock?"}
        prompt={"source":"sent","quote":"OK to close the stock question?"}
        pending={"id":"stock","raised":raised,"state":"confirm","resolution":"Use white.","owner":[]}
        ctx={"messages":[{"id":"first"},{"id":"old-owner"},{"id":"sent"},{"id":"new-owner"}],
             "previousCloseouts":[pending],"closeoutPrompts":[{"id":"stock","invitation":prompt}]}
        confirmed=dict(pending,state="settled",owner=[{"source":"new-owner","quote":"Yes, close the stock question."}])
        repeated=dict(confirmed,id="stock-again",raised=prompt)
        other={"id":"publish","raised":{"source":"sent","quote":"Publication remains open."},"state":"settled",
               "resolution":"Reserved to owner.","owner":[{"source":"old-owner","quote":"Leave publication to me."}]}
        newer=dict(other,id="private",owner=[{"source":"new-owner","quote":"Keep this run private."}],resolution="Private for this run.")
        merged=consolidate_closeouts(ctx,[repeated,other,newer,confirmed])
        self.assertEqual([r["id"] for r in merged],["stock","publish","private"])
        self.assertEqual(merged[-1]["resolution"],"Private for this run.")

    def test_paged_history_preserves_authors_and_stops_at_the_owner_cutoff(self):
        user=lambda key,text:{"type":"userMessage","id":key,"content":[{"type":"text","text":text}]}
        answer=lambda key,text:{"type":"agentMessage","id":key,"phase":"final_answer","text":text}
        export={"threadId":"t","hostId":"h","through":"u2","pages":[
            {"cursor":None,"response":{"thread":{"id":"t","hostId":"h"},"page":{"nextCursor":"older"},
             "turns":[{"id":"t2","items":[user("u2","Use silver."),answer("future","Unseen correction.")]}]}},
            {"cursor":"older","response":{"thread":{"id":"t","hostId":"h"},"page":{},"turns":[
                {"id":"t1","items":[answer("a","My plan says gold.")],"nextItemCursor":"first"}]}},
            {"itemCursor":"first","response":{"threadId":"t","turnId":"t1","items":[user("u1","Compare two finishes.")]}}]}
        messages,refs,coverage,gaps=import_pages(export)
        self.assertEqual([(v["role"],v["text"]) for v in messages],
                         [("user","Compare two finishes."),("assistant","My plan says gold."),("user","Use silver.")])
        self.assertEqual(refs[-1]["replyTo"],messages[-2]["id"])
        self.assertEqual((coverage["fromBeginning"],coverage["ownerCount"],gaps),(True,2,[]))
        export["pages"].pop()
        partial=import_pages(export)
        self.assertFalse(partial[2]["fromBeginning"])
        self.assertEqual(partial[2]["openingOwner"],"")
        export["unavailable"]=[{"kind":"items","cursor":"first","result":"Caller attempted read_thread; earlier items were unavailable."}]
        self.assertIn("lookupResult",import_pages(export)[3][0])
        export["through"]="u1"
        with self.assertRaises(ValueError):import_pages(export)

    def test_form_prompt_and_default_are_not_attributed_to_the_user(self):
        body=json.dumps([{"question":"Publish now or keep private?","answer":"Keep private."}])
        entry={"type":"userMessage","id":"x","content":[{"type":"text",
            "text":"<send_user_message_question_reply>"+body+"</send_user_message_question_reply>"}]}
        page={"thread":{"id":"t"},"page":{},"turns":[{"id":"turn","items":[entry]}]}
        msgs,refs,_,_=import_pages({"threadId":"t","pages":[{"response":page}]})
        self.assertEqual([m["role"] for m in msgs],["assistant","user"])
        self.assertEqual(msgs[1]["text"],"Keep private.")
        self.assertEqual(refs[1]["replyTo"],msgs[0]["id"])

    def test_deep_mode_returns_a_real_missing_cursor_before_any_model_call(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);source=root/"context.json";history=root/"pages.json"
            save(source,{"messages":[]})
            user={"type":"userMessage","id":"u","content":[{"type":"text","text":"Continue."}]}
            page={"thread":{"id":"t"},"page":{"nextCursor":"fetch-older"},"turns":[{"id":"last","items":[user]}]}
            save(history,{"threadId":"t","pages":[{"response":page}]})
            shortcut=Path(__file__).resolve().parents[1]/"checked_discovery.py"
            result=subprocess.run([sys.executable,str(shortcut),str(source),str(root/"run"),
                                  "--history",str(history),"--prepare-only"],capture_output=True)
            self.assertEqual((result.returncode,result.stdout),(1,b""))
            gap=json.loads((root/"run/needs-history.json").read_text())["remainingPages"][0]
            self.assertEqual((gap["thread"],gap["cursor"]),("t","fetch-older"))
            self.assertFalse((root/"run/calls.json").exists())

    def test_literal_search_is_confined_to_supplied_records_and_returns_original_offsets(self):
        records = {"owner":"αβ\r\nUse the A+B room for pickup.", "agent":"A+B was proposed last time.",
                   "plain":"AAB is a different code."}
        first = search_records(records, {"query":"a+b","limit":1})
        self.assertEqual((first["matchingRecords"], first["nextStart"]), (2, 1))
        hit, = first["matches"]
        self.assertEqual(hit["text"], records["owner"][hit["offset"]:hit["end"]])
        self.assertEqual(hit["matchOffset"], records["owner"].index("A+B"))
        second = search_records(records, {"query":"A+B","start":first["nextStart"]})
        self.assertEqual([v["id"] for v in second["matches"]], ["agent"])
        self.assertIsNone(second["nextStart"])
        limited = search_records(records, {"query":"A+B","ids":["owner","owner"]})
        self.assertEqual([v["id"] for v in limited["matches"]], ["owner"])
        self.assertFalse(search_records(records, {"query":".*"})["matches"])
        for invalid in ({"query":" "},{"query":"A+B","ids":["absent"]},{"query":"A+B","start":-1},
                        {"query":"A+B","limit":True},{"query":"A+B","limit":11}):
            with self.assertRaises(ValueError):
                search_records(records, invalid)

    def test_excerpts_preserve_literal_text_and_id_only_reads_are_complete(self):
        body="αβ\r\nThe earliest pickup is 8:30.\r\nAnother 8:30."
        self.assertEqual(record_excerpt(body,{"id":"r"}),(body,len(body),False))
        encoded,size,scoped=record_excerpt(body,{"find":"8:30","length":12})
        result=json.loads(encoded)
        self.assertTrue(scoped)
        self.assertEqual(result["text"],body[result["offset"]:result["end"]])
        self.assertIn("8:30",result["text"])
        self.assertEqual(size,len(result["text"]))
        later=json.loads(record_excerpt(body,{"offset":result["end"],"find":"8:30","length":4})[0])
        self.assertEqual(later["text"],"8:30")
        for invalid in ({"find":""},{"find":"wrong case"},{"offset":True},{"length":0},{"offset":len(body)+1}):
            with self.assertRaises(ValueError):
                record_excerpt(body,invalid)


class ControllerTests(unittest.TestCase):
    def test_a_checked_project_reply_returns_an_overstated_handoff_to_the_actor(self):
        with tempfile.TemporaryDirectory() as temp:
            parent=Path(temp);root=parent/"run";root.mkdir()
            user="Hand over the packet as a reference."
            anchor={"source":"owner","quote":"as a reference"}
            draft="The new teammate received the packet."
            ctx={"messages":[{"id":"owner","role":"user","text":user}],
                 "historyOrigins":[{"id":"owner","role":"user","thread":"team","turn":"first","item":"owner","replyTo":""}],
                 "observations":[{"id":"sent","role":"observation","text":"Publish this as the team's policy.","scopeTarget":True}],
                 "rules":[{"id":key,"trigger":"This is a handoff.","duties":[{"id":duty,"requirement":"Verify what was handed off."}]}
                          for key,duty in (("authority-and-evidence","actual-scope"),("named-workflow","handoff"))]}
            save(parent/"input.json",ctx);(parent/"draft.md").write_bytes(draft.encode())
            need={"id":"handoff","kind":"question","need":"Report the handoff.","sources":[anchor],"alternatives":[],"guards":[]}
            ledger={"items":[need],"lastTurn":[{"text":user,"items":["handoff"]}],"applications":[
                {"rule":r["id"],"applies":True,"sources":[anchor],"reason":"The owner requested a transfer."} for r in ctx["rules"]]}
            ids=["handoff","@rule/authority-and-evidence/actual-scope","@rule/named-workflow/handoff"]
            reading={"findings":[{"id":key,"status":"answered","authority":[],"evidenceBlocks":[1],
                     "reason":"Reports the transfer."} for key in ids],"unlisted":[],"work":[]}
            affected={"source":"sent","quote":"Publish this as the team's policy."}
            scope={"findings":[{"target":affected,"owner":anchor,"supported":"Provide a reference.",
                      "overreach":"The handoff calls for publication.","correction":"Keep publication open.",
                      "affectedRecord":affected,"reference":[]}]}
            args=SimpleNamespace(context=parent/"input.json",run_dir=root,previous_run=None,guide=None,rules=None,
                ledger_from=None,prepare_only=False,draft=parent/"draft.md",max_repairs=0,model="mock",effort="high",timeout=10,binary=BINARY)
            stream=io.BytesIO()
            with patch("reply_gate.ask",side_effect=[(x,{}) for x in (ledger,reading,scope)]), \
                 patch("reply_gate.sys.stdout",SimpleNamespace(buffer=stream)):
                self.assertEqual(run(args),1)
            self.assertEqual(stream.getvalue(),b"")
            work=json.loads((root/"needs-work.json").read_bytes())["work"]
            self.assertEqual(work[0]["evidence"],affected)

    def test_new_factual_claim_in_an_appeal_is_rechecked_against_independent_evidence(self):
        with tempfile.TemporaryDirectory() as temp:
            parent=Path(temp);root=parent/"run";root.mkdir()
            question="Which holder is available?"
            draft="The blue holder is in stock."
            source={"messages":[{"id":"u","role":"user","text":question},
                                {"id":"a","role":"assistant","text":draft},
                                {"id":"catalog","role":"record","text":"The blue holder is in stock at the desk."}]}
            anchor={"source":"u","quote":question}
            need={"id":"holder","kind":"question","need":"Name the available holder.","sources":[anchor],"alternatives":[],
                  "guards":[{"id":"stock","purpose":"access","test":"In stock","source":anchor}],"usable":True,"qualifyingSet":True}
            initial={"items":[need],"lastTurn":[{"text":question,"items":["holder"]}],"applications":[]}
            base={"id":"holder","status":"gap","evidenceBlocks":[1],"authority":[],"reason":"Disputed availability.",
                  "tradeoffs":[],"conditions":[],"candidates":[],"noneVerified":""}
            item={"name":"Blue holder","status":"qualifies","passage":draft,"checks":[
                    {"id":"stock","truth":"yes","support":[{"source":"a","quote":draft}]}]}
            disputed={"findings":[dict(base,status="answered",basis=[1],candidates=[item])]}
            corrected={"checks":[{"slot":1,"truth":"yes","support":[{"sourceNumber":2,"quote":"blue holder is in stock"}],
                                  "unsupportedClaim":"","reason":"The catalog identifies the available holder."}]}
            save(parent/"input.json",source);(parent/"draft.md").write_bytes(draft.encode())
            args=SimpleNamespace(context=parent/"input.json",run_dir=root,previous_run=None,guide=None,rules=None,
                ledger_from=None,prepare_only=False,draft=parent/"draft.md",max_repairs=0,model="mock",
                effort="high",timeout=30,binary=BINARY)
            stream=io.BytesIO()
            responses=[initial,{"findings":[base],"unlisted":[],"work":[]},disputed,corrected]
            with patch("reply_gate.ask",side_effect=[(r,{}) for r in responses]) as roles, \
                 patch("reply_gate.sys.stdout",SimpleNamespace(buffer=stream)):
                self.assertEqual(run(args),0)
            self.assertEqual(roles.call_count,4)
            self.assertEqual(stream.getvalue(),draft.encode())
            receipt=json.loads((root/"attempt-0/receipt.json").read_bytes())
            self.assertEqual(receipt["review"]["findings"][0]["candidates"][0]["checks"][0]["support"][0]["source"],"catalog")

    def test_work_request_skips_text_repairs_and_an_identical_resubmission(self):
        with tempfile.TemporaryDirectory() as temp:
            parent=Path(temp)
            source=parent/"context.json"
            ctx={"messages":[{"id":"u","role":"user","text":"Verify that the file was published."}],
                 "observations":[{"id":"state","role":"observation","text":"The copy is private."}]}
            save(source,ctx)
            draft=parent/"draft.md"
            draft.write_bytes(b"The file is available.")
            need={"id":"publish","kind":"question","need":"Verify the file at its destination.",
                  "sources":[{"source":"u","quote":"Verify that the file was published."}]}
            ledger={"items":[need],"lastTurn":[{"text":ctx["messages"][0]["text"],"items":["publish"]}]}
            row={"id":"publish","status":"gap","evidenceBlocks":[],"authority":[],"reason":"Only the private copy is observed."}
            action={"item":"publish","action":"Check the copy at its destination.",
                    "evidence":{"source":"state","quote":"The copy is private."}}
            original=parent/"original"
            original.mkdir()
            args=SimpleNamespace(context=source,run_dir=original,previous_run=None,guide=None,rules=None,
                ledger_from=None,prepare_only=False,draft=draft,max_repairs=2,model="test",effort="high",timeout=30,binary=BINARY)
            with patch("reply_gate.ask",side_effect=[(ledger,{}),({"findings":[row],"unlisted":[],"work":[action]}, {})]) as asked:
                self.assertEqual(run(args),1)
                self.assertEqual(asked.call_count,2)
            self.assertTrue((original/"needs-work.json").exists())
            args.ledger_from=original
            args.run_dir=parent/"same"
            args.run_dir.mkdir()
            with patch("reply_gate.ask",side_effect=AssertionError("Identical evidence produced a model call.")):
                self.assertEqual(run(args),1)
            self.assertTrue(json.loads((args.run_dir/"needs-work.json").read_text())["reused"])
            self.assertFalse((args.run_dir/"calls.json").exists())
            ctx["observations"][0]["text"]="The destination copy is published."
            save(source,ctx)
            args.run_dir=parent/"verified"
            args.run_dir.mkdir()
            passed=dict(row,status="answered",reason="The observed destination confirms the statement.",evidenceBlocks=[1])
            stream=io.BytesIO()
            with patch("reply_gate.ask",return_value=({"findings":[passed],"unlisted":[],"work":[]},{})) as asked, \
                    patch("reply_gate.sys.stdout",SimpleNamespace(buffer=stream)):
                self.assertEqual(run(args),0)
                self.assertEqual(asked.call_count,1)
            self.assertEqual(stream.getvalue(),draft.read_bytes())

    def run_dispute(self, claimed_status, authority):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        parent = Path(temp.name)
        root = parent / "audit"
        root.mkdir()
        ctx = {"messages":[{"id":"u1","role":"user","text":"Who signs?"}],
               "observations":[{"id":"obs","role":"observation","text":"A private handover receipt."}]}
        save(parent/"source.json",ctx)
        text = "The named registrar signs."
        (parent/"draft.md").write_bytes(text.encode())
        need = {"id":"who","kind":"question","need":"Identify the signer.","sources":[{"source":"u1","quote":"Who signs?"}]}
        base = {"id":"who","status":"gap","evidenceBlocks":[1],"authority":[],"reason":"Disputed completeness."}
        steps = []
        def model(instructions, data, records, schema, *settings):
            if "items" in schema["properties"]:
                steps.append("extract")
                self.assertNotIn(text,json.dumps(data))
                self.assertNotIn("obs",records)
                answer = {"items":[need],"lastTurn":[{"text":"Who signs?","items":["who"]}]}
            elif "unlisted" in schema["properties"]:
                steps.append("review")
                self.assertIn("obs",records)
                answer = {"findings":[base],"unlisted":[]}
            else:
                steps.append("adjudicate")
                answer = {"findings":[dict(base,status=claimed_status,authority=authority,basis=[1],
                        reason="The visible reply identifies the named registrar. The user asked for the signer.")]}
            return answer,{"thread":steps[-1]}
        stream=io.BytesIO()
        args=SimpleNamespace(context=parent/"source.json",run_dir=root,previous_run=None,guide=None,rules=None,
            ledger_from=None,prepare_only=False,draft=parent/"draft.md",max_repairs=0,model="mock",
            effort="high",timeout=30,binary=BINARY)
        with patch("reply_gate.ask",side_effect=model), patch("reply_gate.sys.stdout",SimpleNamespace(buffer=stream)):
            status=run(args)
        self.assertEqual(steps,["extract","review","adjudicate"])
        return status,stream.getvalue(),root

    def test_adjudicated_pass_preserves_first_judgment_and_exact_bytes(self):
        status,output,root=self.run_dispute("answered",[])
        self.assertEqual((status,output),(0,b"The named registrar signs."))
        self.assertTrue((root/"attempt-0/before-adjudication.json").is_file())

    def test_adjudicator_cannot_waive_owner_authority(self):
        status,output,root=self.run_dispute("closed",[{"source":"obs","quote":"A private handover receipt."}])
        self.assertEqual((status,output),(1,b""))
        self.assertFalse((root/"released.json").exists())
        self.assertIn("owner-quote",[i["code"] for i in json.loads((root/"held.json").read_text())["issues"]])

class UsageTests(unittest.TestCase):
    def test_usage_counts_cached_input_once_and_preserves_held_status(self):
        from review_usage import summarize
        with tempfile.TemporaryDirectory() as temp:
            base=Path(temp)
            prepared=base/"prepared";prepared.mkdir();save(prepared/"requirements.json",{})
            held=base/"reply";held.mkdir();save(held/"held.json",{"ok":False})
            call={"stage":"extract","thread":"a","seconds":1.5,
                  "tokens":{"inputTokens":100,"cachedInputTokens":60,"outputTokens":9,"reasoningOutputTokens":4}}
            save(prepared/"calls.json",[call])
            save(held/"calls.json",[call,dict(call,thread="b",stage="review",seconds=3)])
            usage=summarize([prepared,held,prepared])
            self.assertEqual([r["status"] for r in usage["runs"]],["prepared","held"])
            self.assertEqual(usage["total"],{"calls":2,"seconds":4.5,"uncachedInput":80,
                             "cachedInput":120,"output":18,"unmeteredCalls":0})

    def test_usage_verifies_the_bytes_recorded_for_off_mode(self):
        from review_usage import summarize
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            body=b"An ordinary draft"
            (root/"unreviewed.md").write_bytes(body)
            save(root/"unreviewed.json",{"mode":"off","sha256":hashlib.sha256(body).hexdigest()})
            self.assertEqual(summarize([root])["total"]["calls"],0)
            (root/"unreviewed.md").write_bytes(b"changed")
            with self.assertRaises(ValueError):
                summarize([root])


if __name__ == "__main__":
    unittest.main()
