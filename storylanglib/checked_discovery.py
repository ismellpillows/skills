"""Use the bundled working guide and rulebook with the private reply gate."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root / "tools"))
from reply_gate import main

if __name__ == "__main__":
    sys.argv[1:1] = ["--guide", str(root / "skill/references/working-guide.md"),
                     "--rules", str(root / "examples/reply-review/discovery-rules.json")]
    raise SystemExit(main(allow_toggle=True))
