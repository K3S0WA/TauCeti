from pathlib import Path
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
failed = False
for arg in sys.argv[1:]:
    text = Path(arg).read_text()
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", text, re.S)
    print(f"{arg}: {len(reports)} axiom reports")
    if not reports:
        failed = True
        print("  ERROR: no reports")
    for name, body in reports:
        axioms = {item.strip() for item in body.replace("\n", " ").split(",") if item.strip()}
        print(f"  {name}: {sorted(axioms)}")
        if not axioms <= allowed:
            failed = True
            print(f"  ERROR: nonstandard axioms: {sorted(axioms - allowed)}")
sys.exit(1 if failed else 0)
