from pathlib import Path
import re, sys
start = re.compile(r"^(?:(?:@\[[^]]*\]|public|private|protected|noncomputable|nonrec|partial|local|scoped)\s+)*(?:def|abbrev|theorem|lemma|instance|structure|class)\b(?:\s+([^\s:(]+))?")
failed = False
for arg in sys.argv[1:]:
    path = Path(arg)
    lines = path.read_text().splitlines()
    decls = []
    for i, line in enumerate(lines):
        m = start.match(line)
        if m:
            decls.append((i, m.group(1) or "<anonymous>"))
    print(path)
    if not decls:
        failed = True
        print('  ERROR: empty declaration scope')
    maxspan = 0
    for k, (i, name) in enumerate(decls):
        end = decls[k + 1][0] if k + 1 < len(decls) else len(lines)
        span = end - i
        maxspan = max(maxspan, span)
        print(f"  {name}: lines {i + 1}-{end}, span {span}")
        if span > 50:
            failed = True
    print(f"  declarations: {len(decls)}; maximum span: {maxspan}")
sys.exit(1 if failed else 0)
