from pathlib import Path
import re
import sys

start = re.compile(
    r"^(?:(?:@\[[^]]*\]|public|private|protected|noncomputable|nonrec|partial|local|scoped)"
    r"\s+)*(?:def|abbrev|theorem|lemma|instance|structure|class)\b(?:\s+([^\s:(]+))?"
)
failed = False
for arg in sys.argv[1:]:
    path = Path(arg)
    lines = path.read_text().splitlines()
    code_lines = []
    depth = 0
    for line in lines:
        code = []
        i = 0
        while i < len(line):
            if depth == 0 and line.startswith("--", i):
                break
            if line.startswith("/-", i):
                depth += 1
                i += 2
            elif depth and line.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if depth == 0:
                    code.append(line[i])
                i += 1
        code_lines.append("".join(code))
    decls = []
    for i, line in enumerate(code_lines):
        match = start.match(line)
        if match:
            decls.append((i, match.group(1) or "<anonymous>"))
    print(path)
    if not decls:
        failed = True
        print("  ERROR: empty declaration scope")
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
