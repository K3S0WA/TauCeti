from pathlib import Path
import subprocess as sp,re,csv,os
WT=Path(os.environ['WT']); S=Path(os.environ['S']); ref=os.environ.get('REF','HEAD'); base=os.environ['BASE']
def g(*a): return sp.run(['git','-C',str(WT),*a],capture_output=True,text=True,check=True).stdout
KIND=r'theorem|lemma|def|abbrev|structure|class|instance|inductive'
DECL=re.compile(r'^(?:@\[[^\]]*\]\s*)?((?:(?:public|private|protected|noncomputable|scoped|local)\s+)*)('+KIND+r')\b\s*([^\s:({\[]*)')
files=[l.split('\t') for l in g('diff','--name-status','--no-renames',base,ref).splitlines()]
files=[(s,p) for s,p in files if s!='D' and p.endswith('.lean')]
def added(p):
    out=set(); n=0
    for l in g('diff','-U0',base,ref,'--',p).splitlines():
        m=re.match(r'@@ -\S+ \+(\d+)',l)
        if m: n=int(m[1]); continue
        if l.startswith('+') and not l.startswith('+++'): out.add(n); n+=1
    return out
rows=[]
for _,p in files:
    L=g('show',f'{ref}:{p}').split('\n'); new=added(p); ns=[]; decls=[]
    for i,l in enumerate(L,1):
        mn=re.match(r'namespace\s+([^\s]+)',l)
        if mn: ns.append(mn.group(1))
        me=re.match(r'end\s+([^\s]+)',l)
        if me and ns and ns[-1]==me.group(1): ns.pop()
        m=DECL.match(l)
        if m:
            mods,kind,name=m.groups()
            if name:
                full=name.removeprefix('_root_.') if name.startswith('_root_.') else '.'.join(ns+[name])
                decls.append((i,mods,kind,name,full))
    for i,mods,kind,name,full in decls:
        end=i
        for j in range(i,len(L)):
            if j+1>i and L[j] and not L[j].startswith((' ','\t')) and j+1!=i: break
            end=j+1
        while end>i and not L[end-1].strip(): end-=1
        if new & set(range(i,end+1)):
            rows.append(dict(path=p,start=i,end=end,span=end-i+1,mods=mods,kind=kind,name=name,full=full))
with (S/'declarations.tsv').open('w') as f:
    f.write('visibility\tkind\tname\tfile\tstart\tend\tspan\n')
    for d in rows:
        vis='private' if 'private' in d['mods'] else 'public'
        f.write(f"{vis}\t{d['kind']}\t{d['full']}\t{d['path']}\t{d['start']}\t{d['end']}\t{d['span']}\n")
with (S/'LocalAxioms.lean').open('w') as f:
    for m in (S/'changed-modules.txt').read_text().splitlines(): f.write(f'import {m}\n')
    f.write('\n')
    for d in rows:
        if 'private' not in d['mods']: f.write(f"#print axioms {d['full']}\n")
with (S/'Signatures.lean').open('w') as f:
    for m in (S/'changed-modules.txt').read_text().splitlines(): f.write(f'import {m}\n')
    f.write('\n')
    for d in rows:
        if 'private' not in d['mods']: f.write(f"#check @{d['full']}\n")
print('ref:',g('rev-parse',ref).strip())
print('Changed declarations including proof-only changes:',len(rows))
print('Public:',sum('private' not in d['mods'] for d in rows),'Private:',sum('private' in d['mods'] for d in rows))
print('Maximum declaration span:',max(d['span'] for d in rows))
print('Spans over 50:',[(d['full'],d['span']) for d in rows if d['span']>50])
