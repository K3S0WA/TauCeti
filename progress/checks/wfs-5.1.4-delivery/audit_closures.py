from pathlib import Path
import re, json
HERE=Path.cwd()
UP=HERE/'.scratch/upstream-latest'
ROOT=(HERE/'../../..').resolve()
base_files=[
'TauCeti/CategoryTheory/MorphismProperty/Factorization.lean',
'TauCeti/CategoryTheory/MorphismProperty/Algebraic.lean',
'TauCeti/CategoryTheory/Endofunctor/Pointed.lean',
'TauCeti/CategoryTheory/MorphismProperty/Realization.lean',
'TauCeti/CategoryTheory/MorphismProperty/AlgebraicUnderlying.lean']
base={f[:-5].replace('/','.'):ROOT/f for f in base_files}
def imports(p):
 return re.findall(r'^(?:public\s+)?import\s+([A-Za-z0-9_.]+)',p.read_text(),re.M)
def audit(name, entries, include_base):
 modules={m.replace('/','.'):Path(p) for m,p in entries}
 if include_base: modules={**base,**modules}
 missing=[];new=[];upstream=[];plain=set()
 for m,p in modules.items():
  assert p.exists(),(name,m,p)
  rel=Path(m.replace('.','/')+'.lean')
  n=len(p.read_text().splitlines())
  up=UP/rel
  if m.startswith('TauCeti.') and up.exists():
   assert up.read_bytes()==p.read_bytes(),(name,m,'base differs')
   upstream.append((m,n,str(p)))
  else:new.append((m,n,str(p)))
  for i in imports(p):
   if not (i.startswith('TauCeti.') or i.startswith('Mathlib.') or
       i in {'Init','Std','Lean','all'}):
    plain.add(i)
   if i in modules:continue
   if i.startswith('TauCeti.'):
    target=UP/(i.replace('.','/')+'.lean')
    if not target.exists():missing.append((m,i))
   elif i.startswith('Mathlib.') or i in {'Init','Std','Lean'}:pass
   elif i=='all':pass
   elif i not in modules:missing.append((m,i))
 out={'name':name,'source_count':len(modules),'source_lines':sum(n for _,n,_ in new+upstream),
 'new_or_changed_count':len(new),'new_or_changed_lines':sum(n for _,n,_ in new),
 'fresh_upstream_rebuilt_count':len(upstream),'fresh_upstream_rebuilt_lines':sum(n for _,n,_ in upstream),
 'missing_external_tau_imports':missing,'plain_root_imports':sorted(plain),
 'new_or_changed':new,'upstream_rebuilt':upstream}
 assert not missing,(name,missing)
 (HERE/'evidence'/f'{name}-audit.json').write_text(json.dumps(out,indent=2))
 print(name, {k:v for k,v in out.items() if k.endswith('count') or k.endswith('lines')})
 print('plain-root:',sorted(plain))
coal=[]
for l in (HERE/'evidence/coalgebra-final-sources.tsv').read_text().splitlines():
 m,p=l.split('\t');coal.append((m,p))
audit('coalgebra-final',coal,False)
p=ROOT/'.scratch/coordinator-review-smxuuzpfi/m1'
alg=[]
for l in (p/'final-manifest.txt').read_text().splitlines():
 s,m,o=l.split('|');f=Path(s) if Path(s).is_absolute() else p/s
 alg.append((m,str(f)))
audit('algebra-final-with-cached-prerequisites',alg,True)
