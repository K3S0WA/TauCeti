from pathlib import Path
import re,json,subprocess
HERE=Path.cwd()
UP=HERE/'.scratch/upstream-latest'
out={}
for candidate in ['carrier','raw']:
 root=HERE/'.scratch'/f'candidate-{candidate}'
 files=(HERE/'evidence'/f'{candidate}-files.txt').read_text().splitlines()
 modules={f[:-5].replace('/','.') for f in files}
 missing=[];plain=[];external=[]
 for f in files:
  p=root/f
  for i in re.findall(r'^(?:public\s+)?import\s+([A-Za-z0-9_.]+)',p.read_text(),re.M):
   if i in modules:continue
   if i.startswith('TauCeti.'):
    dest=UP/(i.replace('.','/')+'.lean')
    external.append(i)
    if not dest.exists():missing.append((f,i))
   elif not i.startswith('Mathlib.'):
    plain.append((f,i))
 assert not missing,(candidate,missing)
 assert not plain,(candidate,plain)
 status=subprocess.check_output(['git','-C',str(root),'status','--porcelain'],text=True)
 changed=[l[3:] for l in status.splitlines()]
 assert set(changed)==set(files),(candidate,changed,files)
 assert all(x.startswith('TauCeti/') for x in changed)
 additions=sum(int(l.split('\t')[0]) for l in
   (HERE/'evidence'/f'{candidate}-numstat.tsv').read_text().splitlines())
 out[candidate]={'files':files,'additions':additions,'fresh_upstream_external_tau_imports':sorted(set(external)),
   'plain_root_imports':plain,'missing_imports':missing}
 print(candidate,json.dumps(out[candidate],indent=2))
(HERE/'evidence/candidate-import-audit.json').write_text(json.dumps(out,indent=2))
