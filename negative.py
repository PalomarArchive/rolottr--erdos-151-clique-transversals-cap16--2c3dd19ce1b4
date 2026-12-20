"""Run under the same Lean lock, after the project has built."""
import subprocess,sys
from pathlib import Path
import tempfile
root=Path(__file__).parent.resolve()
for module,search,replace in [
    ('Range','(hn : 85 ≤ n)','(hn : 84 ≤ n)'),
    ('Boost','(hn : 97 ≤ n)','(hn : 96 ≤ n)'),
    ('Descent','s + 2*k + P.length ≤ card U + 8','s + 2*k + P.length ≤ card U + 9'),
    ('UpstreamCheck','Erdos151.H n ≤ 15','Erdos151.H n ≤ 16')]:
    orig=(root/'Core'/(module+'.lean')).read_text()
    if orig.count(search)!=1: raise ValueError(search)
    with tempfile.TemporaryDirectory(dir=root) as d:
        path=Path(d)/'Probe.lean'
        for mutation in (False,True):
            path.write_text(orig.replace(search,replace) if mutation else orig)
            run=subprocess.run(['lake','env','lean',str(path)],cwd=root,
                text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            print(module,'change' if mutation else 'original',search,replace,run.returncode,run.stdout,flush=True)
            if mutation:
                if run.returncode!=1 or 'error:' not in run.stdout: raise ValueError('mutation did not fail as expected')
            elif run.returncode!=0: raise ValueError('original failed')
print('negative proof controls complete')
