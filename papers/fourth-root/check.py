"""Recompile every project module, then audit and replay in a fresh Lean environment."""
import os, re, sys, subprocess
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
out=Path('.lake/build/lib/lean')
(out/'Separation').mkdir(exist_ok=True, parents=True)
os.environ['LEAN_PATH']=str(out.resolve())+os.pathsep+os.getenv('LEAN_PATH','')
os.environ.setdefault('LEAN_NUM_THREADS','2')
def run(*args):
    print('+',' '.join(str(a) for a in args),flush=True)
    subprocess.run(args,check=True)
done=set()
def build(mod):
    if mod in done:
        return
    src=Path(mod.replace('.','/')+'.lean')
    for d in re.findall(r'^import (Separation\.\w+)',src.read_text(encoding='utf-8'),re.M):
        build(d)
    run('lean','-DwarningAsError=true','-o',out/src.with_suffix('.olean'),src)
    done.add(mod)
run('lean','--version')
build('Separation')
if {p.stem for p in Path('Separation').glob('*.lean')}!={m.split('.')[-1] for m in done if m!='Separation'}:
    sys.exit('Source closure mismatch')
run('lean','-DwarningAsError=true','AuditFourth.lean')
run('lean','--run','scripts/FourthReplay.lean')
