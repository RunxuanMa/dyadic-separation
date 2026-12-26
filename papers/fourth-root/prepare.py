"""Materialize the fixed Paper II imports. Run in an isolated directory."""
import argparse, hashlib, tempfile, tarfile, json, shutil, urllib.request
from pathlib import Path
commit='a214cf7b9140e34944e96c37f2e63acd97121a20'
here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--base',type=Path,help='read a local dyadic-separation checkout instead of downloading')
args=parser.parse_args()
lock=json.loads((here/'base.json').read_text())
def put(name,raw):
    if hashlib.sha256(raw).hexdigest()!=lock[name]:
        raise RuntimeError('Incorrect base file '+name)
    target=here/name
    if target.exists() and target.read_bytes()!=raw:
        raise RuntimeError('Existing local file differs: '+str(target))
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(raw)
if args.base:
    for fn in lock: put(fn,(args.base/fn).read_bytes())
else:
    with tempfile.TemporaryDirectory() as ext:
        filename=Path(ext)/'base.tar.gz'
        urllib.request.urlretrieve('https://codeload.github.com/RunxuanMa/dyadic-separation/tar.gz/'+commit,filename)
        with tarfile.open(filename,'r:gz') as tf:
            for fn in lock:
                put(fn,tf.extractfile('dyadic-separation-'+commit+'/'+fn).read())
print('Verified',len(lock),'files at',commit)
