"""Verify finite exported rational identities only, not the EH theorem."""
from pathlib import Path
from fractions import Fraction as F
import hashlib, json
p=Path(__file__).resolve().parent
raw=(p/'G095_ledger.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='e914c914946686e354644291e520b4e4d90e04d11c4b4d1e568442345527679d'
a=json.loads(raw)
assert a['K']==16
assert len(a['guards'])==51 and all(v is True for v in a['guards'].values())
assert len(a['files'])==4
for n,h in a['files'].items():
    assert Path(n).name==n
    assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h,n
f=lambda k:F(a[k])
assert f('f')>F(1,2**16) and f('b')==f('f')/6 and 2*f('d')==38*f('f')
assert 0<f('tot')<1 and f('tot')+f('margin')==1
assert f('req')<f('B') and f('odd')<F(1,256)
l={k:F(v) for k,v in a['local'].items()}
assert 0<l['local_fee']<l['left'] and l['left']-l['local_fee']==l['local_margin']>0
print('K16 finite exported ledger/evidence integrity PASS (not an EH or Lean proof)')
print('outer ratio',float(f('tot')),'margin',float(f('margin')))
print('local ratio',float(l['local_fee']/l['left']),'odd',float(f('odd')))
