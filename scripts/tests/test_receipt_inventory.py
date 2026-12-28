import sys
import tempfile
import unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from receipt_inventory import CHECKS, inventory, sha

class InventoryTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.paths = [Path(self.tmp.name)/name for name in ('source','core','elf')]
        for p in self.paths: p.write_text('fictional '+p.name)
        self.receipt = {'schema':'crust-svm/receipt/v1','program':'fictional','compiler':'test fixture',
                        'checks':dict.fromkeys(CHECKS, True),'obligations':['x.y']}
        for k,p in zip(('source','core','elf'),self.paths): self.receipt[k]={'sha256':sha(p)}
        self.receipt['elf']['bytes']=self.paths[2].stat().st_size
    def run_inventory(self): return inventory(self.receipt, *self.paths)
    def test_matched_identity_is_not_proof(self):
        r=self.run_inventory(); self.assertEqual(r['artifact_identity'],'matched'); self.assertEqual(r['proof_validity'],'not_checked'); self.assertEqual(r['runtime_replay'],'not_run')
    def test_missing_check(self):
        self.receipt['checks'].pop('elf-image'); self.assertRaises(ValueError,self.run_inventory)
    def test_reported_failed_check(self):
        self.receipt['checks']['elf-image']=False; self.assertRaises(ValueError,self.run_inventory)
    def test_wrong_digest(self):
        self.receipt['core']['sha256']='0'*64; self.assertRaises(ValueError,self.run_inventory)
    def test_wrong_size(self):
        self.receipt['elf']['bytes']+=1; self.assertRaises(ValueError,self.run_inventory)
    def test_unknown_schema(self):
        self.receipt['schema']='unknown'; self.assertRaises(ValueError,self.run_inventory)

if __name__=='__main__': unittest.main()
