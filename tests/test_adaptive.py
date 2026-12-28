import sys
import unittest
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.adaptive import grid_report, required_bits, safe_hit, update_error, lazy_sample

class AdaptiveTests(unittest.TestCase):
    def test_grid_tiny(self):
        tiny = F(1, 2**40)
        r = grid_report([F(1,2), tiny, F(1,2)-tiny], 24)
        self.assertEqual(r["counts"][1], 1)
        self.assertEqual(r["relative"][1], 65535)
        self.assertEqual(grid_report([F(1,2), tiny, F(1,2)-tiny],40)["relative"][1],0)

    def test_bit_budget(self):
        for gap, expected in [(0,47),(1,49)]:
            b=required_bits(F(1,2**40), F(1,100),gap)
            self.assertEqual(b,expected)
            self.assertLessEqual(F(2*gap+1,2**b)/F(1,2**40),F(1,100))
            self.assertGreater(F(2*gap+1,2**(b-1))/F(1,2**40),F(1,100))

    def test_boundaries(self):
        self.assertTrue(safe_hit(0,0,1))
        self.assertFalse(safe_hit(0,0,1,True))
        self.assertFalse(safe_hit(1,0,1))
        self.assertTrue(safe_hit(1,0,1,True))

    def test_missed_restart(self):
        self.assertTrue(safe_hit(F(1,2**28), F(1,2**34), F(1,2**27)))
        self.assertFalse(safe_hit(F(1,2**28), F(1,2**27), F(1,2**27)))
        self.assertEqual(update_error(F(1,8),F(1,16),F(1,32)),F(7,32))

    def test_lazy_tiny(self):
        bits=iter([1]+[0]*39)
        self.assertEqual(lazy_sample([F(1,2),F(1,2**40),F(1,2)-F(1,2**40)],lambda:next(bits)),(1,40))

    def test_lazy_exhaustive(self):
        weights=[F(1,8),F(3,8),F(1,2),0]
        counts=[0]*4
        for k in range(8):
            stream=iter([(k>>j)&1 for j in (2,1,0)])
            i,_=lazy_sample(weights,lambda:next(stream),3)
            counts[i]+=1
        self.assertEqual(counts,[1,3,4,0])

    def test_limit_does_not_guess(self):
        stream=iter([1])
        with self.assertRaises(RuntimeError):
            lazy_sample([F(1,2),F(1,2**40),F(1,2)-F(1,2**40)],lambda:next(stream),1)

    def test_adaptive_fallback(self):
        from tools.adaptive import adaptive_draw
        weights=[F(1,8)+F(1,2**27),F(1,16),F(1,16)-F(1,2**28),
                 F(1,2**27),F(3,4)-3*F(1,2**28)]
        self.assertEqual(sum(weights),1)
        approx=list(weights)
        approx[0]=F(1,8)
        radii=[F(1,2**27),0,0,0,0]
        self.assertEqual(adaptive_draw(weights,F(1,4),approx,radii),(2,True))
        self.assertEqual(adaptive_draw([1,1],F(1,8),[1,1],[0,0]),(0,False))
        with self.assertRaises(ValueError):
            adaptive_draw(weights,F(1,4),approx,[0]*5)
