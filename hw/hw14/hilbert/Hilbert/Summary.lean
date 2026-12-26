import Hilbert.Model

/-!
# 公理依賴檢查

`#print axioms` 只應出現 Lean 內建的 `propext`、`Classical.choice`、`Quot.sound`。
幾何公理是 `class` 的假設，不是 Lean 的 `axiom`，所以不會混進任何隱藏假設。
-/

open Hilbert

#print axioms btw_total
#print axioms parity
#print axioms crossbar
#print axioms sas
#print axioms sss
#print axioms ACong.trans
#print axioms right_congr
#print axioms midpoint
#print axioms exterior_angle
#print axioms angle_sum
#print axioms thales_semicircle
#print axioms Hilbert.Model.ordered
#print axioms Hilbert.Model.euclidean

-- 每個定理用到哪一組公理，看它的 class 假設即可
#check @crossbar           -- OrderedPlane：只用 I、II
#check @exterior_angle     -- HilbertPlane：用 I–III，不用平行公理
#check @angle_sum          -- EuclideanPlane：用 I–IV
