import Jammed.Equilibrium

/-! # The two balanced cells

Triples (i,j,w) specify the two labels and six times the stress
coefficient. No inequality for an edge absent from the cell is assumed.
-/

namespace Jammed.Plane

def bare : List Edge :=
  [(0,1,(6,4)), (0,19,(3,1)), (1,2,(12,6)), (1,19,(6,4)),
   (2,3,(6,4)), (2,4,(6,4)), (3,4,(3,1)), (4,5,(3,1)),
   (4,6,(6,4)), (5,6,(6,4)), (6,7,(12,6)), (7,8,(6,4)),
   (7,9,(6,4)), (8,9,(3,1)), (9,10,(3,1)), (9,11,(6,4)),
   (10,11,(6,4)), (11,12,(12,6)), (12,13,(6,4)), (12,14,(6,4)),
   (13,14,(3,1)), (14,15,(3,1)), (14,16,(6,4)), (15,16,(6,4)),
   (16,17,(12,6)), (17,18,(6,4)), (17,19,(6,4)), (18,19,(3,1))]

theorem bare_good : bare.all (isGood 20) = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem bare_balanced : (List.range 27).all (fun k => resultant bare k == sides k)
    = true := by decide +kernel

theorem bare_equilibrium {v : Field} (h : Strut 20 v) :
    0 ≤ flux v ∧ (flux v = 0 → Bar bare v) :=
  equilibrium (by decide : 20 ≤ 27) bare_good bare_balanced h

def full : List Edge :=
  [(0,1,(6,4)), (0,19,(3,1)), (1,2,(6,4)), (1,19,(3,1)),
   (1,25,(3,1)), (2,3,(6,4)), (2,4,(3,1)), (2,25,(3,1)),
   (3,4,(3,1)), (4,5,(3,1)), (4,6,(0,2)), (4,24,(3,1)),
   (5,6,(6,4)), (6,7,(9,3)), (6,24,(3,1)), (7,8,(6,4)),
   (7,9,(0,2)), (7,23,(3,1)), (8,9,(3,1)), (9,10,(3,1)),
   (9,11,(3,1)), (9,23,(3,1)), (10,11,(6,4)), (11,12,(6,4)),
   (11,22,(3,1)), (12,13,(6,4)), (12,14,(3,1)), (12,22,(3,1)),
   (13,14,(3,1)), (14,15,(3,1)), (14,16,(0,2)), (14,21,(3,1)),
   (15,16,(6,4)), (16,17,(9,3)), (16,21,(3,1)), (17,18,(6,4)),
   (17,19,(0,2)), (17,20,(3,1)), (18,19,(3,1)), (19,20,(3,1)),
   (20,21,(3,1)), (20,25,(3,1)), (20,26,(0,2)), (21,22,(3,1)),
   (21,26,(0,2)), (22,23,(3,1)), (22,26,(0,2)), (23,24,(3,1)),
   (23,26,(0,2)), (24,25,(3,1)), (24,26,(0,2)), (25,26,(0,2))]

theorem full_good : full.all (isGood 27) = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem full_balanced : (List.range 27).all (fun k => resultant full k == sides k)
    = true := by decide +kernel

theorem full_equilibrium {v : Field} (h : Strut 27 v) :
    0 ≤ flux v ∧ (flux v = 0 → Bar full v) :=
  equilibrium (by decide : 27 ≤ 27) full_good full_balanced h


theorem full_shape : full.all (fun e =>
    prod (ends e) (sub (mode e.1) (mode e.2.1)) == ((0,0) : Z)) = true := by
  decide +kernel

theorem F_bar : Bar full F := by
  intro e he
  have h := congrArg ev (eq_of_beq (List.all_eq_true.mp full_shape e he))
  simp only [ends, ev_prod, point_sub, ev_zero] at h
  exact h

end Jammed.Plane
