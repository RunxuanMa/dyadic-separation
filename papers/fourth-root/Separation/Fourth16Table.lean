import Separation.Fourth16Rows

/-! # Data and one-sided checks for a two-step deletion certificate -/
namespace Separation.Fourth

variable {n : ℕ}

structure Table (n : ℕ) where
  P : Data n
  L : Q
  fixed : Fin n → Bool
  u : Data n
  v : Data n
  first : Cert n
  second : Cert n
  leave : Fin n × Fin n
  stay : Fin n × Fin n

def sideCheck (D : Table n) (i : Fin n) (f : Face) : Bool :=
  let g := wallGap D.L (D.P i) f
  let a := wallDir (D.u i) f
  let b := wallDir (D.v i) f
  nn g && (pos g || (nn a && (pos a || nn b)))

def contactCheck (D : Table n) (i j : Fin n) : Bool :=
  let g := gap (D.P i) (D.P j)
  let d := diff (D.P i) (D.P j)
  let a := dp d (diff (D.u i) (D.u j))
  let b := dp d (diff (D.v i) (D.v j))
  decide (i = j) || (nn g && (pos g || (nn a &&
    (pairApart (D.u i) (D.u j) ||
      (nn b && pairApart (D.v i) (D.v j))))))

def pairCheck (D : Table n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => contactCheck D i j

def wallCheck (D : Table n) : Bool :=
  (List.finRange n).all fun i => (List.finRange 2).all fun j =>
    sideCheck D i (j,false) && sideCheck D i (j,true)

def sourceCheck (D : Table n) : Bool :=
  pos D.L && (D.first.all fun t => raw D.P D.L t.2) &&
    (D.second.all fun t => raw D.P D.L t.2 && unchanged D.fixed t.2) &&
    raw D.P D.L (.edge D.leave.1 D.leave.2) &&
    pairApart (D.u D.leave.1) (D.u D.leave.2) &&
    (D.second.any fun t => decide (t.2 = .edge D.stay.1 D.stay.2))

structure Checked (D : Table n) : Prop where
  contact : pairCheck D
  wall : wallCheck D
  support : sourceCheck D
  stress0 : isStress D.P D.first
  stress1 : isStress D.P D.second
  fixed : ∀ v, Vanish D.P v D.first → ∀ i, D.fixed i → v i = 0

lemma sides {D : Table n} (h : wallCheck D) (i : Fin n) (f : Face) :
    sideCheck D i f := by
  obtain ⟨j,s⟩ := f
  have hv := List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j)
  cases s
  · exact (Bool.and_eq_true_iff.mp hv).1
  exact (Bool.and_eq_true_iff.mp hv).2

lemma contacts {D : Table n} (h : pairCheck D) (i j : Fin n) :
    contactCheck D i j :=
  List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j
    (List.mem_finRange j)

lemma plane_zero {p : Plane} (x : p 0 = 0) (y : p 1 = 0) : p = 0 := by
  ext j
  fin_cases j
  · exact x
  exact y

end Separation.Fourth
