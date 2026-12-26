import Separation.Fourth16Arithmetic

/-!
# Linear certificates over the tilted square coordinate field

A row list with positive weights and zero column sums is a stress.
The second kind of certificate combines rows known to vanish to isolate a
specified coordinate of an arbitrary real velocity.
-/

namespace Separation.Fourth
open scoped RealInnerProductSpace
open Finset

variable {n : ℕ}
abbrev Data (n : ℕ) := Fin n → Point
abbrev Velocity (n : ℕ) := Fin n → Plane

inductive Test (n : ℕ) where
  | edge (i j : Fin n)
  | side (i : Fin n) (f : Face)
  deriving DecidableEq

abbrev Cert (n : ℕ) := List (Q × Test n)

def raw (P : Data n) (L : Q) : Test n → Bool
  | .edge i j => decide (i ≠ j) && (gap (P i) (P j) == (0,0))
  | .side i f => wallGap L (P i) f == (0,0)

def unchanged (M : Fin n → Bool) : Test n → Bool
  | .edge i j => M i && M j
  | .side i _ => M i

def basis (a : Fin 2) (s : Q) : Point := if a = 0 then (s,(0,0)) else ((0,0),s)

def put (i : Fin n) (p : Point) (k : Fin n) : Point :=
  if k = i then p else ((0,0),(0,0))

def coeff (P : Data n) (e : Test n) (k : Fin n) : Point :=
  match e with
  | .edge i j =>
    let d := diff (P i) (P j)
    diff (put i d k) (put j d k)
  | .side i f => put i (basis f.1 (if f.2 then (-1,0) else (1,0))) k

def accum (P : Data n) (k : Fin n) : Cert n → Point
  | [] => ((0,0),(0,0))
  | (a,e) :: t =>
    let c := coeff P e k
    let z := accum P k t
    (plus (times a c.1) z.1,plus (times a c.2) z.2)

def cols (P : Data n) (l : Cert n) (d : Fin n → Point) : Bool :=
  (List.finRange n).all fun k => accum P k l == d k

def zeroCol : Fin n → Point := fun _ => ((0,0),(0,0))

def isStress (P : Data n) (l : Cert n) : Bool :=
  cols P l zeroCol && l.all (fun q => pos q.1)

def pick (i : Fin n) (a : Fin 2) (d : ℤ) : Fin n → Point :=
  put i (basis a (d,0))

def certifies (P : Data n) (support : Cert n) (i : Fin n) (a : Fin 2)
    (d : ℤ) (l : Cert n) : Bool :=
  decide (d ≠ 0) && (l.all fun q => support.any fun t => decide (t.2 = q.2)) &&
    cols P l (pick i a d)

noncomputable section

def test (P : Data n) (v : Velocity n) : Test n → ℝ
  | .edge i j => form (diff (P i) (P j)) (v i) - form (diff (P i) (P j)) (v j)
  | .side i f => ⟪inward f, v i⟫

def weigh (P : Data n) (v : Velocity n) : Cert n → ℝ
  | [] => 0
  | (a,e) :: l => val a * test P v e + weigh P v l

lemma form_basis (a : Fin 2) (s : Q) (v : Plane) :
    form (basis a s) v = val s * v a := by
  fin_cases a <;> simp [basis,form]

lemma form_diff (x y : Point) (v : Plane) :
    form (diff x y) v = form x v - form y v := by
  simp only [form,diff,val_minus]; ring

lemma sum_put (v : Velocity n) (i : Fin n) (p : Point) :
    ∑ k, form (put i p k) (v k) = form p (v i) := by
  have hh (k : Fin n) :
      form (put i p k) (v k) = if k = i then form p (v k) else 0 := by
    by_cases h : k = i <;> simp [put,h,form]
  simp_rw [hh]
  simp

lemma test_eq (P : Data n) (v : Velocity n) (e : Test n) :
    test P v e = ∑ k, form (coeff P e k) (v k) := by
  cases e with
  | edge i j => simp only [test,coeff,form_diff,sum_sub_distrib,sum_put]
  | side i f =>
    simp only [test,coeff,sum_put,form_basis,inner_inward]
    split <;> simp [val]

lemma weigh_eq (P : Data n) (v : Velocity n) (l : Cert n) :
    weigh P v l = ∑ k, form (accum P k l) (v k) := by
  induction l with
  | nil => simp [weigh,accum,form]
  | cons q l ih =>
    obtain ⟨a,e⟩ := q
    rw [weigh,ih,test_eq,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [form,accum,val_plus,val_times]
    ring

lemma col_eq {P : Data n} {l : Cert n} {d : Fin n → Point}
    (h : cols P l d) (v : Velocity n) : weigh P v l = ∑ k, form (d k) (v k) := by
  rw [weigh_eq]
  apply Finset.sum_congr rfl
  intro k _
  have he : accum P k l = d k :=
    eq_of_beq (List.all_eq_true.mp h k (List.mem_finRange k))
  rw [he]

def Supported (P : Data n) (v : Velocity n) (l : Cert n) : Prop :=
  ∀ q ∈ l, 0 ≤ test P v q.2
def Vanish (P : Data n) (v : Velocity n) (l : Cert n) : Prop :=
  ∀ q ∈ l, test P v q.2 = 0

lemma weigh_nonneg {P : Data n} {v : Velocity n} {l : Cert n}
    (h : ∀ q ∈ l, 0 < val q.1) (hv : Supported P v l) : 0 ≤ weigh P v l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    obtain ⟨r,e⟩ := a
    rw [weigh]
    exact add_nonneg (mul_nonneg (h _ List.mem_cons_self).le (hv _ List.mem_cons_self))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
          (fun q hq => hv q (List.mem_cons_of_mem _ hq)))

lemma vanish_of_zero {P : Data n} {v : Velocity n} {l : Cert n}
    (h : ∀ q ∈ l, 0 < val q.1) (hv : Supported P v l)
    (hz : weigh P v l = 0) : Vanish P v l := by
  induction l with
  | nil => simp [Vanish]
  | cons a l ih =>
    obtain ⟨r,e⟩ := a
    rw [weigh] at hz
    have hr : 0 < val r := h _ List.mem_cons_self
    have he : 0 ≤ test P v e := hv _ List.mem_cons_self
    have ht : ∀ q ∈ l, 0 < val q.1 := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hs : Supported P v l := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    have hnp := weigh_nonneg ht hs
    have hp := mul_nonneg hr.le he
    have ht' : weigh P v l = 0 := by linarith
    intro q hq
    rcases List.mem_cons.mp hq with rfl|h'
    · exact (mul_eq_zero.mp (show val r * test P v e = 0 by linarith)).resolve_left hr.ne'
    exact ih ht hs ht' _ h'

lemma stress_sound {P : Data n} {v : Velocity n} {l : Cert n}
    (h : isStress P l) (hv : Supported P v l) : Vanish P v l := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  apply vanish_of_zero (fun q hq => pos_sound (List.all_eq_true.mp h2 q hq)) hv
  rw [col_eq h1]
  simp [form,zeroCol]

lemma weigh_zero {P : Data n} {v : Velocity n} {l : Cert n} (h : Vanish P v l) :
    weigh P v l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨r,e⟩ := a
    have he : test P v e = 0 := h _ List.mem_cons_self
    rw [weigh,he,ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),mul_zero,zero_add]

lemma certifies_sound {P : Data n} {v : Velocity n} {support : Cert n}
    {i : Fin n} {a : Fin 2} {d : ℤ} {l : Cert n}
    (h : certifies P support i a d l) (hv : Vanish P v support) : v i a = 0 := by
  simp only [certifies,Bool.and_eq_true,decide_eq_true_eq] at h
  have hzero : Vanish P v l := by
    intro q hq
    obtain ⟨t,ht,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1.2 q hq)
    rw [← of_decide_eq_true he]
    exact hv t ht
  have eq := (col_eq h.2 v).symm.trans (weigh_zero hzero)
  rw [pick,sum_put,form_basis] at eq
  have hd : val (d,0) ≠ 0 := by simpa [val] using h.1.1
  exact (mul_eq_zero.mp eq).resolve_left hd
end
end Separation.Fourth
