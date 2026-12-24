import Separation.Interior
import Separation.Path

/-! # The cube bound by growing a coordinate box -/
noncomputable section
namespace Separation.Cube
open Geometry Deletion Finset
open scoped RealInnerProductSpace Classical

abbrev Space (D : Type*) := EuclideanSpace ℝ D
variable {V D : Type*} [Fintype D] {I : Finset V} {x : V → Space D} {s δ : ℝ}

def edge (x : V → Space D) (s : ℝ) (i j : V) := i ≠ j ∧ ‖x i-x j‖^2 = s

lemma edge.symm {i j} (h : edge x s i j) : edge x s j i :=
  ⟨h.1.symm,by rw [norm_sub_rev,h.2]⟩

def Blocked (x : V → Space D) (s : ℝ) (I : Finset V) :=
  ∀ v : V → Space D,
    (∀ i ∈ I, ∀ j ∈ I, edge x s i j → 0 ≤ ⟪x i-x j,v i-v j⟫) →
    (∀ i ∈ I, ∀ a, (x i a = 0 → 0 ≤ v i a) ∧ (x i a = 1 → v i a ≤ 0)) →
    ∀ i ∈ I, v i = 0

def Box (x : V → Space D) (J : Finset V) (l u : D → ℝ) :=
  ∀ i ∈ J, ∀ a, l a ≤ x i a ∧ x i a ≤ u a

def width (l u : D → ℝ) := ∑ a, (u a - l a)
def spanCost (v : Space D) := ∑ a, |v a|
abbrev dim (D : Type*) [Fintype D] : ℝ := Fintype.card D

lemma translation (h : Blocked x s I) {J : Finset V} (hj : J ⊆ I) (hn : J.Nonempty)
    {l u : D → ℝ} (hb : Box x J l u) (hw : width l u < dim D) :
    ∃ i ∈ J, ∃ j ∈ I, j ∉ J ∧ edge x s i j := by
  by_contra he
  have hc (i) (hi : i ∈ J) (j) (hj : j ∈ I) (hij : edge x s i j) : j ∈ J :=
    by_contra fun h => he ⟨i,hi,j,hj,h,hij⟩
  have ha : ∃ a, u a-l a < 1 := by
    by_contra! hp
    exact hw.not_ge (by simpa [dim,width] using (sum_le_sum (s := univ) (fun i _ => hp i)))
  obtain ⟨a,ha⟩ := ha
  let f : Space D := EuclideanSpace.single a 1
  have hf (b) : f b = if b = a then 1 else 0 := by
    simp [f,EuclideanSpace.single_apply,eq_comm]
  have hf' : f ≠ 0 := fun e => by
    have ht : f a = 1 := by simp [hf]
    rw [e] at ht
    exact zero_ne_one ht
  have kill (w : Space D) (hnw : w ≠ 0)
      (hp : ∀ i ∈ J, ∀ b, (x i b = 0 → 0 ≤ w b) ∧ (x i b = 1 → w b ≤ 0)) : False := by
    let v (i) : Space D := if i ∈ J then w else 0
    obtain ⟨i,hi⟩ := hn
    apply hnw
    rw [← show v i = w from if_pos hi]
    apply h v _ _ i (hj hi)
    · intro i hi j hj hij
      have hiff : i ∈ J ↔ j ∈ J :=
        ⟨fun hh => hc i hh j hj hij,fun hh => hc j hh i hi hij.symm⟩
      simp [v,hiff]
    intro i _ b
    by_cases hi : i ∈ J
    · rw [show v i = w from if_pos hi]
      exact hp i hi b
    simp [v,hi]
  rcases lt_or_ge (u a) 1 with hu|hu
  · apply kill f hf'
    intro i hi b
    by_cases h' : b = a
    · subst b
      exact ⟨fun _ => by simp [hf],fun h => False.elim (by linarith [(hb i hi a).2])⟩
    simp [hf,h']
  apply kill (-f) (neg_ne_zero.mpr hf')
  intro i hi b
  by_cases h' : b = a
  · subst b
    exact ⟨fun h => False.elim (by linarith [(hb i hi a).1]),fun _ => by simp [hf]⟩
  simp [hf,h']

lemma cost_bound {v : Space D} (hp : 0 < δ) (hv : ‖v‖^2 ≤ dim D * δ^2) :
    spanCost v ≤ dim D * δ ∧ (dim D * δ ≤ spanCost v →
      ‖v‖^2 = dim D * δ^2 ∧ ∀ a, |v a| = δ) := by
  have he : ∑ a, (|v a|-δ)^2 = ‖v‖^2 - 2*δ*spanCost v + dim D * δ^2 := by
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,spanCost,sub_sq,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,dim,Finset.mul_sum]
    congr 2
    apply sum_congr rfl
    intro a _
    ring
  have h0 := sum_nonneg (s := univ) (fun a => fun _ => sq_nonneg (|v a|-δ))
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith
  intro hh
  have ht := mul_le_mul_of_nonneg_left hh hp.le
  have hz : ∑ a, (|v a|-δ)^2 = 0 := by nlinarith
  refine ⟨by nlinarith,fun a => sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz a (mem_univ _)

def extendL (l : D → ℝ) (p : Space D) (a : D) := min (l a) (p a)
def extendU (u : D → ℝ) (p : Space D) (a : D) := max (u a) (p a)
omit [Fintype D] in
lemma extend_box {J : Finset V} {l u : D → ℝ} (hb : Box x J l u) (j : V) :
    Box x (insert j J) (extendL l (x j)) (extendU u (x j)) := by
  intro i hi a
  rcases mem_insert.mp hi with rfl|hi
  · exact ⟨min_le_right _ _,le_max_right _ _⟩
  exact ⟨(min_le_left _ _).trans (hb i hi a).1,(hb i hi a).2.trans (le_max_left _ _)⟩

lemma extend_width {J : Finset V} {l u : D → ℝ} (hb : Box x J l u) {i} (hi : i ∈ J) (j : V) :
    width (extendL l (x j)) (extendU u (x j)) ≤ width l u + spanCost (x j - x i) := by
  unfold width spanCost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  obtain ⟨hl,hu⟩ := hb i hi a
  simp only [extendL,extendU,PiLp.sub_apply]
  rw [max_def,min_def]
  split_ifs <;> linarith [le_abs_self (x j a-x i a),neg_le_abs (x j a-x i a)]


/-- At most one unit of edge cost is spent each time a label joins the box. -/
lemma width_budget (h : Blocked x s I) {C : ℝ} (hp : 0 ≤ C)
    (hc : ∀ i j, edge x s i j → spanCost (x j - x i) ≤ C)
    {J : Finset V} (hj : J ⊆ I) (hn : J.Nonempty)
    {l u : D → ℝ} (hb : Box x J l u) :
    dim D ≤ width l u + (I.card - (J.card : ℝ))*C := by
  have aux (m : ℕ) : ∀ {J : Finset V} {l u : D → ℝ}, J ⊆ I → J.Nonempty → Box x J l u →
      I.card - J.card = m → dim D ≤ width l u + (I.card - (J.card : ℝ))*C := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro J l u hj hn hb he
      by_cases hw : width l u < dim D
      · obtain ⟨i,hi,j,hj',hjn,he'⟩ := translation h hj hn hb hw
        have hsub := insert_subset hj' hj
        have hcar := card_le_card hsub
        rw [card_insert_of_notMem hjn] at hcar
        have hnext := ih (I.card - (insert j J).card)
          (by rw [card_insert_of_notMem hjn];omega)
          hsub (insert_nonempty _ _) (extend_box hb j) rfl
        rw [card_insert_of_notMem hjn,Nat.cast_add,Nat.cast_one] at hnext
        linarith [extend_width hb hi j,hc _ _ he']
      exact le_add_of_le_of_nonneg (le_of_not_gt hw)
        (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast card_le_card hj)) hp)
  exact aux _ hj hn hb rfl

omit [Fintype D] in
lemma single_box (x : V → Space D) (i : V) : Box x {i} (x i) (x i) := by
  intro j hj a
  rw [mem_singleton.mp hj]
  exact ⟨le_rfl,le_rfl⟩

lemma basic_width (h : Blocked x s I) (hn : I.Nonempty)
    (hp : 0 < δ) (hs : s ≤ dim D * δ^2) :
    dim D ≤ ((I.card:ℝ)-1)*(dim D*δ) := by
  obtain ⟨i,hi⟩ := hn
  have hd : 0 ≤ dim D := Nat.cast_nonneg _
  have H := width_budget h (mul_nonneg hd hp.le)
    (fun i j he => (cost_bound (v := x j-x i) hp (he.symm.2.trans_le hs)).1)
    (singleton_subset_iff.mpr hi) (singleton_nonempty i) (single_box x i)
  simpa [width] using H

end Separation.Cube
