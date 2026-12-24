import Separation.Ground

/-! # Algebraic input for the distance maximum in an orthonormal frame -/
noncomputable section
namespace Separation.Ground
open Geometry Distance
open scoped RealInnerProductSpace Classical

def OverK (f : ℝ → ℝ) :=
  ∀ {A : Type} [CommRing A] (ι : K →+* A) (s y : A),
    Test ι (fun x => f (x s) = x y)

variable {A V D W E : Type} [CommRing A] [Fintype V] [Fintype D] [Fintype W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (B : OrthonormalBasis D ℝ E) (T : Finset (V × V)) {n : W → E} {b : W → ℝ}

structure Input (B : OrthonormalBasis D ℝ E) (n : W → E) (b : W → ℝ) : Prop where
  normals : ∀ w i, IsAlgebraic ℚ ⟪B i,n w⟫
  offsets : ∀ w, IsAlgebraic ℚ (b w)

def read (z : V × D → ℝ) (i : V) : E :=
  B.repr.symm ((EuclideanSpace.equiv D ℝ).symm fun j => z (i,j))

omit [Fintype V] in
lemma read_onto : Function.Surjective (read B (V := V)) := by
  intro z
  refine ⟨fun i => B.repr (z i.1) i.2,funext fun i => ?_⟩
  apply B.repr.injective; rw [read,B.repr.apply_symm_apply];ext; rfl

omit [Fintype V] in
lemma coord_read (z : V × D → ℝ) (i : V) (j : D) :
    ⟪B j,read B z i⟫ = z (i,j) := by
  rw [← B.repr_apply_apply,read,B.repr.apply_symm_apply]
  rfl

omit [Fintype V] in
lemma dist_read (z : V × D → ℝ) (i j : V) :
    ‖read B z i - read B z j‖^2 = ∑ d, (z (i,d)-z (j,d))^2 := by
  rw [← B.repr.norm_map,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro d _
  rw [B.repr_apply_apply,inner_sub_right,coord_read,coord_read,Real.norm_eq_abs,sq_abs]

def delta (v : V × D → A) (i j : V) := ∑ d, (v (i,d)-v (j,d))^2

omit [Fintype V] in
lemma d_eval (v : V × D → A) (i j : V) (x : A →+* ℝ) :
    x (delta v i j) = ‖read B (x ∘ v) i - read B (x ∘ v) j‖^2 := by
  rw [dist_read]
  simp [delta]

lemma feasible (H : Input B n b) (ι : K →+* A) (s : A) (v : V × D → A) :
    Test ι (fun x => read B (x ∘ v) ∈ levelAt n b (x s)) := by
  let l (w : W) : K := ⟨b w,mem_algebraicClosure_iff.mpr (H.offsets w)⟩
  let a (w : W) (d : D) : K := ⟨⟪B d,n w⟫,mem_algebraicClosure_iff.mpr (H.normals w d)⟩
  change Test ι (fun x => (∀ i j, i ≠ j →
    (x s)^2 + 0 ≤ ‖read B (x ∘ v) i - read B (x ∘ v) j‖^2) ∧
    ∀ i w, b w ≤ ⟪n w,read B (x ∘ v) i⟫)
  apply Test.conj
  · apply Test.all
    intro i
    apply Test.all
    intro j
    by_cases h : i = j
    · exact ⟨∅,fun _ _ _ _ _ => by simp [h]⟩
    apply (le ι (s^2) (delta v i j)).congr
    intro x _
    simp [h,d_eval B v]
  apply Test.all
  intro i
  apply Test.all
  intro w
  apply (le ι (ι (l w)) (∑ d, ι (a w d) * v (i,d))).congr
  intro x hx
  rw [hx,map_sum,← B.sum_inner_mul_inner]
  have he (d : D) : x (ι (a w d) * v (i,d)) = ⟪n w,B d⟫ * ⟪B d,read B (x ∘ v) i⟫ := by
    rw [map_mul,hx,coord_read,real_inner_comm (B d)]
    rfl
  simp_rw [he]
  rfl

lemma score_test (ι : K →+* A) (v : V × D → A) (y : A) :
    Test ι (fun x => score T (read B (x ∘ v)) = x y) := by
  let R (x : A →+* ℝ) (l : V × V → ℝ) :=
    (∀ e, 0 ≤ l e ∧ (l e)^2 = x (delta v e.1 e.2)) ∧ ∑ e ∈ T, l e = x y
  have h : Test ι (fun x => ∃ l, R x l) := by
    apply block
    intro C _ u l
    apply Test.conj
    · apply Test.all
      intro i
      apply ((le (u.comp ι) 0 (l i)).conj (eq _ (l i ^ 2) (u (delta v i.1 i.2)))).congr
      intro x _
      simp [RingHom.comp_apply]
    apply (eq (u.comp ι) (∑ i ∈ T, l i) (u y)).congr
    intro x _
    rw [map_sum]
    rfl
  apply h.congr
  intro x _
  constructor
  · rintro ⟨l,hl,he⟩
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
    exact (sq_eq_sq₀ (norm_nonneg _) (hl i).1).mp
      ((d_eval B v i.1 i.2 x).symm.trans (hl i).2.symm)
  exact fun h => ⟨fun e => ‖read B (x ∘ v) e.1-read B (x ∘ v) e.2‖,
    fun i => ⟨norm_nonneg _,(d_eval B v i.1 i.2 x).symm⟩,h⟩

lemma attainable (H : Input B n b) (ι : K →+* A) (s y : A) :
    Test ι (fun x => ∃ z ∈ levelAt (V := V) n b (x s), score T z = x y) := by
  let R (x : A →+* ℝ) (v : V × D → ℝ) :=
    read B v ∈ levelAt n b (x s) ∧ score T (read B v) = x y
  have h : Test ι (fun x => ∃ v, R x v) := by
    apply block
    intro C _ u v
    exact (feasible B H (u.comp ι) (u s) v).conj (score_test B T (u.comp ι) v (u y))
  apply h.congr
  intro x _
  constructor
  · exact fun ⟨v,hv⟩ => ⟨_,hv⟩
  rintro ⟨z,hz⟩
  obtain ⟨v,rfl⟩ := read_onto B z
  exact ⟨v,hz⟩

theorem overK_best (H : Input B n b) (hc : IsCompact (levelAt (V := V) n b 0)) :
    OverK (best T n b) := by
  intro A _ ι s y
  let R (x : A →+* ℝ) (v : ℝ) := ∃ z ∈ levelAt (V := V) n b (x s), score T z = v
  have h : Test ι (fun x => ∃ v, R x v) := real (attainable B T H (Polynomial.C.comp ι)
    (Polynomial.C s) Polynomial.X)
  have hm : Test ι (fun x => ∀ v, R x v → v ≤ x y) :=
    forall_real ((attainable B T H (Polynomial.C.comp ι) (Polynomial.C s) Polynomial.X).imp
      (le _ Polynomial.X (Polynomial.C y)))
  apply (((attainable B T H ι s y).conj hm).disj (h.neg.conj (eq _ 0 y))).congr
  intro x _
  by_cases hn : (levelAt (V := V) n b (x s)).Nonempty
  · obtain ⟨⟨z,hz,he⟩,hu⟩ := attained T (hc.of_isClosed_subset
      (isClosed_level n b ((x s)^2) 0) (level_subset_zero _)) hn
    constructor
    · rintro (⟨⟨w,hw,hw'⟩,hmax⟩|⟨h',_⟩)
      · exact le_antisymm (hmax _ ⟨z,hz,he⟩) (hw'.symm.trans_le (hu _ hw))
      exact (h' ⟨_,z,hz,he⟩).elim
    intro hy
    exact Or.inl ⟨⟨z,hz,he.trans hy⟩,fun _ ⟨w,hw,hw'⟩ => hw'.symm.trans_le
      ((hu _ hw).trans_eq hy)⟩
  simp [R,best,maximumScore,Set.not_nonempty_iff_eq_empty.mp hn]

end Separation.Ground
