import Jammed.VacancyCorners
import Jammed.VacancyGeometry
import Mathlib.Data.Finset.Sum

/-! # The two cosets of the eight-dimensional lattice

Keep an independently perforated integer parity array. Add an arbitrary
subset of the half-integral coset. Each added centre is pinned by the
integer array alone, even if some of its corners have been deleted.
-/

noncomputable section
namespace Jammed.Vacancy.Eight
open Finset

abbrev Label := Point 8 ⊕ Point 8

def table (m b : ℕ) := (full 8 m).disjSum (full 8 b)

def keep (m b : ℕ) (D : Finset Label) := table m b \ D

def point : Label → Fin 8 → ℝ
  | .inl x => fun i => x i
  | .inr z => fun i => (z i : ℝ) + 1/2

abbrev Index (m b : ℕ) (D : Finset Label) := ↥(keep m b D)

def array (m b : ℕ) (D : Finset Label) (p : Index m b D) := point p.val

variable {m b : ℕ} {D : Finset Label} {z x : Point 8}

@[simp] theorem keep_left : Sum.inl x ∈ keep m b D ↔ x ∈ full 8 m \ D.toLeft := by
  simp [keep,table]

@[simp] theorem keep_right : Sum.inr z ∈ keep m b D ↔ z ∈ full 8 b \ D.toRight := by
  simp [keep,table]

private lemma half_gap (a b : ℤ) : 1/4 ≤ ((a:ℝ)+1/2-b)^2 := by
  rcases le_or_gt b a with h | h
  · have hh : (b:ℝ) ≤ a := by exact_mod_cast h
    nlinarith only [hh]
  have hh : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
  nlinarith only [hh]

theorem point_injective : Function.Injective point := by
  have hn (x z : Point 8) : point (.inr z) ≠ point (.inl x) := by
    intro he
    have h : (z 0:ℝ)+1/2 = x 0 := congrFun he 0
    have hh := half_gap (z 0) (x 0)
    rw [h,sub_self] at hh
    norm_num at hh
  intro p q h
  cases p with
  | inl x =>
    cases q with
    | inl y => exact congrArg Sum.inl (funext fun i => Int.cast_injective (congrFun h i))
    | inr z => exact (hn x z h.symm).elim
  | inr z =>
    cases q with
    | inl x => exact (hn x z h).elim
    | inr w =>
      exact congrArg Sum.inr (funext fun i => Int.cast_injective (add_right_cancel
        (show (z i:ℝ)+1/2 = (w i:ℝ)+1/2 from congrFun h i)))

private lemma cross_gap (x z : Point 8) :
    2 ≤ ∑ i, (point (.inr z) i - point (.inl x) i)^2 := by
  calc
    _ = ∑ _i : Fin 8, (1/4:ℝ) := by norm_num
    _ ≤ _ := sum_le_sum fun i _ => half_gap (z i) (x i)

theorem feasible (hb : b < m) (D : Finset Label) :
    Jammed.Feasible m 2 (array m b D) := by
  constructor
  · rintro ⟨x | z,h⟩ i
    · have hh := (mem_full.mp (mem_sdiff.mp (keep_left.mp h)).1).1 i
      change 0 ≤ (x i:ℝ) ∧ (x i:ℝ) ≤ m
      exact_mod_cast hh
    have hh := (mem_full.mp (mem_sdiff.mp (keep_right.mp h)).1).1 i
    have hl : (0:ℝ) ≤ z i := by exact_mod_cast hh.1
    have hu : (z i:ℝ)+1 ≤ m := by exact_mod_cast (show z i+1 ≤ m by omega)
    change 0 ≤ (z i:ℝ)+1/2 ∧ (z i:ℝ)+1/2 ≤ m
    constructor <;> linarith only [hl,hu]
  rintro ⟨x | z,hx⟩ ⟨y | w,hy⟩ hne
  · have h := lattice_gap (mem_sdiff.mp (keep_left.mp hx)).1
      (mem_sdiff.mp (keep_left.mp hy)).1 (fun h => hne (Subtype.ext (congrArg Sum.inl h)))
    simp only [DistSq,array,point]
    exact_mod_cast h
  · rw [distSq_swap]
    exact cross_gap x w
  · exact cross_gap y z
  have h := lattice_gap (mem_sdiff.mp (keep_right.mp hx)).1
    (mem_sdiff.mp (keep_right.mp hy)).1 (fun h => hne (Subtype.ext (congrArg Sum.inr h)))
  simp only [DistSq,array,point,add_sub_add_right_eq_sub]
  exact_mod_cast h

private lemma corner_contact (h : Corner z x) :
    ∑ i, (point (.inr z) i - point (.inl x) i)^2 = 2 := by
  calc
    _ = ∑ _i : Fin 8, (1/4:ℝ) := by
      apply sum_congr rfl
      intro i _
      simp only [point]
      rcases h i with he | he <;> rw [he] <;> push_cast <;> ring
    _ = _ := by norm_num

private lemma zero_of_corner_rates {U : Finset (Point 8)} (hU : Independent m U)
    (hb : b < m) (hz : z ∈ full 8 b) (v : Fin 8 → ℝ)
    (hv : ∀ x ∈ full 8 m \ U, Corner z x →
      0 ≤ ∑ r, (point (.inr z) r - point (.inl x) r)*v r) : ∀ i, v i = 0 := by
  have rate (i j : Fin 8) (hij : i ≠ j) (a : ℤ) (ha : sign a) :
      0 ≤ (a:ℝ)*v i + a*v j := by
    obtain ⟨x,hx,y,hy,hx',hy',he⟩ := surviving hU hz hb hij ha
    have hh := add_nonneg (hv x hx hx') (hv y hy hy')
    rw [← sum_add_distrib] at hh
    have hf (r : Fin 8) :
        (point (.inr z) r - point (.inl x) r)*v r +
        (point (.inr z) r - point (.inl y) r)*v r =
        (if r = i then (a:ℝ) * v r else 0) + (if r = j then (a:ℝ)*v r else 0) := by
      have h : (x r:ℝ)+y r = 2*(z r:ℝ)+1 - (if r = i then (a:ℝ) else 0) -
          (if r = j then (a:ℝ) else 0) := by exact_mod_cast he r
      have hsum : (point (.inr z) r - point (.inl x) r) +
          (point (.inr z) r - point (.inl y) r) =
          (if r = i then (a:ℝ) else 0) + (if r = j then (a:ℝ) else 0) := by
        simp only [point]
        linarith only [h]
      rw [← add_mul,hsum,add_mul,ite_mul,ite_mul,zero_mul]
    simp only [hf, sum_add_distrib, sum_ite_eq', mem_univ, if_true] at hh
    exact hh
  have pair (i j : Fin 8) (hij : i ≠ j) : v i + v j = 0 := by
    have h := rate i j hij 1 pos_sign
    have h' := rate i j hij (-1) neg_sign
    norm_num at h h'
    linarith only [h,h']
  intro i
  obtain ⟨j,hji⟩ := exists_ne i
  obtain ⟨k,hki,hkj⟩ := third (by decide) hji.symm
  linarith only [pair _ _ hji, pair _ _ hki, pair _ _ hkj]

private def anchor (b : ℕ) (p : Site m D.toLeft) : Index m b D :=
  ⟨.inl p.val,keep_left.mpr p.property⟩

/-- The integer coset remains rigid and every retained half-integral point
has trivial velocity under its contacts with that coset alone. -/
theorem rigid (hb : b < m) (hD : Independent m D.toLeft) :
    Jammed.Rigid m 2 (array m b D) := by
  intro v hv
  have h₀ : ∀ p : Site m D.toLeft, ∀ i, v (anchor b p) i = 0 := by
    apply Vacancy.rigid (by decide) (by omega) hD
    refine ⟨fun p i => hv.lo (anchor b p) i, fun p i => hv.hi (anchor b p) i, ?_⟩
    intro p q hne he
    exact hv.pair (anchor b p) (anchor b q)
      (fun h => hne (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))) he
  rintro ⟨x | z,h⟩
  · exact h₀ ⟨x,keep_left.mp h⟩
  apply zero_of_corner_rates hD hb (mem_sdiff.mp (keep_right.mp h)).1
  intro x hx hcorner
  have hp := hv.pair ⟨.inr z,h⟩ (anchor b ⟨x,hx⟩)
    (by intro he; cases congrArg Subtype.val he) (corner_contact hcorner)
  simp only [PairRate,h₀,sub_zero] at hp
  exact hp

end Jammed.Vacancy.Eight
