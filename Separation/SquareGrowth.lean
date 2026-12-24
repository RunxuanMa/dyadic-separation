import Separation.SquarePacking

/-! # An explicit n^(5/2) law for the right derivative at zero -/
noncomputable section
namespace Separation.Square
open Geometry Distance Cube Filter Topology Finset
open scoped RealInnerProductSpace Classical
variable {V : Type*} [Fintype V] {x v : V → Plane} {p q w : Plane}


def value (n : ℕ) (t : ℝ) := best (allPairs (Fin n)) N B t / 2

lemma wide_square : Wide N B := by
  intro p e he
  by_contra! h
  have ht (y : Plane) (hy : Inside y) : (y 0 - p 0)*e 1 = (y 1-p 1)*e 0 := by
    obtain ⟨t,hh⟩ := h y (inside_iff.mp hy)
    have hi (i) : y i - p i = t * e i := congrArg (fun z : Plane => z i) hh
    rw [hi,hi]
    ring
  let a : Plane := WithLp.toLp 2 ![1,0]
  let b : Plane := WithLp.toLp 2 ![0,1]
  have ha : Inside a := by intro i;fin_cases i <;> simp [a]
  have hb : Inside b := by intro i;fin_cases i <;> simp [b]
  have h0 := ht 0 (by intro i;simp)
  have h1 := ht a ha
  have h2 := ht b hb
  simp only [show a 0 = 1 from rfl,show a 1 = 0 from rfl] at h1
  simp only [show b 0 = 0 from rfl,show b 1 = 1 from rfl] at h2
  have h3 : ((0:ℝ)-p 0)*e 1 = (0-p 1)*e 0 := h0
  apply he
  ext i
  fin_cases i <;> simp <;> linarith

lemma square_compact (V : Type*) [Fintype V] : IsCompact (levelAt (V := V) N B 0) := by
  refine (isCompact_closedBall (0:V → Plane) 2).of_isClosed_subset
    (isClosed_level N B (0^2) 0) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
  intro i
  simpa using diameter (inside_iff.mpr (show x i ∈ container N B from hx.2 i))
    (q := 0) (by intro a;simp)

lemma zero_eligible (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    ZeroData (allPairs V) N B := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨i,j,hij⟩ := exists_pair_ne V
  have hx : (0:V → Plane) ∈ levelAt N B 0 := by
    refine ⟨by simp,fun _ => inside_iff.mp (by intro a;simp)⟩
  obtain ⟨v,hv,_⟩ := grid_launch (0:V → Plane)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hy⟩ := (hp.and (launch_ray hx hv)).exists
  refine ⟨⟨⟨(i,j),by simp [allPairs,mem_offDiag,hij]⟩,
    fun e he => (mem_offDiag.mp he).2.2,fun a b h => Or.inl ?_⟩,wide_square,
    square_compact V,⟨t,ht,_,hy⟩⟩
  simp [allPairs,mem_offDiag,h]

/-- Absolute bounds for every n ≥ 200. The score in value counts each pair once. -/
theorem growth (n : ℕ) (hn : 200 ≤ n) :
    ∃ a : ℝ, Tendsto (fun t => (value n 0 - value n t)/t) (𝓝[>] 0) (𝓝 a) ∧
      (n:ℝ)^2 * Real.sqrt n / 4800 ≤ a ∧ a ≤ 2 * (n:ℝ)^2 * Real.sqrt n := by
  have hn' : 200 ≤ Fintype.card (Fin n) := by simpa using hn
  have H := zero_eligible (Fin n) (by omega)
  obtain ⟨a,ha,_,ht,_⟩ := zero_coefficient H
  obtain ⟨x,v,hx,hv,he⟩ := ha.1
  refine ⟨a/2,?_,?_,?_⟩
  · apply (ht.div_const 2).congr'
    exact Eventually.of_forall fun t => by unfold value zeroLoss;ring
  · have hl := cost_lower H hx hv.1 hn'
    have hb := mass_lower (corners H hx) hv.2 hn'
    rw [Fintype.card_fin,he] at hl
    rw [Fintype.card_fin] at hb
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨w,hw,hc⟩ := grid_launch x
  have hle : a ≤ zeroCost (allPairs (Fin n)) x w := ha.2 ⟨x,w,hx,hw,rfl⟩
  have hb := (cost_bounds x w).2
  rw [Fintype.card_fin] at hc hb
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) n)]

end Separation.Square
