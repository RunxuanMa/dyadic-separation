import Jammed.RefinementPell
import Jammed.PopulationGrid

/-! # A translated grid of distinct extended widths

An index k records the half-open interval containing D times the width.
The upper endpoint of the target interval is trimmed by one such interval
before rounding. Distinctness and coverage therefore use the same family.
-/

noncomputable section
namespace Jammed.Plane.Refinement
open Filter

abbrev Pair := ℕ × ℕ
def side (a : Pair) : ℝ := width a.1 a.2
def coord (q s : ℝ) (a : Pair) : ℝ := (side a+q)/s

private theorem trimmed {d s u v : ℝ} (q : ℝ) (hd : 0 < d) (hs : 0 < s)
    (hx : d ≤ u*s-q) (hw : 3 ≤ (v-u)*d*s) :
    ∃ K : Finset ℕ, (v-u)*d*s/4 ≤ (K.card:ℝ) ∧
      (∀ k ∈ K, d^2 ≤ (k:ℝ) ∧ d*(u*s-q) ≤ (k:ℝ) ∧ (k:ℝ)+1 ≤ d*(v*s-q)) ∧
      ∀ t ∈ Set.Icc u v, ∃ k ∈ K, |(k:ℝ)-d*(t*s-q)| ≤ 2 := by
  let x := d*(u*s-q)
  let y := d*(v*s-q)-1
  have hxx : d^2 ≤ x := by rw [sq]; exact mul_le_mul_of_nonneg_left hx hd.le
  have hxy : x+2 ≤ y := by unfold x y; linarith only [hw]
  obtain ⟨K,hcard,hmem,hround⟩ := Population.integer_window ((sq_nonneg d).trans hxx) hxy
  refine ⟨K,?_,?_,?_⟩
  · unfold x y at hcard
    linarith only [hcard,hw]
  · intro k hk
    obtain ⟨hl,hr⟩ := Set.mem_Icc.mp ((hmem k).mp hk)
    unfold y at hr
    exact ⟨hxx.trans hl,hl,by linarith only [hr]⟩
  · intro t ht
    let z := d*(t*s-q)
    have hl : x ≤ z := mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_right ht.1 hs.le) le_rfl) hd.le
    have hr : z ≤ y+1 := by
      unfold y
      rw [sub_add_cancel]
      exact mul_le_mul_of_nonneg_left (sub_le_sub
        (mul_le_mul_of_nonneg_right ht.2 hs.le) le_rfl) hd.le
    have hm : min z y ∈ Set.Icc x y :=
      ⟨le_min hl (by linarith only [hxy]),min_le_right _ _⟩
    obtain ⟨k,hk,hb⟩ := hround _ hm
    refine ⟨k,hk,?_⟩
    have hstep : |min z y - z| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _))]
      have hmin : z-1 ≤ min z y := le_min (by linarith) (by linarith only [hr])
      linarith only [hmin]
    exact (abs_sub_le _ (min z y) z).trans (by linarith only [hb,hstep])

private theorem normalized {d s : ℝ} (hd : 0 < d) (hs : 0 < s)
    (x q t : ℝ) (h : |d*x-d*(t*s-q)| ≤ 3) :
    |(x+q)/s-t| ≤ 3/(d*s) := by
  have he : d*s*((x+q)/s-t) = d*x-d*(t*s-q) := by
    field_simp
    ring
  rw [le_div_iff₀' (mul_pos hd hs)]
  rw [← he,abs_mul,abs_of_pos (mul_pos hd hs)] at h
  exact h

/-- Quantitative finite version in terms of the chosen denominator. -/
theorem Pell.grid {e D : ℕ} (h : Pell e D) {s u v : ℝ} (q : ℝ)
    (hs : 0 < s) (hx : (D:ℝ) ≤ u*s-q) (hw : 3 ≤ (v-u)*D*s) :
    ∃ K : Finset ℕ, ∃ f : ℕ → Pair, (v-u)*D*s/4 ≤ (K.card:ℝ) ∧
      Set.InjOn (fun k => side (f k)) (↑K : Set ℕ) ∧
      (∀ k ∈ K, (f k).2 < D ∧ coord q s (f k) ∈ Set.Icc u v) ∧
      ∀ t ∈ Set.Icc u v, ∃ k ∈ K, |coord q s (f k) - t| ≤ 3/(D*s) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast h.pos
  obtain ⟨K,hcard,hmem,hround⟩ := trimmed q hd hs hx hw
  have pick : ∀ k : ℕ, ∃ a : Pair, k ∈ K →
      a.2 < D ∧ (k:ℝ) ≤ D*side a ∧ D*side a < (k:ℝ)+1 := by
    intro k
    by_cases hk : k ∈ K
    · obtain ⟨m,p,hp,hl,hr⟩ := h.strip (show D^2 ≤ k by exact_mod_cast (hmem k hk).1)
      exact ⟨(m,p),fun _ => ⟨hp,hl,hr⟩⟩
    · exact ⟨(0,0),fun h => (hk h).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice pick
  refine ⟨K,f,hcard,?_,?_,?_⟩
  · intro i hi j hj he
    change side (f i) = side (f j) at he
    obtain ⟨_,hil,hir⟩ := hf i hi
    obtain ⟨_,hjl,hjr⟩ := hf j hj
    rw [he] at hil hir
    have h₁ : i < j+1 := by exact_mod_cast hil.trans_lt hjr
    have h₂ : j < i+1 := by exact_mod_cast hjl.trans_lt hir
    omega
  · intro k hk
    obtain ⟨hp,hl,hr⟩ := hf k hk
    obtain ⟨_,hl',hr'⟩ := hmem k hk
    have h₁ := le_of_mul_le_mul_left (hl'.trans hl) hd
    have h₂ := le_of_mul_le_mul_left (hr.le.trans hr') hd
    exact ⟨hp,(le_div_iff₀ hs).mpr (by linarith only [h₁]),
      (div_le_iff₀ hs).mpr (by linarith only [h₂])⟩
  · intro t ht
    obtain ⟨k,hk,hb⟩ := hround _ ht
    obtain ⟨_,hl,hr⟩ := hf k hk
    refine ⟨k,hk,normalized hd hs _ _ _ ?_⟩
    have ha : |(D:ℝ)*side (f k)-k| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith only [hr],by linarith only [hl]⟩
    exact (abs_sub_le _ (k:ℝ) _).trans (by linarith only [ha,hb])

end Jammed.Plane.Refinement
