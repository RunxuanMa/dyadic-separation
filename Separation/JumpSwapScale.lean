import Separation.JumpSwap
import Separation.JumpSwapAnnulus

/-! # Scales in the empty disk comparison -/
noncomputable section
namespace Separation.Square.Jump
open Geometry Finset
open scoped Classical
variable {n : ℕ} {t r : ℝ} {x : Fin n → Plane} {P D : Finset Plane}

lemma small_offset (hr : 0 < r) (hr' : r ≤ 1/10) (h : t ≤ r^4/10^100) :
    t ≤ r/(10:ℝ)^40 := by
  have hr₃ : r^3 ≤ 1 := pow_le_one₀ hr.le (by linarith)
  linarith only [h,mul_le_mul_of_nonneg_left hr₃ hr.le,hr]

lemma swap_scale (hs : 1/100 ≤ t*Real.sqrt n)
    (hr : 0<r) (hr' : r ≤ 1/10) (h : t ≤ r^4/10^100) :
    (10:ℝ)^70 ≤ n*r^2 := by
  have hts : t ≤ r/(10:ℝ)^40 := small_offset hr hr' h
  have h₁ : 1/100 ≤ r/(10:ℝ)^40 * Real.sqrt n := hs.trans
    (mul_le_mul_of_nonneg_right hts (Real.sqrt_nonneg _))
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_pow] at h₂
  linarith only [h₂]

/-- A general numerical comparison using three radii, with the potential
bounds kept explicit. -/
lemma empty_of_exchange (ht : 0 < t) (ht' : t ≤ 4/Real.sqrt n)
    (hs : 1/100 ≤ t*Real.sqrt n) (hr : 0 < r) (hr' : r ≤ 1/10)
    (hsml : t ≤ r^4/10^100) (hx : Old (allPairs (Fin n)) N B t x)
    (hp : Pack t P) {f : Fin n → Plane} (hm : Matching t x P f D) {z : Plane}
    (hz : Inside z)
    (hhigh : r^2/10^45*n ≤ ((D.filter (fun p => r/10^4 ≤ ‖p-z‖)).card:ℝ))
    (hup : ∀ j, ‖x j-z‖ ≤ r/10^40 → U x (x j) ≤ U x z + n*r^2/10^57)
    (hnear : ∀ j, ‖x j-z‖ ≤ 5*(r/10^20) → U x (x j) ≤ U x z + n*r^2/10^29)
    (hfar : ∀ y, Inside y → r/10^20 ≤ ‖y-z‖ → U x z + 2*(n*r^2/10^57) ≤ U x y)
    (houter : ∀ y, Inside y → r/10^4 ≤ ‖y-z‖ → U x z + n*r^2/10^27 ≤ U x y) :
    ∀ i, r/10^40 ≤ ‖x i-z‖ := by
  have hbig := swap_scale hs hr hr' hsml
  have hpos : 0 < (n:ℝ) := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) hbig) (sq_nonneg _)
  let q := U x z / n + r^2/10^29
  have hq : q*n = U x z + n*r^2/10^29 := by
    unfold q
    rw [add_mul,div_mul_cancel₀ _ hpos.ne']
    ring
  have hhi : r^2/10^45*n ≤
      ((D.filter (fun p => (q + r^2/10^28)*n ≤ U x p)).card:ℝ) := by
    refine hhigh.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro y hy
    obtain ⟨hmem,hd⟩ := mem_filter.mp hy
    have hub := houter y (hp.1 _ (hm.2.2.2.1 hmem)) hd
    exact mem_filter.mpr ⟨hmem,by linarith only [hq,hub,hbig]⟩
  have hgap : 8*(r^2/10^45) ≤ r^2/10^28 := by linarith only [sq_nonneg r]
  have hsmall : 104*t < r^2/10^45 * (r^2/10^28) := by
    linarith only [hsml,pow_pos hr 4]
  have hcnt : 2 ≤ r^2/10^45*n := by linarith only [hbig]
  have hsparse := swap_sparse ht hp hx hm (by positivity) hgap hcnt hsmall hhi
  intro i
  by_contra! h
  have hL : 2 < n*r^2/10^57 := by linarith only [hbig]
  have htr : t ≤ r/10^20 := by linarith only [hr,small_offset hr hr' hsml]
  have hlo := annulus_low ht ht' htr (by positivity) (by linarith) hx hz
    hL i (hup i h.le) hfar (q := q) (fun j h' => by rw [hq]; exact hnear j h')
  linarith only [hlo,hsparse,hbig]

end Separation.Square.Jump
