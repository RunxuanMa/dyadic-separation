import Separation.JumpSwapBase
import Separation.JumpBall

/-! # A low-potential site forces many nearby sites

A point of higher potential than an occupied site by more than two must be
covered by the tuple. Covering a small ball in the resulting annulus gives a
quantitative lower bound on the number of sites in a larger central ball.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Finset
open scoped Classical
variable {n : ℕ} {t r : ℝ} {x : Fin n → Plane} {z : Plane}

lemma axis_shift (hz : Inside z) (hr : 0 < r) (hr' : r ≤ 1/10) :
    ∃ w : Plane, Inside w ∧ ‖w-z‖ = 3*r := by
  let s := if z 0 ≤ 1/2 then z 0+3*r else z 0-3*r
  have hs : 0 ≤ s ∧ s ≤ 1 := by
    unfold s
    split <;> constructor <;> linarith [(hz 0).1,(hz 0).2]
  let w : Plane := WithLp.toLp 2 (fun a => if a = 0 then s else z a)
  have hw (a) : w a = if a = 0 then s else z a := rfl
  refine ⟨w,?_,?_⟩
  · intro a
    rw [hw]
    split
    · exact hs
    exact hz a
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_eq,PiLp.sub_apply,PiLp.sub_apply,hw,hw]
  norm_num
  unfold s
  split <;> ring

theorem potential_cover (ht : 0 < t) (hx : Old (allPairs (Fin n)) N B t x)
    (i : Fin n) {y : Plane} (hy : Inside y) (hu : U x (x i) + 2 < U x y) :
    ∃ j, ‖y-x j‖ ≤ t := by
  by_contra! h
  exact hu.not_ge (unused_bound ht hx i hy (fun j => (h j).le))

theorem annulus_many (ht : 0 < t) (ht' : t ≤ 4/Real.sqrt n)
    (htr : t ≤ r) (hr : 0 < r) (hr' : r ≤ 1/10)
    (hx : Old (allPairs (Fin n)) N B t x) (hz : Inside z)
    {L : ℝ} (hL : 2 < L) (i : Fin n) (hi : U x (x i) ≤ U x z + L)
    (hfar : ∀ y, Inside y → r ≤ ‖y-z‖ → U x z + 2*L ≤ U x y) :
    (r/32)^2*(n:ℝ) ≤ ((univ.filter (fun j => ‖x j-z‖ ≤ 5*r)).card : ℝ) := by
  obtain ⟨w,hw,hd⟩ := axis_shift hz hr hr'
  have cover (y : Plane) (hy : Inside y) (h : ‖y-w‖ ≤ r) : ∃ j, ‖y-x j‖ ≤ t := by
    have hyz : r ≤ ‖y-z‖ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub w y z
      rw [norm_sub_rev w y,hd] at htri
      linarith
    exact potential_cover ht hx i hy (by linarith only [hi,hL,hfar y hy hyz])
  have hcnt := covered_ball hr (by linarith) ht ht' htr hw cover
  refine hcnt.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro j hj
  have h := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,by
    linarith only [norm_sub_le_norm_sub_add_norm_sub (x j) w z,hd,h]⟩

theorem annulus_low (ht : 0 < t) (ht' : t ≤ 4/Real.sqrt n)
    (htr : t ≤ r) (hr : 0 < r) (hr' : r ≤ 1/10)
    (hx : Old (allPairs (Fin n)) N B t x) (hz : Inside z)
    {L : ℝ} (hL : 2 < L) (i : Fin n) (hi : U x (x i) ≤ U x z + L)
    (hfar : ∀ y, Inside y → r ≤ ‖y-z‖ → U x z + 2*L ≤ U x y)
    {q : ℝ} (hnear : ∀ j, ‖x j-z‖ ≤ 5*r → U x (x j) ≤ q*n) :
    (r/32)^2*(n:ℝ) ≤ ((univ.filter (fun j => U x (x j) ≤ q*n)).card : ℝ) := by
  refine (annulus_many ht ht' htr hr hr' hx hz hL i hi hfar).trans
    (Nat.cast_le.mpr (card_le_card ?_))
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,hnear j (mem_filter.mp hj).2⟩

end Separation.Square.Jump
