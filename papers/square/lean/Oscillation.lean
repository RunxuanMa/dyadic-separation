import WaveLine
import Rotation

/-! A uniform finite discrepancy bound for each regular row. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset
variable {j : ℕ} {a n : ℤ} {f : ℤ → ℝ}

lemma Approx.cover (ha : Approx j a) (hj : 3 ≤ j) (s t : ℤ) :
    ∃ d w u : ℤ, t = s + d*(2*a) + P j/2*w + u ∧ |d| ≤ 10^33 ∧
    0 ≤ u ∧ u < P j/2 ∧ 10^15*u ≤ P j/2 := by
  obtain ⟨q,p,r,hq,he,hl,hu⟩ := ha
  have hp := (geom_bounds hj).2.2
  have hr : 0 < r := by linarith [twice_half j]
  let x := (t-s)%(P j/2)
  have h₁ : 0 ≤ x := Int.emod_nonneg _ (by omega)
  have h₂ : x < P j/2 := Int.emod_lt_of_pos _ (by omega)
  have h₃ := Int.emod_nonneg x hr.ne'
  have h₄ := Int.emod_lt_of_pos x hr
  have h₅ := Int.emod_add_mul_ediv x r
  have h₆ : x/r ≤ 10^16 := by
    apply le_of_mul_le_mul_left _ hr
    linarith
  have h₇ : 0 ≤ x/r := Int.ediv_nonneg h₁ hr.le
  refine ⟨x/r*q,(t-s)/(P j/2)-x/r*p,x%r,?_,?_,h₃,by linarith,by linarith⟩
  · have h₈ : x + P j/2*((t-s)/(P j/2)) = t-s := Int.emod_add_mul_ediv _ _
    have h₉ := congrArg (fun c => x/r*c) he
    dsimp at h₉
    linarith
  rw [abs_mul,abs_of_nonneg h₇]
  exact (mul_le_mul h₆ hq (abs_nonneg _) (by norm_num)).trans (by norm_num)

def budget (n : ℤ) : ℝ := 10^35 + ((n:ℝ)+1)/10^14

lemma row_swing (hj : 3 ≤ j) (hn : 0 ≤ n) (ha : Approx j a) (hf : PositiveRow n f)
    (s t : ℤ) : rowSum j n a f t - rowSum j n a f s ≤ budget n := by
  obtain ⟨d,w,u,he,hd,hu,hu',hl⟩ := ha.cover hj s t
  have h₁ := iterate_shift _ _ _ (row_translate hj hn hf a) s d
  have h₂ := row_inc hj hn hf a (s+d*(2*a)) hu hu'
  have h₃ : |(d:ℝ)| ≤ 10^33 := by exact_mod_cast hd
  have h₄ : 2*10^15*(u:ℝ) ≤ P j := by
    exact_mod_cast (show 2*10^15*u ≤ P j by linarith [twice_half j])
  have h₅ : 8*(u:ℝ)*rate j ≤ 1/10^14 := by
    linarith [mul_le_mul_of_nonneg_right h₄ (rate_range hj).1.le,mul_rate hj]
  have h₆ : 0 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [he,add_right_comm (s+d*(2*a)),row_period]
  unfold budget
  linarith [(abs_le.mp h₁).2,mul_le_mul_of_nonneg_left h₅ (show 0 ≤ (n:ℝ)+1 by linarith)]

lemma row_positive_bound (hj : 3 ≤ j) (hn : 0 ≤ n) (ha : Approx j a)
    (hf : PositiveRow n f) (t : ℤ) : |rowSum j n a f t| ≤ budget n := by
  have hp := (geom_bounds hj).2.2
  have he := row_zero hj n a f
  have hs : (Icc (0:ℤ) (P j/2-1)).Nonempty := ⟨0,mem_Icc.mpr (by omega)⟩
  rw [abs_le]
  constructor
  · by_contra! h
    have hh : ∑ s ∈ Icc 0 (P j/2-1), rowSum j n a f s < 0 :=
      sum_neg (fun s _ => by linarith [row_swing hj hn ha hf t s]) hs
    linarith
  · by_contra! h
    have hh : 0 < ∑ s ∈ Icc 0 (P j/2-1), rowSum j n a f s :=
      sum_pos (fun s _ => by linarith [row_swing hj hn ha hf s t]) hs
    linarith

theorem row_bound (hj : 3 ≤ j) (hn : 0 ≤ n) (ha : Approx j a) (hf : Regular f)
    (t : ℤ) : |rowSum j n a f t| ≤ 2*budget n := by
  have h₁ : PositiveRow n (fun i => f i+2) := by
    constructor
    · intro i; constructor <;> linarith [abs_le.mp (hf.1 i)]
    simp only [add_sub_add_right_eq_sub]
    exact hf.variation hn
  have h₂ : PositiveRow n (fun _ => 2) := by
    unfold PositiveRow; simp; norm_num
  have he : rowSum j n a f t =
      rowSum j n a (fun i => f i+2) t - rowSum j n a (fun _ => 2) t := by
    simp only [rowSum,add_mul,sum_add_distrib,add_sub_cancel_right]
  rw [he]
  exact (abs_sub _ _).trans (by linarith [row_positive_bound hj hn ha h₁ t,row_positive_bound hj hn ha h₂ t])

end Separation.Square.InfiniteJumps.Grid
