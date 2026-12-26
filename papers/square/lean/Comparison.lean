import FourPack
import RightTrace
import Shifts

/-! The remaining score estimates and the genuine right-trace criterion. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Jump Filter

variable {j : ℕ}

/-- The score makes sense for every index, even when the resulting
configuration has an empty T-window and does not certify feasibility. -/
def weight (p : Params j) (m : ℤ) := -(k j:ℝ) * total (p.points m)

theorem weight_reflect (p : Params j) (m : ℤ) : weight p (-1-m) = weight p m := by
  have h : fourWave j p.A (-1-m) = fourWave j p.A m := by
    funext x
    unfold fourWave teeth
    rw [show x-(-1-m)-1 = x+m by ring,show x+(-1-m) = x-m-1 by ring,add_comm]
  unfold weight Params.points
  rw [h]

theorem weight_half (p : Params j) (m : ℤ) : weight p (P j/2 + m) = weight p m := by
  have h : fourWave j p.A (P j/2+m) = fourWave j p.A m := by
    funext x
    unfold fourWave teeth tooth
    rw [show x-(P j/2+m)-1 = x-m-1-P j/2 by ring,Int.sub_emod_right,
        show x+(P j/2+m) = x+m+P j/2 by ring,Int.add_emod_right]
  unfold weight Params.points
  rw [h]

def Safe (j : ℕ) (m d : ℤ) := Away (W j) m d ∧ Away (V j) m d

private lemma reflected_safe (j : ℕ) {m : ℤ} (hm : Safe j m 80) :
    Safe j (P j/2 - X j - 1 - m) 77 := by
  have hw : P j/2 = V j * W j := by linarith [twice_half j,area j]
  have hv : P j/2 = W j * V j := by rw [hw,mul_comm]
  have hx : X j = 2*(H j:ℤ)*W j + 2 := by linarith [hor_step j,transition j]
  constructor
  · intro a
    have hh := hm.1 (V j - 2*(H j:ℤ) - a)
    rw [sub_mul,sub_mul] at hh
    rw [hw,hx]
    simp only [le_abs] at hh ⊢
    omega
  · intro a
    have hh := hm.2 (W j - 2*(L j:ℤ) - a)
    rw [sub_mul,sub_mul] at hh
    rw [hv,hor_step]
    simp only [le_abs] at hh ⊢
    omega

private lemma shift_safe (j : ℕ) {m i : ℤ} (hm : Safe j m 77) (hi : -18 ≤ i) (hu : i ≤ 0) :
    Safe j (m+i*X j) 40 := by
  have hx : X j = 2*(H j:ℤ)*W j + 2 := by linarith [hor_step j,transition j]
  constructor
  · intro a
    have hh := hm.1 (a-i*(2*(H j:ℤ)))
    rw [sub_mul,mul_assoc i] at hh
    rw [hx,mul_add]
    simp only [le_abs] at hh ⊢
    omega
  · intro a
    have hh := hm.2 (a-i*(2*(L j:ℤ)))
    rw [sub_mul,mul_assoc i] at hh
    rw [hor_step]
    simp only [le_abs] at hh ⊢
    omega

/-- A one-sided second-difference estimate on actual, unnormalized scores.
Only phases at least forty index steps from each wall are used. -/
def WeightBound (p : Params j) : Prop :=
  ∃ c : ℝ, 4 ≤ c ∧ ∀ m : ℤ, Safe j m 40 → ∀ d : ℤ, Label (P j) (X j) m d →
    weight p (m+X j) + weight p (m-X j) - 2*weight p m ≤ (2202/1000 - (d:ℝ))*c

/-- Two adjacent trial scores bound the strict competitor up to an error.
Neither trial point set is assumed to fit at the target spacing. -/
def PairBound (p : Params j) (y : Config (population j)) : Prop :=
  ∃ m e : ℤ, 0 ≤ e ∧ Away (W j) m (e+45) ∧ Safe j m 80 ∧
    P j - 3*X j - e ≤ 2*m ∧ 2*m ≤ X j + e ∧
    2 * k j * total y + weight p m + weight p (m+X j) ≤ 1/25

theorem improve (hj : 3 ≤ j) (p : Params j) (curv : WeightBound p)
    {y : Config (population j)} (h : PairBound p y) :
    ∃ l, Duplicate (P j) (X j) l ∧ target j ≤ total (p.points l) - total y := by
  obtain ⟨m,e,he,hf,hs,ha,hb,hscore⟩ := h
  obtain ⟨r,hr,st,cuts⟩ := normalize_phase hj he hf ha hb
  have ha' : Safe j r 77 := by
    rcases hr with h|h
    · rw [h]; exact ⟨fun a => le_trans (by decide) (hs.1 a),
        fun a => le_trans (by decide) (hs.2 a)⟩
    · rw [h]; exact reflected_safe j hs
  have hh : weight p r + weight p (r+X j) = weight p m + weight p (m+X j) := by
    rcases hr with h|h
    · rw [h]
    · have hr₁ : r = P j/2 + (-1-(m+X j)) := by unfold P X; omega
      have hr₂ : r+X j = P j/2 + (-1-m) := by omega
      rw [hr₂,hr₁,weight_half,weight_half,weight_reflect,weight_reflect,add_comm]
  obtain ⟨c,hc,hd⟩ := curv
  let Q (i : ℤ) := weight p (r+i*X j)
  have hq : Curvature (P j) (X j) r c Q := by
    intro i hi hu d hlabel
    unfold second Q
    rw [show r+(i+1)*X j = r+i*X j+X j by ring,
        show r+(i-1)*X j = r+i*X j-X j by ring]
    exact hd _ (shift_safe j ha' hi hu) _ hlabel
  obtain ⟨i,-,hi,hit⟩ := choose_shift st cuts (by linarith : 0 < c) hq
  refine ⟨r+i*X j,hi,?_⟩
  dsimp only [Q] at hit
  rw [zero_mul, add_zero,one_mul] at hit
  rw [hh] at hit
  unfold weight at hit hscore
  have hk : (0:ℝ) < k j := by exact_mod_cast (show 0 < k j by have := lower j; omega)
  unfold target
  rw [div_le_iff₀ (by positivity : 0 < 100 * (k j:ℝ))]
  linarith

/-- A finite reduction to the second-difference estimate and the two-score
upper bound. No optimality of a four-wave configuration is required. -/
theorem event_of_estimates (hj : 3 ≤ j) (p : Params j) (curv : WeightBound p)
    (pairs : ∀ y, Above (spacing j p.u) y → PairBound p y) :
    Event (population j) (spacing j p.u) ∧
      target j ≤ drop (population j) (spacing j p.u) := by
  obtain ⟨ht,hr⟩ := p.interior hj
  refine event_of_advantage (by have := population_lower j; omega) ht hr (target_pos j) ?_
  intro y hy
  obtain ⟨l,hd,hq⟩ := improve hj p curv (pairs y hy)
  exact ⟨p.points l,p.fits hj hd,hq⟩

/-- Conditional on two explicit score estimates for the finite grids. -/
theorem infinite_of_estimates
    (est : ∀ᶠ j in atTop, ∃ p : Params j, WeightBound p ∧
      ∀ y, Above (spacing j p.u) y → PairBound p y) :
    {n : ℕ | 0 < J n}.Infinite := by
  apply infinite_of_events
  filter_upwards [eventually_ge_atTop 3, est] with j hj h
  obtain ⟨p,hc,hp⟩ := h
  exact ⟨_,(event_of_estimates hj p hc hp).1⟩

end Separation.Square.InfiniteJumps.Grid
