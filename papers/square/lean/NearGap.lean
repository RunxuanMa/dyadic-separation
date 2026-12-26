import DeepCut

/-! A gap must approach the actual horizontal step within a bounded number of indices. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}

lemma spike_constants {k J l : ℤ} (hj : 1 ≤ J) (hk : k=10^28*(J+1))
    (hl : l=10^28*(k+J+5)) (hn : 0 ≤ D) (P : ℝ) (hp : 0 < P) :
    40*((J:ℝ)+1)*(3002*D*P/k)+16*(6004*D*P/l)*((k+4:ℤ)+(J:ℝ)+1) ≤ fraction*D*P := by
  have hk' : (k:ℝ) = 10^28*((J:ℝ)+1) := by exact_mod_cast hk
  have hl' : (l:ℝ) = 10^28*((k:ℝ)+J+5) := by exact_mod_cast hl
  have hj' : (1:ℝ) ≤ J := by exact_mod_cast hj
  have ha : 0 < (k:ℝ) := by linarith
  have hb : 0 < (l:ℝ) := by linarith
  have h₁ : 40*((J:ℝ)+1)*(3002*D*P/k) = (120080/10^28)*D*P := by
    rw [hk']; field_simp; ring
  have h₂ : 16*(6004*D*P/l)*((k+4:ℤ)+(J:ℝ)+1) = (96064/10^28)*D*P := by
    rw [Int.cast_add,Int.cast_ofNat,hl']; field_simp; ring
  rw [h₁,h₂]
  unfold fraction
  linarith [mul_nonneg hn hp.le]

lemma Scale.close_gap (h : Scale p B f b s D) {J k l : ℤ} (hj : 1 ≤ J)
    (hk : k=10^28*(J+1)) (hl : l=10^28*(k+J+5)) (hu : l+4 ≤ tick j)
    (hs : Samples j J) (hf : fraction*D*P j < phaseMass j (spike p f D)) :
    ∃ n, Y j-2*(l+4) < s.cut (n+1)-s.cut n := by
  by_contra! hg
  have hp := real_period j
  have hn := h.nn
  have ha : 0 < k ∧ k ≤ P j ∧ 0 < l := by have := h.spaced.len; norm_num at hk hl; omega
  have hr : (0:ℝ) < k := by exact_mod_cast ha.1
  have hr' : (0:ℝ) < l := by exact_mod_cast ha.2.2
  have hm : D ≤ 3002*D*P j/k := by
    rw [le_div_iff₀ hr]
    linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast ha.2.1 : (k:ℝ) ≤ P j) hn,
      mul_nonneg hn hp.le]
  have hc (i : ℤ) (hi : Interior s (k+4) i) : |remMass p f b s i| ≤ 3002*D*P j/k := by
    rw [le_div_iff₀ hr,mul_comm]
    exact h.tail_point ha.1 ha.2.1 hi
  exact hf.not_ge ((h.spike_total (by omega) hj hs hm hc (by positivity)
    (h.deep_spike ha.2.2 hu hg)).trans (spike_constants hj hk hl hn _ hp))

theorem close_gap_eventually (B : ℝ) : ∃ L : ℤ, 0 ≤ L ∧ ∀ᶠ j in atTop, ∀ (p : Params j)
    (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D : ℝ), Scale p B f b s D → D ≤ scaleLimit →
    ∃ n, Y j-L ≤ s.cut (n+1)-s.cut n := by
  obtain ⟨J,hj,hs⟩ := samples_exist
  let k := 10^28*(J+1)
  let l := 10^28*(k+J+5)
  refine ⟨2*(l+4),by unfold l k; norm_num; omega,?_⟩
  filter_upwards [hs,grid_grows_int (1000*(l+4)),spike_large_eventually B] with j ha hh hf
  intro p f b s D h hd
  obtain ⟨n,hn⟩ := h.close_gap (k := k) (l := l) hj rfl rfl (by unfold tick; omega) ha
    (hf p f b s D h hd)
  exact ⟨n,hn.le⟩

end Separation.Square.InfiniteJumps.Grid
