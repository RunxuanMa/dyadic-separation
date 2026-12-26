import LowMean

/-! A guarded arc contains four consecutive low windows with telescoping sum. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}

def overhang (j : ℕ) := 4*Y j-P j
def margin (j : ℕ) := tick j/10
def OpenArc (s : Stairs j) (i : ℤ) :=
  s.q (i+overhang j+margin j) = s.q (i-margin j)

lemma WellSpaced.over (h : WellSpaced s) :
    99*tick j ≤ overhang j ∧ overhang j ≤ 108*tick j ∧
      0 < overhang j ∧ overhang j ≤ P j := by
  have := h.many; have := h.wid; have := h.len
  unfold overhang; omega

lemma Stairs.turn (s : Stairs j) (i : ℤ) : s.q (i+P j) = s.q i+4 := by
  simpa using s.period i 1

lemma Stairs.between (s : Stairs j) {i l a : ℤ} (hi : i ≤ a) (hl : a ≤ l)
    (he : s.q l = s.q i) : s.q a = s.q i :=
  le_antisymm ((s.mono hl).trans he.le) (s.mono hi)

lemma Scale.four_steps (h : Scale p B f b s D) {i : ℤ} (ho : OpenArc s i) :
    s.q (i+Y j) = s.q i+1 ∧ s.q (i+2*Y j) = s.q i+2 ∧
    s.q (i+3*Y j) = s.q i+3 ∧ s.q (i+4*Y j) = s.q i+4 := by
  have hl := h.spaced.over
  have ht := h.spaced.many
  unfold OpenArc at ho
  have he := s.between (a := i) (by unfold margin; omega) (by unfold margin; omega) ho
  let n := s.q i
  have ha : s.cut (n-1) < i-margin j := (s.lt_q _ _).mp (by unfold n; omega)
  have hb : i+overhang j+margin j ≤ s.cut n :=
    (s.q_le _ _).mp (by unfold n; omega)
  have hc : i+4*Y j+margin j ≤ s.cut (n+4) := by
    rw [s.cut_four]; unfold overhang at hb; omega
  have h₀ := h.tight (n-1)
  have h₁ := h.tight n
  have h₂ := h.tight (n+1)
  have h₃ := h.tight (n+2)
  have h₄ := h.tight (n+3)
  rw [sub_add_cancel] at h₀
  rw [show n+1+1=n+2 by ring] at h₂
  rw [show n+2+1=n+3 by ring] at h₃
  rw [show n+3+1=n+4 by ring] at h₄
  unfold margin at ha hc
  refine ⟨s.slab (n := n) (by omega) (by omega),?_,?_,?_⟩
  · change s.q _ = n+2
    rw [show n+2=n+1+1 by ring]
    apply s.slab (by omega)
    rw [show n+1+1=n+2 by ring]; omega
  · change s.q _ = n+3
    rw [show n+3=n+2+1 by ring]
    apply s.slab (by omega)
    rw [show n+2+1=n+3 by ring]; omega
  have hh := s.between (a := i+overhang j) (by unfold margin; omega) (by unfold margin; omega) ho
  rw [show i+4*Y j=i+overhang j+P j by unfold overhang; ring,s.turn,hh,he]

def upLow (s : Stairs j) (v : ℤ → ℝ) (i : ℤ) := max (lowDiff s v (Y j) i) 0

def quad (j : ℕ) (g : ℤ → ℝ) (i : ℤ) :=
  g i + g (i+Y j) + g (i+2*Y j) + g (i+3*Y j)

variable {v : ℤ → ℝ}

lemma upLow_per (s : Stairs j) (hp : Cyclic (P j) v) : Cyclic (P j) (upLow s v) := by
  intro i l hi
  unfold upLow; rw [lowDiff_per s hp _ _ _ hi]

lemma quad_per (hp : Cyclic (P j) v) : Cyclic (P j) (quad j v) := by
  intro i l hi; unfold quad
  have hu (t : ℤ) : v (i+t) = v (l+t) := hp.translate t _ _ hi
  rw [hp _ _ hi,hu,hu,hu]

lemma quad_sum (hp : Cyclic (P j) v) : phaseMass j (quad j v) = 4*phaseMass j v := by
  simp only [phaseMass,quad,sum_add_distrib,sum_shift (p_pos j) hp]; ring

lemma upLow_nn (s : Stairs j) (v : ℤ → ℝ) (i : ℤ) : 0 ≤ upLow s v i := le_max_right _ _

lemma quad_nn (s : Stairs j) (v : ℤ → ℝ) (i : ℤ) : 0 ≤ quad j (upLow s v) i :=
  add_nonneg (add_nonneg (add_nonneg (upLow_nn _ _ _) (upLow_nn _ _ _))
    (upLow_nn _ _ _)) (upLow_nn _ _ _)

lemma Scale.quad_le (h : Scale p B f b s D) (hp : Cyclic (P j) v)
    {i : ℤ} (ho : OpenArc s i) :
    v (i+overhang j) - v i ≤ quad j (upLow s v) i := by
  obtain ⟨ha,hb,hc,hd⟩ := h.four_steps ho
  have hu (m : ℤ) (hm : s.q (m+Y j) ≤ s.q m+1) :
      v (m+Y j)-v m ≤ upLow s v m := by
    rw [upLow,lowDiff,if_pos hm,inc]
    exact le_max_left _ _
  have h₂ := hu (i+Y j) (by rw [show i+Y j+Y j=i+2*Y j by ring]; omega)
  have h₃ := hu (i+2*Y j) (by rw [show i+2*Y j+Y j=i+3*Y j by ring]; omega)
  have h₄ := hu (i+3*Y j) (by rw [show i+3*Y j+Y j=i+4*Y j by ring]; omega)
  rw [show i+Y j+Y j=i+2*Y j by ring] at h₂
  rw [show i+2*Y j+Y j=i+3*Y j by ring] at h₃
  rw [hp (i+3*Y j+Y j) (i+overhang j) ⟨1,by unfold overhang; ring⟩] at h₄
  unfold quad
  linarith [hu i ha.le]

end Separation.Square.InfiniteJumps.Grid
