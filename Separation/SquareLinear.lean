import Separation.SquareReadout

/-!
# The five regular right branches at interior boundaries of the square atlas

The jump levels are specified exactly. For each crossing we only need its
isolating interval. Global comparison and the location of the crossing
inside that interval are separate steps in Paper I.
-/

noncomputable section
namespace Separation.Square
open Real
open Readout (Site pt)

namespace LinearAtlas

def sixIII (t : ℝ) : Fin 6 → Site :=
  ![pt 0 0, pt t 0, pt 1 (√(2*t-1)), pt 1 1, pt 0 1, pt (1/2) (1-√(t^2-1/4))]

def sixV (t : ℝ) : Fin 6 → Site :=
  let b := √(2*t-1)
  ![pt 0 0, pt t 0, pt 1 b, pt 1 1, pt (1-t) 1, pt 0 (1-b)]

def sixVIII (t : ℝ) : Fin 6 → Site :=
  let h := √(t^2-1/4)
  let v := 1-2*h
  let c := √(t^2-v^2)
  let w := √(t^2-(1-c)^2)
  ![pt 1 0, pt 1 1, pt v 0, pt w 1, pt 0 c, pt (1-h) (1/2)]

def sevenIII (t : ℝ) : Fin 7 → Site :=
  let b := √(2*t-1)
  ![pt 0 1, pt 1 1, pt b 0, pt (1-b) 0, pt 0 (1-t), pt 1 (1-t), pt (1/2) (1-√(t^2-1/4))]

def sevenV (t : ℝ) : Fin 7 → Site :=
  let r := 1-√(2*t-1)
  let u := r/2
  ![pt 0 0, pt 1 1, pt 0 r, pt r 0, pt 1 (1-t), pt (1-t) 1, pt u (√(t^2-u^2))]

private lemma point_smooth {f g : ℝ → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    DifferentiableAt ℝ (fun t => pt (f t) (g t)) s := by
  rw [differentiableAt_euclidean]
  intro i
  fin_cases i
  · exact hf
  · exact hg

private lemma list_smooth {n : ℕ} {f : ℝ → Site}
    {g : ℝ → Fin n → Site} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    DifferentiableAt ℝ (fun t => Matrix.vecCons (f t) (g t)) s :=
  hf.finCons hg

private lemma posVIII {s : ℝ} (hl : 0.595 < s) (hu : s < 0.61) :
    0 < s^2-1/4 ∧
    0 < s^2-(1-2*√(s^2-1/4))^2 ∧
    0 < s^2-(1-√(s^2-(1-2*√(s^2-1/4))^2))^2 := by
  have h : 0 < s^2-1/4 := by nlinarith
  let v := 1-2*√(s^2-1/4)
  have hv : 0 < v ∧ v < 0.36 := by
    unfold v
    constructor <;> nlinarith [sq_sqrt h.le, sqrt_nonneg (s^2-1/4)]
  have hc : 0.47^2 < s^2-v^2 := by nlinarith [hv.1, hv.2]
  have hc' : 0 < s^2-v^2 := by linarith
  have hc₂ : 0.47 < √(s^2-v^2) ∧ √(s^2-v^2) < 1 := by
    constructor <;> nlinarith [sq_sqrt hc'.le, sqrt_nonneg (s^2-v^2), sq_nonneg v]
  refine ⟨h, hc', ?_⟩
  change 0 < s^2-(1-√(s^2-v^2))^2
  nlinarith [hc₂.1, hc₂.2]

end LinearAtlas

/-- Two jump levels and three crossing intervals from the square atlas. -/
inductive LinearCharts : {n : ℕ} → ℝ → (ℝ → Fin n → Site) → Prop
  | sixIII {s : ℝ} : s = (√7-1)/3 → LinearCharts s LinearAtlas.sixIII
  | sixV {s : ℝ} : 0.58212344885573 < s ∧ s < 0.58212344885575 →
      LinearCharts s LinearAtlas.sixV
  | sixVIII {s : ℝ} : 0.595179839740737 < s ∧ s < 0.595179839740739 →
      LinearCharts s LinearAtlas.sixVIII
  | sevenIII {s : ℝ} : s = √(2-√3) → LinearCharts s LinearAtlas.sevenIII
  | sevenV {s : ℝ} : 0.52835846058470 < s ∧ s < 0.52835846058472 →
      LinearCharts s LinearAtlas.sevenV

attribute [local fun_prop] LinearAtlas.point_smooth LinearAtlas.list_smooth

set_option maxHeartbeats 1200000 in
theorem linear_differentiable {n : ℕ} {s : ℝ} {P : ℝ → Fin n → Site}
    (h : LinearCharts s P) : DifferentiableAt ℝ P s := by
  cases h with
  | sixIII h =>
    have hs : 1/2 < s := by
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 7), sqrt_nonneg 7]
    have hb : 0 < 2*s-1 := by linarith
    have hh : 0 < s^2-1/4 := by nlinarith
    unfold LinearAtlas.sixIII
    fun_prop (disch := first | exact hb.ne' | exact hh.ne' | norm_num)
  | sixV h =>
    have hb : 0 < 2*s-1 := by linarith [h.1]
    unfold LinearAtlas.sixV
    dsimp only
    fun_prop (disch := exact hb.ne')
  | sixVIII h =>
    obtain ⟨hh,hc,hw⟩ := LinearAtlas.posVIII (s := s) (by linarith [h.1]) (by linarith [h.2])
    unfold LinearAtlas.sixVIII
    dsimp only
    fun_prop (disch := first | exact hh.ne' | exact hc.ne' | exact hw.ne' | norm_num)
  | sevenIII h =>
    have h₃ : √(3:ℝ) < 7/4 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have hh : 0 < s^2-1/4 := by rw [h, sq_sqrt (by linarith : 0 ≤ 2-√3)]; linarith
    have hs : 0 ≤ s := h.symm ▸ sqrt_nonneg _
    have hb : 0 < 2*s-1 := by nlinarith
    unfold LinearAtlas.sevenIII
    dsimp only
    fun_prop (disch := first | exact hb.ne' | exact hh.ne' | norm_num)
  | sevenV h =>
    have hs : 1/2 < s := by linarith [h.1]
    have hb : 0 < 2*s-1 := by linarith
    have hb₁ : √(2*s-1) < 1 := by nlinarith [sq_sqrt hb.le, h.2]
    have hw : 0 < s^2-((1-√(2*s-1))/2)^2 := by nlinarith [sqrt_nonneg (2*s-1)]
    unfold LinearAtlas.sevenV
    dsimp only
    fun_prop (disch := first | exact hb.ne' | exact hw.ne' | norm_num)

end Separation.Square
