import Separation.SquareRadicals
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases

/-!
# Smooth lifts and scalar readouts of the twelve square-root rows

The first input is the spacing and the second is an independent signed
variable in place of the vanishing square root. No differentiability
assumption is made about the square root at its zero. The coefficient of
the root is detected by a smooth scalar function of spacing and sites.
-/

noncomputable section
namespace Separation.Square

open Real
namespace Readout

abbrev Site := EuclideanSpace ℝ (Fin 2)
def pt (a b : ℝ) : Site := WithLp.toLp 2 ![a,b]

private lemma df_pt {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun y => pt (f y) (g y)) p := by
  rw [differentiableAt_euclidean]
  intro i
  fin_cases i
  · exact hf
  · exact hg

private lemma df_proj {n : ℕ} (i : Fin n) (j : Fin 2)
    {z : ℝ × (Fin n → Site)} :
    DifferentiableAt ℝ (fun x : ℝ × (Fin n → Site) => x.2 i j) z :=
  differentiableAt_euclidean.mp (differentiableAt_pi.mp differentiableAt_snd i) j

private lemma df_cons {n : ℕ} {f : ℝ × ℝ → Site}
    {g : ℝ × ℝ → Fin n → Site} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun z => Matrix.vecCons (f z) (g z)) p := by
  exact hf.finCons hg

def threeII (z : ℝ × ℝ) : Fin 3 → Site :=
  ![pt 0 0, pt 1 z.2, pt z.2 1]

def fiveII (z : ℝ × ℝ) : Fin 5 → Site :=
  ![pt 0 0, pt 1 0, pt 0 1, pt 1 1, pt (1/2) z.2]

def sixII (z : ℝ × ℝ) : Fin 6 → Site :=
  ![pt 0 0, pt 1 0, pt 0 1, pt 1 1, pt (1/2) z.2, pt (1/2) (1-z.2)]

def sevenII (z : ℝ × ℝ) : Fin 7 → Site :=
  ![pt 0 0, pt 1 0, pt 0 1, pt 1 1, pt (1/2) z.2, pt (1/2) (1-z.2), pt z.2 (1/2)]

def eightII (z : ℝ × ℝ) : Fin 8 → Site :=
  ![pt 0 0, pt 1 0, pt 0 1, pt 1 1, pt (1/2) z.2, pt (1-z.2) (1/2),
    pt (1/2) (1-z.2), pt z.2 (1/2)]

def sixIV (z : ℝ × ℝ) : Fin 6 → Site :=
  let b := √(2*z.1 - 1)
  ![pt 0 0, pt z.1 0, pt 1 b, pt 1 1, pt 0 1, pt (1/2-(1-b)*z.2) ((1+b)/2-z.2)]

def sixVI (z : ℝ × ℝ) : Fin 6 → Site :=
  let t := z.1
  let r := √(t^2/(1+t^2)-1/4)
  ![pt 0 0, pt 0 1, pt t 1, pt 1 (1-√(2*t-1)), pt (1-z.2) 0, pt (t/2+r) (1/2-t*r)]

def sixVII (x : ℝ → ℝ) (z : ℝ × ℝ) : Fin 6 → Site :=
  let w := x z.1
  let y := 1 - 2*w + 3/2*w^2
  ![pt 0 0, pt 0 (1-z.2), pt (1-w) 1, pt 1 (1-y), pt (2*w) 0, pt w y]

def sevenIV (z : ℝ × ℝ) : Fin 7 → Site :=
  let t := z.1
  let b := √(2*t - 1)
  let c := t + b
  let x := 1 - √(t^2-(1-c)^2)
  let y := (1-z.2)/2
  ![pt 0 0, pt t 0, pt 1 b, pt 1 c, pt x 1, pt 0 (1-z.2), pt (√(t^2-y^2)) y]

def sevenVI (z : ℝ × ℝ) : Fin 7 → Site :=
  let r := 1 - √(2*z.1 - 1)
  let a := 1-z.1
  let b := r/2+z.2
  ![pt 0 0, pt 1 1, pt 0 r, pt r 0, pt 1 a, pt a 1, pt b b]

def nineII (z : ℝ × ℝ) : Fin 9 → Site :=
  let a := 1-z.1
  ![pt 0 0, pt 1 0, pt 0 1, pt 1 1, pt a 0, pt a 1, pt 0 a, pt 1 a, pt (a/2) z.2]

def nineIII (z : ℝ × ℝ) : Fin 9 → Site :=
  let a := 1-z.1
  let b := a/2+z.2
  ![pt 0 0, pt 1 0, pt 0 1, pt 1 1, pt a 0, pt a 1, pt 0 a, pt 1 a, pt b b]

end Readout
open Readout
attribute [local fun_prop] Readout.df_pt Readout.df_cons Readout.df_proj

/-- The input data for each row are its algebraic start conditions.
All the coordinate maps and readouts are explicit. -/
inductive Charts : {n : ℕ} → RootKind → (ℝ → ℝ) → ℝ → (ℝ × ℝ → Fin n → Site) → Prop
  | threeII {x s} : Start .three x s → Charts .three x s threeII
  | fiveII {x s} : Start .half x s → Charts .half x s fiveII
  | sixII {x s} : Start .half x s → Charts .half x s sixII
  | sevenII {x s} : Start .half x s → Charts .half x s sevenII
  | eightII {x s} : Start .half x s → Charts .half x s eightII
  | sixIV {x s} : Start .sixIV x s → Charts .sixIV x s sixIV
  | sixVI {x s} : Start .sixVI x s → Charts .sixVI x s sixVI
  | sixVII {x s} : Start .sixVII x s → Charts .sixVII x s (sixVII x)
  | sevenIV {x s} : Start .sevenIV x s → Charts .sevenIV x s sevenIV
  | sevenVI {x s} : Start .sevenVI x s → Charts .sevenVI x s sevenVI
  | nineII {x s} : Start .nineII x s → Charts .nineII x s nineII
  | nineIII {x s} : Start .nineIII x s → Charts .nineIII x s nineIII

variable {n : ℕ} {k : RootKind} {x : ℝ → ℝ} {s : ℝ} {Y : ℝ × ℝ → Fin n → Site}

theorem chart_start (H : Charts k x s Y) : Start k x s := by
  cases H <;> assumption

private lemma posVI (h : Start .sixVI x s) :
    0 < 2*s-1 ∧ 0 < s^2/(1+s^2)-1/4 := by
  change s = 2 - √2 at h
  have hs : 58/100 < s := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  refine ⟨by linarith, sub_pos.mpr ?_⟩
  rw [lt_div_iff₀ (show 0 < 1+s^2 by positivity)]
  nlinarith

private lemma posIV (h : Start .sevenIV x s) : 0 < 2*s-1 ∧
    0 < s^2-(1-(s+√(2*s-1)))^2 ∧ 0 < s^2-(1/2)^2 := by
  change s = 5 - 2*√5 at h
  have hp : 0 < (√5:ℝ) := by positivity
  have hs : 1/2 < s ∧ s < 3/5 := by
    constructor <;> nlinarith [sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have hx : 0 < 2*s-1 := by linarith [hs.1]
  have hy : √(2*s-1) < 1 := by nlinarith [sq_sqrt hx.le,hs.2]
  refine ⟨hx,?_,by nlinarith [hs.1]⟩
  nlinarith [mul_pos (show 0 < 2*s-1+√(2*s-1) by have := sqrt_pos.mpr hx; linarith)
    (sub_pos.mpr hy)]

private lemma posVII (h : Start .sevenVI x s) : 0 < 2*s-1 := by
  change s = (1 + √2 - √(2 * √2 - 1))/2 at h
  have h₂ := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h₁ : 0 < (√2:ℝ) := by positivity
  have h₃ : 0 < 2*√2-1 := by nlinarith
  have h₄ := sq_sqrt h₃.le
  have hx : (√2:ℝ) < 3/2 := by nlinarith
  have h₅ : √(2*√2-1) < √2 := by nlinarith
  linarith

set_option maxHeartbeats 1600000 in
theorem chart_readout (H : Charts k x s Y) :
    DifferentiableAt ℝ Y (s,0) ∧
    ∃ D : ℝ × (Fin n → Site) → ℝ, DifferentiableAt ℝ D (s,Y (s,0)) ∧
      ∀ t u : ℝ, D (t,Y (t,u)) = u := by
  cases H with
  | threeII h =>
    exact ⟨by unfold threeII; fun_prop, fun z => z.2 1 1, by fun_prop, fun _ _ => rfl⟩
  | fiveII h =>
    exact ⟨by unfold fiveII; fun_prop, fun z => z.2 4 1, by fun_prop, fun _ _ => rfl⟩
  | sixII h =>
    exact ⟨by unfold sixII; fun_prop, fun z => z.2 4 1, by fun_prop, fun _ _ => rfl⟩
  | sevenII h =>
    exact ⟨by unfold sevenII; fun_prop, fun z => z.2 4 1, by fun_prop, fun _ _ => rfl⟩
  | eightII h =>
    exact ⟨by unfold eightII; fun_prop, fun z => z.2 4 1, by fun_prop, fun _ _ => rfl⟩
  | sixIV h =>
    have hp : 0 < 2*s-1 := by linarith [h.1]
    refine ⟨?_, fun z => (1+√(2*z.1-1))/2-z.2 5 1, ?_, ?_⟩
    · unfold sixIV; dsimp only
      fun_prop (disch := first | exact hp.ne' | norm_num)
    · fun_prop (disch := first | exact hp.ne' | norm_num)
    intro t u
    change (1+√(2*t-1))/2-((1+√(2*t-1))/2-u) = u
    ring
  | sixVI h =>
    obtain ⟨hp,hq⟩ := posVI h
    refine ⟨?_, fun z => 1-z.2 4 0, by fun_prop, ?_⟩
    · unfold sixVI; dsimp only
      fun_prop (disch := first | exact hp.ne' | exact hq.ne' | positivity)
    intro t u
    change 1-(1-u) = u
    ring
  | sixVII h =>
    obtain ⟨_,_,_,_,_,_,_,_,hd⟩ := h
    have hc := hd.differentiableAt
    refine ⟨?_, fun z => 1-z.2 1 1, by fun_prop, ?_⟩
    · unfold sixVII; dsimp only
      fun_prop
    intro t u
    change 1-(1-u) = u
    ring
  | sevenIV h =>
    obtain ⟨hp,hq,hr⟩ := posIV h
    refine ⟨?_, fun z => 1-z.2 5 1, by fun_prop, ?_⟩
    · unfold sevenIV; dsimp only
      fun_prop (disch := first | exact hp.ne' | exact hq.ne' | simpa using hr.ne')
    intro t u
    change 1-(1-u) = u
    ring
  | sevenVI h =>
    have hp := posVII h
    refine ⟨?_, fun z => z.2 6 0-(1-√(2*z.1-1))/2, ?_, ?_⟩
    · unfold sevenVI; dsimp only
      fun_prop (disch := first | exact hp.ne' | norm_num)
    · fun_prop (disch := first | exact hp.ne' | norm_num)
    intro t u
    change (1-√(2*t-1))/2+u-(1-√(2*t-1))/2 = u
    ring
  | nineII h =>
    exact ⟨by unfold nineII; dsimp only; fun_prop, fun z => z.2 8 1, by fun_prop, fun _ _ => rfl⟩
  | nineIII h =>
    refine ⟨?_, fun z => z.2 8 0-(1-z.1)/2, by fun_prop, ?_⟩
    · unfold nineIII; dsimp only
      fun_prop
    intro t u
    change (1-t)/2+u-(1-t)/2 = u
    ring

end Separation.Square
