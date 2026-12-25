import Separation.TwelveLift

/-!
# Right-hand charts for the last five transitions of the twelve-site square

The site ordering and the scalar equations agree with the tail certificate
in Paper I. Its isolated scalar root germs and their regularity are inputs.
The derivative at the opening of the GH/GH branch, its nonzero lift vector
and the regularity of all site coordinates are proved below.
-/

noncomputable section
namespace Separation.Square.Twelve.Tail
open Real Filter Topology
open Readout (pt)

private lemma point_smooth {f g : ℝ → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    DifferentiableAt ℝ (fun t => pt (f t) (g t)) s := by
  rw [differentiableAt_euclidean]
  intro i
  fin_cases i
  · exact hf
  · exact hg

private lemma list_smooth {n : ℕ} {f : ℝ → Plane}
    {g : ℝ → Fin n → Plane} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    DifferentiableAt ℝ (fun t => Matrix.vecCons (f t) (g t)) s :=
  hf.finCons hg

attribute [local fun_prop] point_smooth list_smooth

def b (x : ℝ) := 1 - 2*x
def y (t x : ℝ) := √(t^2 - x^2)
def w (t x : ℝ) := 1 - 2*y t x
def d (t x : ℝ) := √(t^2 - (w t x)^2)
def p (t x : ℝ) := (x + √3*y t x)/2
def q (t x : ℝ) := (b x - d t x)/2

/-- At sites 0 and 6 the horizontal offsets are taken from the opposite side. -/
def pack (x z yx yz dx dz Ux Uy Vx Vy : ℝ) : Sites :=
  ![pt dz 0, pt (b x) 0, pt Ux Uy, pt 1 0, pt 1 (2*yx), pt (1-x) yx,
    pt (1-dx) 1, pt (1-b z) 1, pt (1-Vx) (1-Vy), pt 0 1, pt 0 (1-2*yz), pt z (1-yz)]

private theorem pack_smooth {s : ℝ} {x z yx yz dx dz Ux Uy Vx Vy : ℝ → ℝ}
    (hx : DifferentiableAt ℝ x s) (hz : DifferentiableAt ℝ z s)
    (hyx : DifferentiableAt ℝ yx s) (hyz : DifferentiableAt ℝ yz s)
    (hdx : DifferentiableAt ℝ dx s) (hdz : DifferentiableAt ℝ dz s)
    (hUx : DifferentiableAt ℝ Ux s) (hUy : DifferentiableAt ℝ Uy s)
    (hVx : DifferentiableAt ℝ Vx s) (hVy : DifferentiableAt ℝ Vy s) :
    DifferentiableAt ℝ (fun t => pack (x t) (z t) (yx t) (yz t) (dx t) (dz t)
      (Ux t) (Uy t) (Vx t) (Vy t)) s := by
  unfold pack b
  fun_prop

/-! ## VIII. GH/GH at the seventh transition -/

def StartVIII (s : ℝ) (u : ℝ → ℝ) : Prop :=
  0.38206 < s ∧ s < 0.38208 ∧ u s = √(s^2-((1-s)/2)^2) ∧
    (∀ᶠ t in 𝓝 s, (b (u t)-p t (u t))^2 + (1-√3*p t (u t))^2 = t^2) ∧
    ∃ a, a < 0 ∧ HasDerivAt u a s

def base (u : ℝ → ℝ) (t : ℝ) : Sites :=
  pack (u t) (u t) (y t (u t)) (y t (u t)) 0 0
    (p t (u t)) (1-√3*p t (u t)) (p t (u t)) (1-√3*p t (u t))

def velocity (_ : ℝ) : Sites :=
  ![pt 1 0,0,0,0,0,0,pt (-1) 0,0,0,0,0,0]

def rad (u : ℝ → ℝ) (t : ℝ) := t^2 - (w t (u t))^2
def cVIII (s : ℝ) (u : ℝ → ℝ) := 2*s + 4*s*(s-u s*deriv u s)/y s (u s)
def chart (u : ℝ → ℝ) (z : ℝ × ℝ) : Sites := base u z.1 + z.2 • velocity z.1
def rowVIII (u : ℝ → ℝ) : ℝ → Sites := lifted (rad u) (chart u)

private theorem idSq (s : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*s) s := by
  simpa using (hasDerivAt_id' s).fun_pow 2

private theorem downSq {s c : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f c s) :
    HasDerivAt (fun t => f t ^ 2) (2*f s*c) s := by
  simpa using hf.fun_pow 2

private theorem base_smooth {s : ℝ} {u : ℝ → ℝ} (hu : DifferentiableAt ℝ u s)
    (hy : DifferentiableAt ℝ (fun t => y t (u t)) s) :
    DifferentiableAt ℝ (base u) s := by
  have hp : DifferentiableAt ℝ (fun t => p t (u t)) s := by
    unfold p
    fun_prop (disch := norm_num)
  have hg : DifferentiableAt ℝ (fun t => 1-√3*p t (u t)) s := by fun_prop
  exact pack_smooth hu hu hy hy (differentiableAt_const 0) (differentiableAt_const 0)
    hp hg hp hg

theorem rowVIII_data {s : ℝ} {u : ℝ → ℝ} (h : StartVIII s u) :
    RootData s (rad u) (cVIII s u) (chart u) velocity := by
  obtain ⟨hl, hh, hs, _, a, ha, hu⟩ := h
  have hsp : 0 < s := by linarith
  have hp : 0 < s^2-((1-s)/2)^2 := by nlinarith
  have hup : 0 < u s := hs.symm ▸ sqrt_pos.mpr hp
  have hy : s^2-(u s)^2 = ((1-s)/2)^2 := by
    rw [hs, sq_sqrt hp.le]
    ring
  have hyp : 0 < s^2-(u s)^2 := hy.symm ▸ sq_pos_of_pos (by linarith)
  have hw : w s (u s) = s := by
    unfold w y
    rw [hy, sqrt_sq (by linarith)]
    ring
  have hdy := ((idSq s).fun_sub (downSq hu)).sqrt hyp.ne'
  have hdw := (hdy.const_mul 2).const_sub 1
  have hb := base_smooth hu.differentiableAt hdy.differentiableAt
  have hv : DifferentiableAt ℝ velocity s := differentiableAt_const _
  refine ⟨by simp [rad, hw], ?_, ?_, ?_, ?_, hv.continuousAt, ?_⟩
  · unfold cVIII
    rw [hu.deriv]
    have h1 : 0 < s-u s*a := sub_pos.mpr ((mul_neg_of_pos_of_neg hup ha).trans hsp)
    exact add_pos (by positivity) (div_pos (by positivity) (sqrt_pos.mpr hyp))
  · convert (idSq s).fun_sub (downSq hdw) using 1
    unfold cVIII
    rw [hu.deriv]
    change _ = 2*s - 2*w s (u s)*(-(2*((2*s-2*u s*a)/(2*y s (u s)))))
    rw [hw]
    ring
  · have h₁ : DifferentiableAt ℝ (fun z : ℝ × ℝ => base u z.1) (s,0) :=
      hb.comp (f := Prod.fst) (g := base u) (s,(0:ℝ)) differentiableAt_fst
    have h₂ : DifferentiableAt ℝ (fun z : ℝ × ℝ => velocity z.1) (s,0) :=
      hv.comp (f := Prod.fst) (g := velocity) (s,(0:ℝ)) differentiableAt_fst
    exact h₁.fun_add (differentiableAt_snd.fun_smul h₂)
  · intro t v
    simp [chart]
  · intro he
    have h0 : (1:ℝ) = 0 := congrArg (fun X : Sites => X 0 0) he
    exact one_ne_zero h0


/-! ## The common regular coordinates -/

def tailSites (t x z Ux Uy Vx Vy : ℝ) : Sites :=
  pack x z (y t x) (y t z) (d t x) (d t z) Ux Uy Vx Vy

def hjX (t x : ℝ) := (d t x + √3*w t x)/2
def hjY (t x : ℝ) := (w t x + √3*d t x)/2

private structure Regular (s : ℝ) (u : ℝ → ℝ) : Prop where
  arg : DifferentiableAt ℝ u s
  dy : DifferentiableAt ℝ (fun t => y t (u t)) s
  dw : DifferentiableAt ℝ (fun t => w t (u t)) s
  dd : DifferentiableAt ℝ (fun t => d t (u t)) s

private theorem regular_of_pos {s : ℝ} {u : ℝ → ℝ} (hu : DifferentiableAt ℝ u s)
    (hy : 0 < s^2-(u s)^2) (hd : 0 < s^2-(w s (u s))^2) : Regular s u := by
  have dy : DifferentiableAt ℝ (fun t => y t (u t)) s := by
    unfold y
    fun_prop (disch := exact hy.ne')
  have dw : DifferentiableAt ℝ (fun t => w t (u t)) s := by
    unfold w
    fun_prop
  refine ⟨hu,dy,dw,?_⟩
  unfold d
  fun_prop (disch := exact hd.ne')

private theorem w_bounds {s a : ℝ} (hl : 0.385 < s) (hh : s < 0.389)
    (ha : 0.18 < a) (hb : a < 0.22) :
    0 < s^2-a^2 ∧ 0.30 < w s a ∧ w s a < 0.37 := by
  have h : 0 < s^2-a^2 := by nlinarith
  have hy : 0.315 < y s a ∧ y s a < 0.35 := by
    unfold y
    constructor <;> nlinarith [sq_sqrt h.le, sqrt_nonneg (s^2-a^2)]
  unfold w
  exact ⟨h, by linarith [hy.2], by linarith [hy.1]⟩

private theorem regular {s : ℝ} {u : ℝ → ℝ} (hl : 0.385 < s) (hh : s < 0.389)
    (ha : 0.18 < u s) (hb : u s < 0.22) (hu : DifferentiableAt ℝ u s) :
    Regular s u := by
  obtain ⟨h,h1,h2⟩ := w_bounds hl hh ha hb
  exact regular_of_pos hu h (by nlinarith)

private theorem Regular.hj {s : ℝ} {u : ℝ → ℝ} (h : Regular s u) :
    DifferentiableAt ℝ (fun t => hjX t (u t)) s ∧
    DifferentiableAt ℝ (fun t => hjY t (u t)) s := by
  obtain ⟨_,_,hw,hd⟩ := h
  unfold hjX hjY
  constructor <;> fun_prop (disch := norm_num)

private theorem Regular.qdiff {s : ℝ} {u : ℝ → ℝ} (h : Regular s u) :
    DifferentiableAt ℝ (fun t => q t (u t)) s := by
  obtain ⟨hu,_,_,hd⟩ := h
  unfold q b
  fun_prop (disch := norm_num)

private theorem tailSites_smooth {s : ℝ} {x z Ux Uy Vx Vy : ℝ → ℝ}
    (hx : Regular s x) (hz : Regular s z)
    (hUx : DifferentiableAt ℝ Ux s) (hUy : DifferentiableAt ℝ Uy s)
    (hVx : DifferentiableAt ℝ Vx s) (hVy : DifferentiableAt ℝ Vy s) :
    DifferentiableAt ℝ (fun t => tailSites t (x t) (z t)
      (Ux t) (Uy t) (Vx t) (Vy t)) s :=
  pack_smooth hx.arg hz.arg hx.dy hz.dy hx.dd hz.dd hUx hUy hVx hVy

/-! ## IX. GJ/HJ -/

def StartIX (s : ℝ) (u : ℝ → ℝ) : Prop :=
  0.38563 < s ∧ s < 0.38564 ∧ 0.18 < u s ∧ u s < 0.21 ∧
    (∀ᶠ t in 𝓝 s, (q t (u t))^2 + ((1-b (u t)/√3)/2)^2 = t^2) ∧
    DifferentiableAt ℝ u s

def rowIX (u : ℝ → ℝ) (t : ℝ) : Sites :=
  let z := u t
  let x := q t z
  tailSites t x z (d t z + z) (y t z) (hjX t x) (hjY t x)

theorem rowIX_smooth {s : ℝ} {u : ℝ → ℝ} (h : StartIX s u) :
    DifferentiableAt ℝ (rowIX u) s := by
  obtain ⟨hl,hh,ha,hb,he,hu⟩ := h
  have hz := regular (by linarith : 0.385 < s) (by linarith) ha (by linarith) hu
  have h3 : 1.73 < √3 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sqrt_nonneg 3]
  have h3p : 0 < √3 := by positivity
  have h0 : 0 < b (u s)/√3 := div_pos (by unfold b; linarith) h3p
  have h1 : b (u s)/√3 < 0.38 := (div_lt_iff₀ h3p).mpr (by unfold b; linarith)
  have heq : s^2-(q s (u s))^2 = ((1-b (u s)/√3)/2)^2 := by
    linarith [he.self_of_nhds]
  have hw : w s (q s (u s)) = b (u s)/√3 := by
    unfold w y
    rw [heq, sqrt_sq (by linarith)]
    ring
  have hx : Regular s (fun t => q t (u t)) := by
    apply regular_of_pos hz.qdiff
    · rw [heq]
      exact sq_pos_of_pos (by linarith)
    · rw [hw]
      nlinarith
  exact tailSites_smooth hx hz (hz.dd.fun_add hu) hz.dy hx.hj.1 hx.hj.2


/-! ## X. GHJ/H -/

def StartX (s : ℝ) : Prop := 0.38584 < s ∧ s < 0.38585

def zX (t : ℝ) := (2*√3 + 5*√(28*t^2-4))/28
def xX (t : ℝ) := q t (zX t)
def lenSq (t : ℝ) := (b (zX t))^2 + (w t (xX t))^2
def height (t : ℝ) := √(t^2/lenSq t - 1/4)

def rowX (t : ℝ) : Sites :=
  tailSites t (xX t) (zX t) (d t (zX t) + zX t) (y t (zX t))
    (b (zX t)/2 + height t*w t (xX t)) (w t (xX t)/2 + height t*b (zX t))

private theorem sqrt_three : (1.73 : ℝ) < √3 ∧ √3 < 1.74 := by
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sqrt_nonneg 3]

private theorem zX_bounds {s : ℝ} (h : StartX s) :
    0.196 < zX s ∧ zX s < 0.198 ∧ DifferentiableAt ℝ zX s := by
  obtain ⟨hl,hh⟩ := h
  have hp : 0 < 28*s^2-4 := by nlinarith
  have ht : 0.410 < √(28*s^2-4) ∧ √(28*s^2-4) < 0.411 := by
    constructor <;> nlinarith [sq_sqrt hp.le, sqrt_nonneg (28*s^2-4)]
  unfold zX
  exact ⟨by linarith [ht.1,sqrt_three.1], by linarith [ht.2,sqrt_three.2],
    by fun_prop (disch := first | exact hp.ne' | norm_num)⟩

private theorem xX_bounds {s : ℝ} (h : StartX s) :
    0.18 < xX s ∧ xX s < 0.22 := by
  obtain ⟨ha,hb,_⟩ := zX_bounds h
  obtain ⟨hl,hh⟩ := h
  have hw : 0.332 < w s (zX s) ∧ w s (zX s) < 0.34 := by
    have hp : 0 < s^2-(zX s)^2 := by nlinarith
    unfold w y
    constructor <;> nlinarith [sq_sqrt hp.le, sqrt_nonneg (s^2-(zX s)^2)]
  have hd : 0.18 < d s (zX s) ∧ d s (zX s) < 0.21 := by
    have hp : 0 < s^2-(w s (zX s))^2 := by nlinarith [hw.1,hw.2]
    unfold d
    constructor <;> nlinarith only [sq_sqrt hp.le, sqrt_nonneg (s^2-(w s (zX s))^2),
      hw.1,hw.2,hl,hh]
  unfold xX q b
  constructor <;> linarith [hd.1,hd.2]

private theorem height_pos {s : ℝ} (h : StartX s) :
    0 < lenSq s ∧ 0 < s^2/lenSq s - 1/4 := by
  obtain ⟨ha,hb,_⟩ := zX_bounds h
  obtain ⟨hx,hy⟩ := xX_bounds h
  obtain ⟨hl,hh⟩ := h
  obtain ⟨_,hw₁,hw₂⟩ := w_bounds (by linarith : 0.385 < s) (by linarith) hx hy
  have hb₁ : 0 < b (zX s) := by unfold b; linarith
  have hb₂ : b (zX s) < 0.61 := by unfold b; linarith
  have hL : 0 < lenSq s := by unfold lenSq; positivity
  refine ⟨hL, sub_pos.mpr ((lt_div_iff₀ hL).mpr ?_)⟩
  unfold lenSq
  nlinarith only [hl,hw₁,hw₂,hb₁,hb₂]

theorem rowX_smooth {s : ℝ} (h : StartX s) : DifferentiableAt ℝ rowX s := by
  obtain ⟨ha,hb,dz⟩ := zX_bounds h
  obtain ⟨hx,hy⟩ := xX_bounds h
  obtain ⟨hL,hp⟩ := height_pos h
  obtain ⟨hl,hh⟩ := h
  have hl' : 0.385 < s := by linarith
  have hh' : s < 0.389 := by linarith
  have rz := regular hl' hh' (by linarith) (by linarith) dz
  have rx : Regular s xX := regular hl' hh' hx hy rz.qdiff
  have dw := rx.dw
  have db : DifferentiableAt ℝ (fun t => b (zX t)) s := by
    unfold b
    fun_prop
  have dl : DifferentiableAt ℝ lenSq s := by
    unfold lenSq
    fun_prop
  have dh : DifferentiableAt ℝ height s := by
    unfold height
    fun_prop (disch := first | exact hL.ne' | exact hp.ne' | norm_num)
  unfold rowX
  apply tailSites_smooth rx rz (rz.dd.fun_add dz) rz.dy <;> fun_prop (disch := norm_num)

/-! ## XI and XII. HJ/HJ and GJ/GJ -/

def StartXI (s : ℝ) (u : ℝ → ℝ) : Prop :=
  0.38741 < s ∧ s < 0.38742 ∧ 0.19 < u s ∧ u s < 0.21 ∧
    (∀ᶠ t in 𝓝 s, b (u t) = √3*w t (u t)) ∧ DifferentiableAt ℝ u s

def rowXI (u : ℝ → ℝ) (t : ℝ) : Sites :=
  tailSites t (u t) (u t) (hjX t (u t)) (hjY t (u t)) (hjX t (u t)) (hjY t (u t))

theorem rowXI_smooth {s : ℝ} {u : ℝ → ℝ} (h : StartXI s u) :
    DifferentiableAt ℝ (rowXI u) s := by
  obtain ⟨hl,hh,ha,hb,_,hu⟩ := h
  have r := regular (u := u) (s := s) (by linarith) (by linarith)
    (by linarith) (by linarith) hu
  exact tailSites_smooth r r r.hj.1 r.hj.2 r.hj.1 r.hj.2

def s₁₁ : ℝ := √(80-24*√3)/16

def StartXII (s : ℝ) (u : ℝ → ℝ) : Prop :=
  s = s₁₁ ∧ 0.19 < u s ∧ u s < 0.21 ∧
    (∀ᶠ t in 𝓝 s, (1-4*u t)^2+(w t (u t))^2 = t^2) ∧ DifferentiableAt ℝ u s

def rowXII (u : ℝ → ℝ) (t : ℝ) : Sites :=
  tailSites t (u t) (u t) (d t (u t) + u t) (y t (u t)) (d t (u t) + u t) (y t (u t))

theorem rowXII_smooth {s : ℝ} {u : ℝ → ℝ} (h : StartXII s u) :
    DifferentiableAt ℝ (rowXII u) s := by
  obtain ⟨rfl,ha,hb,_,hu⟩ := h
  have hs : 0.385 < s₁₁ ∧ s₁₁ < 0.389 := by
    have hp : 0 ≤ 80-24*√3 := by linarith [sqrt_three.2]
    unfold s₁₁
    constructor <;> nlinarith only [sqrt_three.1,sqrt_three.2,sq_sqrt hp, sqrt_nonneg (80-24*√3)]
  have r := regular (u := u) hs.1 hs.2 (by linarith) (by linarith) hu
  exact tailSites_smooth r r (r.dd.fun_add hu) r.dy (r.dd.fun_add hu) r.dy

end Separation.Square.Twelve.Tail

