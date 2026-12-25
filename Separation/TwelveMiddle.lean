import Separation.TwelveLift

/-!
# The twelve-site square charts at the first six transitions

The labels in each group of three are the corner, the moving point and the
boundary point in counterclockwise order. Circle intersections are in global
coordinates. The sign conditions on an implicit scalar derivative are inputs
from the interval certificates for the two releases at the fifth transition.
-/

noncomputable section
namespace Separation.Square.Twelve.Middle
open Real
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

def affine (P V : ℝ → Sites) (z : ℝ × ℝ) : Sites := P z.1 + z.2 • V z.1

private theorem makeRoot {s c : ℝ} {f : ℝ → ℝ} {P V : ℝ → Sites}
    (hz : f s = 0) (hc : 0 < c) (hd : HasDerivAt f c s)
    (hp : DifferentiableAt ℝ P s) (hv : DifferentiableAt ℝ V s)
    (hn : V s ≠ 0) : RootData s f c (affine P V) V := by
  refine ⟨hz,hc,hd,?_,?_,hv.continuousAt,hn⟩
  · have hS : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.2) (s,0) := differentiableAt_snd
    have hV : DifferentiableAt ℝ (fun z : ℝ × ℝ => V z.1) (s,0) :=
      hv.comp (s,(0:ℝ)) differentiableAt_fst
    exact (hp.comp (s,(0:ℝ)) differentiableAt_fst).add (hS.fun_smul hV)
  · intro t u
    simp [affine]

/-- Four lifted trisectors, with one common orientation. -/
def baseII (t : ℝ) : Sites :=
  let a := (1-t)/2
  ![pt 0 0, pt a 0, pt (1-t) 0, pt 1 0, pt 1 a, pt 1 (1-t),
    pt 1 1, pt (1-a) 1, pt t 1, pt 0 1, pt 0 (1-a), pt 0 t]

def velII (_ : ℝ) : Sites :=
  ![0, pt 0 1, 0, 0, pt (-1) 0, 0, 0, pt 0 (-1), 0, 0, pt 1 0, 0]

def fII (t : ℝ) : ℝ := t^2 - ((1-t)/2)^2
def YII := affine baseII velII
def rowII : ℝ → Sites := lifted fII YII

theorem rootII : RootData (1/3) fII 1 YII velII := by
  refine makeRoot (P := baseII) (by norm_num [fII]) one_pos ?_ ?_
    (differentiableAt_const _) ?_
  · have h := hasDerivAt_id' (1/3 : ℝ)
    convert (h.fun_pow 2).fun_sub (((h.const_sub 1).div_const 2).fun_pow 2) using 1
    norm_num
  · unfold baseII
    dsimp only
    fun_prop (disch := norm_num)
  · intro he
    have h : (1:ℝ) = 0 := congrArg (fun X : Sites => X 1 1) he
    exact one_ne_zero h

/-- b₀ = a and b₂ = b. The other two offsets are p and u. Points
4 and 10 have coordinates (c,d) and the midpoint of labels 8 and 11. -/
def board (a b p u c d : ℝ) : Sites :=
  ![pt 0 0, pt ((1-a)/2) (p/2), pt (1-a) 0,
    pt 1 0, pt c d, pt 1 (1-u),
    pt 1 1, pt ((1+b)/2) (1-u/2), pt b 1,
    pt 0 1, pt (b/2) ((1+p)/2), pt 0 p]

private theorem board_smooth {a b p u c d : ℝ → ℝ} {s : ℝ}
    (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s)
    (hp : DifferentiableAt ℝ p s) (hu : DifferentiableAt ℝ u s)
    (hc : DifferentiableAt ℝ c s) (hd : DifferentiableAt ℝ d s) :
    DifferentiableAt ℝ (fun t => board (a t) (b t) (p t) (u t) (c t) (d t)) s := by
  unfold board
  fun_prop (disch := norm_num)

def phi (t a : ℝ) := √(4*t^2-(1-a)^2)
def p (t : ℝ) := phi t t
def q (t : ℝ) := phi t (p t)
def u (t : ℝ) := phi t (q t)

private theorem phi_smooth {s : ℝ} {a : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a s) (h : 0 < 4*s^2-(1-a s)^2) :
    DifferentiableAt ℝ (fun t => phi t (a t)) s := by
  unfold phi
  fun_prop (disch := exact h.ne')

private lemma p_deriv {s : ℝ} (h : 0 < 4*s^2-(1-s)^2) :
    HasDerivAt p ((3*s+1)/p s) s := by
  have hi := hasDerivAt_id' s
  have H := (((hi.fun_pow 2).const_mul 4).fun_sub
    ((hi.const_sub 1).fun_pow 2)).sqrt h.ne'
  convert H using 1
  unfold p phi
  ring

def s₂ : ℝ := 1/(1+√3)
def baseIII (t : ℝ) : Sites := board t t (p t) (p t) (1-t/2) ((1-p t)/2)
def diagonal (a b : ℝ) : ℝ := √(a^2+b^2)
def velIII (t : ℝ) : Sites :=
  let h := 1-p t
  let d := diagonal t h
  ![0,0,0,0,pt (-h/d) (t/d),0,0,0,0,0,pt (h/d) (-t/d),0]
def fIII (t : ℝ) : ℝ := (3*t^2-(1-p t)^2)/4
def YIII := affine baseIII velIII
def rowIII : ℝ → Sites := lifted fIII YIII
def rowVII := rowIII

private lemma regularIII {s : ℝ} (hs : 0 < s) (hp : DifferentiableAt ℝ p s) :
    DifferentiableAt ℝ baseIII s ∧ DifferentiableAt ℝ velIII s ∧ velIII s ≠ 0 := by
  have h : 0 < s^2+(1-p s)^2 := by positivity
  have hd := Real.sqrt_pos.mpr h
  refine ⟨?_,?_,?_⟩
  · unfold baseIII
    apply board_smooth <;> fun_prop (disch := norm_num)
  · unfold velIII diagonal
    dsimp only
    fun_prop (disch := first | exact h.ne' | exact hd.ne')
  · intro he
    have hm : s / diagonal s (1-p s) = 0 := congrArg (fun X : Sites => X 4 1) he
    exact (div_pos hs hd).ne' hm

theorem rootIII : RootData s₂ fIII (1+1/(2*s₂)) YIII velIII := by
  have hs : 0 < s₂ := by unfold s₂; positivity
  have ha : (1-s₂)^2 = 3*s₂^2 := by
    have h : s₂ * (1+√3) = 1 := (div_mul_cancel₀ _ (by positivity : 1+√(3:ℝ) ≠ 0))
    rw [show 1-s₂ = s₂*√3 by linarith, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have he : 4*s₂^2-(1-s₂)^2 = s₂^2 := by rw [ha]; ring
  have hp : p s₂ = s₂ := by unfold p phi; rw [he, Real.sqrt_sq hs.le]
  have pd := p_deriv (s := s₂) (by rw [he]; positivity)
  obtain ⟨hB,hV,hN⟩ := regularIII hs pd.differentiableAt
  refine makeRoot ?_ (by positivity) ?_ hB hV hN
  · unfold fIII
    rw [hp,ha]
    ring
  · have H := ((((hasDerivAt_id' s₂).fun_pow 2).const_mul 3).fun_sub
      ((pd.const_sub 1).fun_pow 2)).div_const 4
    convert H using 1
    rw [hp]
    field_simp
    ring

private theorem step_bounds {s x a b c d l h : ℝ}
    (hs : a < s ∧ s < b) (hx : c < x ∧ x < d)
    (ha : 0 < a) (hd : d < 1) (hl : 0 < l) (hh : 0 < h)
    (hl' : l^2 < 4*a^2-(1-c)^2) (hh' : 4*b^2-(1-d)^2 < h^2) :
    l < phi s x ∧ phi s x < h := by
  have ha' := sq_lt_sq₀ ha.le (ha.trans hs.1).le |>.mpr hs.1
  have hb' := sq_lt_sq₀ (ha.trans hs.1).le ((ha.trans hs.1).trans hs.2).le |>.mpr hs.2
  have hc' : (1-x)^2 < (1-c)^2 := by
    apply (sq_lt_sq₀ (by linarith [hx.2]) (by linarith [hx.1,hx.2])).mpr
    linarith [hx.1]
  have hd' : (1-d)^2 < (1-x)^2 := by
    apply (sq_lt_sq₀ (by linarith) (by linarith [hx.2])).mpr
    linarith [hx.2]
  unfold phi
  exact ⟨(Real.lt_sqrt hl.le).mpr (by linarith), (Real.sqrt_lt' hh).mpr (by linarith)⟩

private theorem bridge_bounds {s : ℝ} (hs : 0.373408 < s ∧ s < 0.373620) :
    (0.40634 < p s ∧ p s < 0.40746) ∧
    (0.45309 < q s ∧ q s < 0.45527) ∧
    (0.5085 < u s ∧ u s < 0.5116) := by
  have hp : 0.40634 < p s ∧ p s < 0.40746 := by
    apply step_bounds hs hs <;> norm_num
  have hq : 0.45309 < q s ∧ q s < 0.45527 := by
    apply step_bounds hs hp <;> norm_num
  exact ⟨hp,hq,by apply step_bounds hs hq <;> norm_num⟩

private theorem phi_pos {s x : ℝ} (h : 0 < phi s x) :
    0 < 4*s^2-(1-x)^2 := Real.sqrt_pos.mp h

private theorem iter_smooth {s : ℝ} (hp : 0 < p s) (hq : 0 < q s) (hu : 0 < u s) :
    DifferentiableAt ℝ p s ∧ DifferentiableAt ℝ q s ∧ DifferentiableAt ℝ u s := by
  have h1 : DifferentiableAt ℝ p s := (p_deriv (phi_pos hp)).differentiableAt
  have h2 : DifferentiableAt ℝ q s := phi_smooth h1 (phi_pos hq)
  exact ⟨h1,h2,phi_smooth h2 (phi_pos hu)⟩

/-- The fourth branch has three successive midpoint contacts and
one two-circle intersection, at label 4. -/
def rowIV (t : ℝ) : Sites :=
  let v := 1-u t
  let l := √(t^2/(t^2+v^2)-1/4)
  board t (q t) (p t) (u t) (1-t/2-v*l) (v/2+t*l)

theorem smoothIV {s : ℝ} (hs : 0.37288 < s ∧ s < 0.37290) :
    DifferentiableAt ℝ rowIV s := by
  have hp : 0.4035 < p s ∧ p s < 0.4038 := by
    apply step_bounds hs hs <;> norm_num
  have hq : 0.4475 < q s ∧ q s < 0.4482 := by
    apply step_bounds hs hp <;> norm_num
  have hu : 0.5008 < u s ∧ u s < 0.502 := by
    apply step_bounds hs hq <;> norm_num
  obtain ⟨dp,dq,du⟩ := iter_smooth (s := s) (by linarith [hp.1]) (by linarith [hq.1])
    (by linarith [hu.1])
  have hs' : 0 < s := by linarith [hs.1]
  have hd : 0 < s^2+(1-u s)^2 := by positivity
  have hl : 0 < s^2/(s^2+(1-u s)^2)-1/4 := by
    apply sub_pos.mpr
    rw [lt_div_iff₀ hd]
    nlinarith [hs.1,hu.1,hu.2]
  unfold rowIV
  dsimp only
  apply board_smooth <;> fun_prop (disch := first | exact hd.ne' | exact hl.ne' | norm_num)


/-- In the fifth and sixth branches the point at label 4 lies on
the left of the directed line joining labels 1 and 5. -/
def bridge (t a b : ℝ) : Sites :=
  let h := phi t a
  let k := phi t b
  let dx := (1+a)/2
  let dy := 1-k-h/2
  let z := √(t^2/(dx^2+dy^2)-1/4)
  board a b h k ((3-a)/4-dy*z) ((h/2+1-k)/2+dx*z)

def rowV (t : ℝ) : Sites := bridge t t (q t)

private lemma bridge_smooth {a b : ℝ → ℝ} {s : ℝ}
    (hs : 0.373408 < s ∧ s < 0.373620)
    (ha : a s = s) (hb : b s = q s)
    (da : DifferentiableAt ℝ a s) (db : DifferentiableAt ℝ b s) :
    DifferentiableAt ℝ (fun t => bridge t (a t) (b t)) s := by
  obtain ⟨hp,_,hu⟩ := bridge_bounds hs
  have dh := phi_smooth da (by rw [ha]; exact phi_pos (by change 0 < p s; linarith [hp.1]))
  have dk := phi_smooth db (by rw [hb]; exact phi_pos (by change 0 < u s; linarith [hu.1]))
  let x := fun t => (1+a t)/2
  let y := fun t => 1-phi t (b t)-phi t (a t)/2
  have dx : DifferentiableAt ℝ x s := by unfold x; fun_prop
  have dy : DifferentiableAt ℝ y s := by unfold y; fun_prop
  have hx : 0 < x s ∧ x s < 0.687 := by
    unfold x
    rw [ha]
    constructor <;> linarith [hs.1,hs.2]
  have hy : 0 < y s ∧ y s < 0.289 := by
    unfold y
    rw [ha,hb]
    change 0 < 1-u s-p s/2 ∧ 1-u s-p s/2 < 0.289
    constructor <;> linarith [hu.1,hu.2,hp.1,hp.2]
  have hn : 0 < (x s)^2+(y s)^2 := by have := hx.1; positivity
  have hz : 0 < s^2/((x s)^2+(y s)^2)-1/4 := by
    apply sub_pos.mpr
    rw [lt_div_iff₀ hn]
    nlinarith [hs.1,hx.1,hx.2,hy.1,hy.2]
  let z := fun t => √(t^2/((x t)^2+(y t)^2)-1/4)
  have dz : DifferentiableAt ℝ z s := by
    unfold z
    fun_prop (disch := first | exact hn.ne' | exact hz.ne')
  change DifferentiableAt ℝ (fun t => board (a t) (b t) (phi t (a t)) (phi t (b t))
    ((3-a t)/4-y t*z t) ((phi t (a t)/2+1-phi t (b t))/2+x t*z t)) s
  apply board_smooth <;> fun_prop (disch := norm_num)

theorem smoothV {s : ℝ} (hs : 0.373408 < s ∧ s < 0.373409) :
    DifferentiableAt ℝ rowV s := by
  have h : 0.373408 < s ∧ s < 0.373620 := ⟨hs.1,by linarith [hs.2]⟩
  obtain ⟨hp,hq,hu⟩ := bridge_bounds h
  have ds := iter_smooth (s := s) (by linarith [hp.1]) (by linarith [hq.1]) (by linarith [hu.1])
  exact bridge_smooth (a := id) (b := q) h rfl rfl differentiableAt_id ds.2.1

theorem smoothVII {s : ℝ} (hs : 0.373619 < s ∧ s < 0.373620) :
    DifferentiableAt ℝ rowVII s := by
  obtain ⟨hp,_,_⟩ := bridge_bounds (s := s) ⟨by linarith [hs.1],hs.2⟩
  have dp : DifferentiableAt ℝ p s :=
    (p_deriv (s := s) (phi_pos (by change 0 < p s; linarith [hp.1]))).differentiableAt
  obtain ⟨db,dv,_⟩ := regularIII (s := s) (by linarith [hs.1]) dp
  have hf : 0 < (3*s^2-(1-p s)^2)/4 := by nlinarith [hs.1,hp.1,hp.2]
  unfold rowVII rowIII lifted YIII affine fIII
  dsimp only
  fun_prop (disch := first | exact hf.ne' | norm_num)

/-- Releasing the corner-midpoint contact at label 10. The scalar
coordinate x is the boundary distance b₂ in the paper. -/
def baseVI (x : ℝ → ℝ) (t : ℝ) : Sites := bridge t t (x t)
def velVI (x : ℝ → ℝ) (t : ℝ) : Sites :=
  let h := 1-p t
  let d := diagonal (x t) h
  ![0,0,0,0,0,0,0,0,0,0,pt (h/d) (-x t/d),0]
def fVI (x : ℝ → ℝ) (t : ℝ) : ℝ := t^2-((x t)^2+(1-p t)^2)/4
def cVI (x : ℝ → ℝ) (s : ℝ) : ℝ :=
  2*s-(2*x s*deriv x s-2*(1-p s)*((3*s+1)/p s))/4
def YVI (x : ℝ → ℝ) := affine (baseVI x) (velVI x)
def rowVI (x : ℝ → ℝ) : ℝ → Sites := lifted (fVI x) (YVI x)

/-- The competing release at label 3. Here x is b₀. -/
def baseE (x : ℝ → ℝ) (t : ℝ) : Sites := bridge t (x t) (phi t (phi t (x t)))
def velE (_ : ℝ) : Sites := ![0,0,0,pt 0 1,0,0,0,0,0,0,0,0]
def fE (x : ℝ → ℝ) (t : ℝ) : ℝ := t^2-(x t)^2
def cE (x : ℝ → ℝ) (s : ℝ) : ℝ := 2*s-2*x s*deriv x s
def YE (x : ℝ → ℝ) := affine (baseE x) velE
def rowE (x : ℝ → ℝ) : ℝ → Sites := lifted (fE x) (YE x)

theorem rootVI {s : ℝ} {x : ℝ → ℝ} (hs : 0.373619 < s ∧ s < 0.373620)
    (hx : x s = q s) (hd : DifferentiableAt ℝ x s) (hn : deriv x s < 0) :
    RootData s (fVI x) (cVI x s) (YVI x) (velVI x) := by
  have h : 0.373408 < s ∧ s < 0.373620 := ⟨by linarith [hs.1],hs.2⟩
  obtain ⟨hp,hq,_⟩ := bridge_bounds h
  have hs' : 0 < s := by linarith [hs.1]
  have hp' : 0 < p s := by linarith [hp.1]
  have hx' : 0 < x s := by linarith [hq.1]
  have dp := p_deriv (s := s) (phi_pos hp')
  have hv : 0 < (x s)^2+(1-p s)^2 := by positivity
  have dv := Real.sqrt_pos.mpr hv
  refine makeRoot (P := baseVI x) ?_ ?_ ?_
    (bridge_smooth (a := id) (b := x) h rfl hx differentiableAt_id hd) ?_ ?_
  · have hq' : 0 < q s := by linarith [hq.1]
    unfold fVI
    rw [hx]
    have eq : (q s)^2 = 4*s^2-(1-p s)^2 := Real.sq_sqrt (phi_pos hq').le
    rw [eq]
    ring
  · unfold cVI
    have h1 : 2*x s*deriv x s < 0 := mul_neg_of_pos_of_neg (by positivity) hn
    have h2 : 0 < 1-p s := by linarith [hp.2]
    have h3 : 0 < 2*(1-p s)*((3*s+1)/p s) := by positivity
    linarith
  · have dd := ((hd.hasDerivAt.fun_pow 2).fun_add ((dp.const_sub 1).fun_pow 2)).div_const 4
    convert ((hasDerivAt_id' s).fun_pow 2).fun_sub dd using 1
    unfold cVI
    ring
  · have dh := dp.differentiableAt
    unfold velVI diagonal
    dsimp only
    fun_prop (disch := first | exact hv.ne' | exact dv.ne')
  · intro he
    have hm : -x s / diagonal (x s) (1-p s) = 0 := congrArg (fun X : Sites => X 10 1) he
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos hx') dv).ne hm

theorem rootE {s : ℝ} {x : ℝ → ℝ} (hs : 0.373619 < s ∧ s < 0.373620)
    (hx : x s = s) (hd : DifferentiableAt ℝ x s) (hn : deriv x s < 0) :
    RootData s (fE x) (cE x s) (YE x) velE := by
  have h : 0.373408 < s ∧ s < 0.373620 := ⟨by linarith [hs.1],hs.2⟩
  obtain ⟨hp,hq,_⟩ := bridge_bounds h
  have hp' : 0 < p s := by linarith [hp.1]
  have hq' : 0 < q s := by linarith [hq.1]
  have hs' : 0 < s := by linarith [hs.1]
  have db := phi_smooth hd (by rw [hx]; exact phi_pos hp')
  have db' := phi_smooth db (by rw [hx]; exact phi_pos hq')
  refine makeRoot (P := baseE x) ?_ ?_ ?_
    (bridge_smooth (a := x) (b := fun t => phi t (phi t (x t))) h hx
      (by change phi s (phi s (x s)) = phi s (phi s s); rw [hx]) hd db') (differentiableAt_const _) ?_
  · unfold fE
    rw [hx,sub_self]
  · unfold cE
    rw [hx]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg (by positivity : 0 < 2*s) hn).trans (by positivity))
  · convert ((hasDerivAt_id' s).fun_pow 2).fun_sub (hd.hasDerivAt.fun_pow 2) using 1
    unfold cE
    ring
  · intro he
    have hm : (1:ℝ) = 0 := congrArg (fun X : Sites => X 3 1) he
    exact one_ne_zero hm

end Separation.Square.Twelve.Middle
