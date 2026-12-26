import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Window bounds and the separation of the two peaks in TwoPeaks §3. -/

noncomputable section
namespace Separation.Square.InfiniteJumps.Peaks

def s : ℝ := Real.sqrt 3
def z : ℝ := (9 + s) / 39
def θ : ℝ := 13*s/4
def e : ℝ := 4*z - 1
def L : ℝ := 1 - 3*z
def K : ℝ := 4*s + 3
def r₁ : ℝ := (9-s)/2
def r₄ : ℝ := 4*K
def μ₁ : ℝ := (95*s-75)/8
def μ₄ : ℝ := 27 - 19*s/2

lemma sq : s^2 = 3 := Real.sq_sqrt (by norm_num)

lemma s_range : 173205080/100000000 < s ∧ s < 173205081/100000000 := by
  have h : 0 ≤ s := Real.sqrt_nonneg _
  constructor <;> nlinarith [sq]

lemma z_range : 27518078/100000000 < z ∧ z < 27518080/100000000 := by
  unfold z
  constructor <;> linarith [s_range.1, s_range.2]

lemma θ_pos : 0 < θ := by unfold θ; linarith [s_range.1]
lemma e_pos : 0 < e := by unfold e; linarith [z_range.1]
lemma L_pos : 0 < L := by unfold L; linarith [z_range.2]
lemma K_large : 9 < K := by unfold K; linarith [s_range.1]
lemma K_pos : 0 < K := by linarith [K_large]

lemma identity_θ : θ = 39 / (4*s) := by
  have hs : 0 < s := by linarith [s_range.1]
  rw [eq_div_iff (by positivity : 4*s ≠ 0)]
  unfold θ
  linarith [sq]

lemma zr₁ : z*r₁ = 1 := by unfold z r₁; linarith [sq]
lemma eK : e*K = 1 := by unfold e z K; linarith [sq]
lemma er₄ : e*r₄ = 4 := by unfold r₄; linarith [eK]
lemma zr₄ : z*r₄ = K + 1 := by unfold z r₄ K; linarith [sq]
lemma Lr₄ : 3 + L*r₄ = K := by unfold L r₄ z K; linarith [sq]
lemma θL : θ * L = s - 3/4 := by unfold θ L z; linarith [sq]
lemma θe : θ * e = 1 - s/4 := by unfold θ e z; linarith [sq]

def lineOne (r : ℝ) := θ * ((1-z)*r) - r
def lineThree (r : ℝ) := θ * (2+L*r) - r
def boundFour (r : ℝ) := lineThree r - θ/4 * (4-e*r) * (L*r-1)

lemma lineOne_r₁ : lineOne r₁ = μ₁ := by
  unfold lineOne
  rw [sub_mul, one_mul, zr₁]
  unfold θ r₁ μ₁
  linarith [sq]

lemma lineThree_r₁ : lineThree r₁ = μ₁ := by
  rw [← lineOne_r₁]
  unfold lineThree lineOne L
  rw [sub_mul, one_mul, mul_assoc, zr₁, sub_mul, one_mul, zr₁]
  ring

lemma lineThree_r₄ : lineThree r₄ = μ₄ := by
  unfold lineThree
  rw [show 2 + L*r₄ = K - 1 by linarith [Lr₄]]
  unfold θ K r₄ μ₄ K
  linarith [sq]

lemma μ₄_range : 1054/100 < μ₄ ∧ μ₄ < 1055/100 := by
  unfold μ₄
  constructor <;> linarith [s_range.1, s_range.2]

lemma μ₁_range : 1119/100 < μ₁ ∧ μ₁ < 1120/100 := by
  unfold μ₁
  constructor <;> linarith [s_range.1, s_range.2]

lemma peak_gap : μ₄ < μ₁ := by linarith [μ₄_range.2, μ₁_range.1]

lemma lineThree_anti : StrictAnti lineThree := by
  intro a b hab
  have h : θ*L < 1 := by linarith [θL,s_range.2]
  unfold lineThree
  linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hab)]

lemma lineOne_mono : StrictMono lineOne := by
  intro a b hab
  have h : 1 < θ*(1-z) := by unfold θ z; linarith [s_range.1, sq]
  unfold lineOne
  linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hab)]

lemma upper_peak {μ r : ℝ} (a : μ ≤ lineOne r) (b : μ ≤ lineThree r) : μ ≤ μ₁ := by
  rcases le_total r r₁ with h|h
  · exact a.trans ((lineOne_mono.monotone h).trans_eq lineOne_r₁)
  · exact b.trans ((lineThree_anti.antitone h).trans_eq lineThree_r₁)

/-- The improved upper bound is strictly below the second peak throughout
the half-open interval.  Factoring at r₄ dispenses with a convexity argument. -/
lemma valley {r : ℝ} (ha : 13/2 ≤ r) (hb : r < r₄) : boundFour r < μ₄ := by
  have h₁ : 133/1000 < L*r-1 := by
    have h := mul_le_mul_of_nonneg_left ha L_pos.le
    unfold L at *
    linarith [z_range.2]
  have h₂ : 566/1000 < θ*e := by linarith [θe,s_range.2]
  have h₃ : 0 < θ*L - 1 + θ*e/4*(L*r-1) := by
    have := mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)
    linarith [θL,s_range.1]
  have h₄ : 4-e*r = e*(r₄-r) := by rw [mul_sub, er₄]
  rw [← lineThree_r₄]
  unfold boundFour lineThree
  rw [h₄]
  linarith [mul_pos h₃ (sub_pos.mpr hb)]

theorem alternatives {r μ : ℝ} (threshold : μ₄ ≤ μ) (three : μ ≤ lineThree r)
    (four : r ≤ r₄ → μ ≤ boundFour r) :
    r < 13/2 ∨ (r = r₄ ∧ μ = μ₄) := by
  rcases lt_or_ge r (13/2) with h|h
  · exact .inl h
  rcases lt_trichotomy r r₄ with a|a|a
  · exact ((valley h a).not_ge (threshold.trans (four a.le))).elim
  · subst r
    exact .inr ⟨rfl, le_antisymm (three.trans_eq lineThree_r₄) threshold⟩
  · exact (not_le.mpr (lineThree_anti a) ((lineThree_r₄.le.trans threshold).trans three)).elim

open MeasureTheory Filter

def loss (U d : ℝ) : ℝ := U*d - d^2

lemma loss_nonneg {U d : ℝ} (hd : 0 ≤ d) (hu : d ≤ U) : 0 ≤ loss U d := by
  unfold loss
  nlinarith

lemma four_numbers {U a d₀ d₁ d₂ d₃ : ℝ} (ha : 0 ≤ a)
    (h₀ : 0 ≤ d₀ ∧ d₀ ≤ U) (h₁ : 0 ≤ d₁ ∧ d₁ ≤ U)
    (h₂ : 0 ≤ d₂ ∧ d₂ ≤ U) (h₃ : 0 ≤ d₃ ∧ d₃ ≤ U)
    (hs : a ≤ d₀+d₁+d₂+d₃) :
    a * U ≤ loss (U+a) d₀ + loss (U+a) d₁ + loss (U+a) d₂ + loss (U+a) d₃ := by
  rcases le_total (d₀+d₁+d₂+d₃) U with hl|hl
  · have hh := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl)
    unfold loss
    nlinarith [mul_nonneg h₀.1 h₁.1, mul_nonneg h₀.1 h₂.1, mul_nonneg h₀.1 h₃.1,
      mul_nonneg h₁.1 h₂.1, mul_nonneg h₁.1 h₃.1, mul_nonneg h₂.1 h₃.1]
  · have h := mul_le_mul_of_nonneg_left hl ha
    have f₀ := loss_nonneg h₀.1 h₀.2
    have f₁ := loss_nonneg h₁.1 h₁.2
    have f₂ := loss_nonneg h₂.1 h₂.2
    have f₃ := loss_nonneg h₃.1 h₃.2
    unfold loss at *
    linarith

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {D : α → ℝ} {H r : ℝ}

/-- The two integrals of D = 1 + d, where d is the centered window mass. -/
structure Moments (ν : Measure α) (D : α → ℝ) (H : ℝ) : Prop where
  int : Integrable D ν
  sqInt : Integrable (fun x => D x ^ 2) ν
  mean : ∫ x, D x ∂ν = 1
  moment : ∫ x, D x ^ 2 ∂ν = H + 1

theorem Moments.transport {S : α → α} (m : Moments ν D H)
    (hp : MeasurePreserving S ν ν) (he : MeasurableEmbedding S) :
    Moments ν (D ∘ S) H where
  int := hp.integrable_comp_of_integrable m.int
  sqInt := hp.integrable_comp_of_integrable m.sqInt
  mean := (hp.integral_comp he D).trans m.mean
  moment := (hp.integral_comp he (fun x => D x ^ 2)).trans m.moment

lemma Moments.intLoss (m : Moments ν D H) (U : ℝ) :
    Integrable (fun x => loss U (D x)) ν :=
  (m.int.const_mul U).sub m.sqInt

lemma Moments.lossValue (m : Moments ν D H) (U : ℝ) :
    ∫ x, loss U (D x) ∂ν = U - (H+1) := by
  unfold loss
  rw [integral_sub (m.int.const_mul U) m.sqInt, integral_const_mul, m.mean, m.moment, mul_one]

lemma Moments.upper {U : ℝ} (m : Moments ν D H)
    (h : ∀ᵐ x ∂ν, 0 ≤ D x ∧ D x ≤ U) : H+1 ≤ U := by
  have hl : (0 : ℝ) ≤ ∫ x, loss U (D x) ∂ν :=
    integral_nonneg_of_ae (h.mono fun _ hx => loss_nonneg hx.1 hx.2)
  rw [m.lossValue] at hl
  exact sub_nonneg.mp hl

lemma Moments.binary {U : ℝ} (m : Moments ν D H)
    (h : ∀ᵐ x ∂ν, 0 ≤ D x ∧ D x ≤ U) (ht : H+1 = U) :
    ∀ᵐ x ∂ν, D x = 0 ∨ D x = U := by
  have hh : (fun x => loss U (D x)) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (h.mono fun _ hx => loss_nonneg hx.1 hx.2)
      (m.intLoss U)).mp (by rw [m.lossValue,ht,sub_self])
  filter_upwards [hh] with x hx
  change loss U (D x) = 0 at hx
  have hu : D x * (D x - U) = 0 := by unfold loss at hx; linarith
  exact (mul_eq_zero.mp hu).imp_right sub_eq_zero.mp

lemma four_average [IsProbabilityMeasure ν] {U a : ℝ} {D₀ D₁ D₂ D₃ : α → ℝ}
    (h₀ : Moments ν D₀ H) (h₁ : Moments ν D₁ H)
    (h₂ : Moments ν D₂ H) (h₃ : Moments ν D₃ H)
    (ha : 0 ≤ a)
    (b₀ : ∀ᵐ x ∂ν, 0 ≤ D₀ x ∧ D₀ x ≤ U) (b₁ : ∀ᵐ x ∂ν, 0 ≤ D₁ x ∧ D₁ x ≤ U)
    (b₂ : ∀ᵐ x ∂ν, 0 ≤ D₂ x ∧ D₂ x ≤ U) (b₃ : ∀ᵐ x ∂ν, 0 ≤ D₃ x ∧ D₃ x ≤ U)
    (cov : ∀ᵐ x ∂ν, a ≤ D₀ x+D₁ x+D₂ x+D₃ x) :
    a * (U-4) ≤ 4 * (U-(H+1)) := by
  have i₀ := h₀.intLoss (U+a)
  have i₁ := h₁.intLoss (U+a)
  have i₂ := h₂.intLoss (U+a)
  have i₃ := h₃.intLoss (U+a)
  have h := integral_mono_ae (integrable_const (μ := ν) (a*U))
    (((i₀.add i₁).add i₂).add i₃) (by
      filter_upwards [b₀,b₁,b₂,b₃,cov] with x x₀ x₁ x₂ x₃ hx
      exact four_numbers ha x₀ x₁ x₂ x₃ hx)
  simp only [Pi.add_apply] at h
  have j₁ : Integrable (fun x => loss (U+a) (D₀ x) + loss (U+a) (D₁ x)) ν :=
    i₀.add i₁
  have j₂ : Integrable (fun x =>
      loss (U+a) (D₀ x) + loss (U+a) (D₁ x) + loss (U+a) (D₂ x)) ν := j₁.add i₂
  rw [integral_add j₂ i₃, integral_add j₁ i₂,
      integral_add i₀ i₁, h₀.lossValue, h₁.lossValue, h₂.lossValue, h₃.lossValue,
      integral_const] at h
  simp [Measure.real] at h
  linarith

variable {S : α → α}

/-- S translates the start by one window length. Three successive windows
are disjoint and four cover the circle. -/
structure Windows (ν : Measure α) (S : α → α) (D : α → ℝ) (r H : ℝ) : Prop where
  pres : MeasurePreserving S ν ν
  emb : MeasurableEmbedding S
  moments : Moments ν D H
  single : ∀ᵐ x ∂ν, 0 ≤ D x ∧ D x ≤ 1 + (1-z)*r
  three : ∀ᵐ x ∂ν, D x + D (S x) + D (S (S x)) ≤ 3 + L*r
  cover : ∀ᵐ x ∂ν, 4-e*r ≤ D x + D (S x) + D (S (S x)) + D (S (S (S x)))

lemma Windows.short (w : Windows ν S D r H) :
    ∀ᵐ x ∂ν, 0 ≤ D x ∧ D x ≤ 3 + L*r := by
  have hb := w.pres.quasiMeasurePreserving.ae w.single
  have hc := w.pres.quasiMeasurePreserving.ae hb
  filter_upwards [w.single,hb,hc,w.three] with x a b c d
  exact ⟨a.1, by linarith [b.1,c.1]⟩

theorem Windows.one (w : Windows ν S D r H) : θ*H - r ≤ lineOne r := by
  have ha := w.moments.upper w.single
  unfold lineOne
  exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith) θ_pos.le) le_rfl

theorem Windows.triple (w : Windows ν S D r H) : θ*H - r ≤ lineThree r := by
  have ha := w.moments.upper w.short
  unfold lineThree
  exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith) θ_pos.le) le_rfl

theorem Windows.bound (w : Windows ν S D r H) : θ*H - r ≤ μ₁ :=
  upper_peak w.one w.triple

theorem Windows.quadruple [IsProbabilityMeasure ν] (w : Windows ν S D r H)
    (hr : r ≤ r₄) : θ*H - r ≤ boundFour r := by
  have m₁ := w.moments.transport w.pres w.emb
  have m₂ := m₁.transport w.pres w.emb
  have m₃ := m₂.transport w.pres w.emb
  have b₁ := w.pres.quasiMeasurePreserving.ae w.short
  have b₂ := w.pres.quasiMeasurePreserving.ae b₁
  have b₃ := w.pres.quasiMeasurePreserving.ae b₂
  have h : 0 ≤ 4-e*r := by linarith [mul_le_mul_of_nonneg_left hr e_pos.le, er₄]
  have ha := four_average w.moments m₁ m₂ m₃ h w.short b₁ b₂ b₃ w.cover
  unfold boundFour lineThree
  linarith [mul_le_mul_of_nonneg_left ha θ_pos.le]

/-- At the high-mass peak the original uncentered window masses take
just K and 2K. -/
theorem Windows.split [IsProbabilityMeasure ν] (w : Windows ν S D r H)
    (ht : μ₄ ≤ θ*H - r) :
    r < 13/2 ∨ (r = r₄ ∧ θ*H - r = μ₄ ∧
      ∀ᵐ x ∂ν, D x - 1 + z*r = K ∨ D x - 1 + z*r = 2*K) := by
  rcases alternatives ht w.triple w.quadruple with h|⟨h,he⟩
  · exact .inl h
  subst r
  have h₁ : H+1 = 3 + L*r₄ := by
    have h₂ := lineThree_r₄
    unfold lineThree at h₂
    have h₃ : θ*H = θ*(2 + L*r₄) := by linarith
    linarith [mul_left_cancel₀ θ_pos.ne' h₃]
  refine .inr ⟨rfl,he,?_⟩
  filter_upwards [w.moments.binary w.short h₁] with x hx
  rcases hx with a|a
  · exact .inl (by linarith [zr₄])
  · exact .inr (by linarith [zr₄,Lr₄])

/-- Last numerical estimate in PeakSeparation §4. -/
theorem contraction : 1 < θ*(1-4*e)/2 := by
  unfold θ e z
  linarith [s_range.1,sq]

theorem no_diffuse_error {β γ P : ℝ} (hg : 0 ≤ γ) (hp : 0 ≤ P)
    (hb : β = γ + 2*θ*K*P) (hw : e*(1-4*e)*β ≤ 4*P) :
    β = 0 ∧ γ = 0 ∧ P = 0 := by
  have hpos : 0 < 2*θ*K := by have := θ_pos; have := K_pos; positivity
  have hn : 0 ≤ β := by rw [hb]; exact add_nonneg hg (mul_nonneg hpos.le hp)
  have hz : β = 0 := by
    by_contra h
    have h₁ := mul_lt_mul_of_pos_right contraction (lt_of_le_of_ne hn (Ne.symm h))
    have h₂ := mul_le_mul_of_nonneg_left hw K_pos.le
    have h₃ : (1-4*e)*β ≤ 4*K*P := by
      rw [show K*(e*(1-4*e)*β) = (1-4*e)*β by
        rw [← mul_assoc, ← mul_assoc, mul_comm K e, eK, one_mul]] at h₂
      linarith
    linarith [mul_le_mul_of_nonneg_left h₃ θ_pos.le]
  have hP : P = 0 := by
    by_contra h
    linarith [mul_pos hpos (lt_of_le_of_ne hp (Ne.symm h))]
  exact ⟨hz,by simpa [hz,hP] using hb.symm,hP⟩

/-- The lifted cumulative distribution and the potential on a probability
space.  For the application π is projection onto the unit circle. -/
structure Profile (ν : Measure α) (S : α → α) (π : ℝ → α) (g : α → ℝ)
    (F : ℝ → ℝ) (r : ℝ) : Prop where
  pres : MeasurePreserving S ν ν
  emb : MeasurableEmbedding S
  onto : Function.Surjective π
  shift : ∀ x, S (π x) = π (x+z)
  lift : ∀ x, g (π x) = F x - r*x
  mono : Monotone F
  step : ∀ x, F (x+1) = F x + r
  int : Integrable g ν
  horizontal : ∀ᵐ x ∂ν, -1 ≤ g (S x) - g x

variable {π : ℝ → α} {g : α → ℝ} {F : ℝ → ℝ}

def window (S : α → α) (g : α → ℝ) (x : α) := 1 + (g (S x) - g x)
def energy (ν : Measure α) (S : α → α) (g : α → ℝ) :=
  ∫ x, (g (S x) - g x)^2 ∂ν

theorem Profile.increment (h : Profile ν S π g F r) (x : ℝ) :
    window S g (π x) = 1 + (F (x+z) - F x) - z*r := by
  unfold window
  rw [h.shift,h.lift,h.lift]
  ring

theorem Profile.single (h : Profile ν S π g F r) :
    ∀ᵐ x ∂ν, 0 ≤ window S g x ∧ window S g x ≤ 1 + (1-z)*r := by
  filter_upwards [h.horizontal] with x hx
  constructor
  · unfold window; linarith
  obtain ⟨a,rfl⟩ := h.onto x
  rw [h.increment]
  linarith [h.step a,h.mono (show a+z ≤ a+1 by linarith [z_range.2])]

theorem Profile.three (h : Profile ν S π g F r) (x : α) :
    window S g x + window S g (S x) + window S g (S (S x)) ≤ 3+L*r := by
  obtain ⟨a,rfl⟩ := h.onto x
  simp only [h.shift,h.increment,L]
  linarith [h.step a,h.mono (show a+z+z+z ≤ a+1 by linarith [z_range.2])]

theorem Profile.four (h : Profile ν S π g F r) (x : α) :
    4-e*r ≤ window S g x + window S g (S x) + window S g (S (S x)) +
      window S g (S (S (S x))) := by
  obtain ⟨a,rfl⟩ := h.onto x
  simp only [h.shift,h.increment,e]
  linarith [h.step a,h.mono (show a+1 ≤ a+z+z+z+z by linarith [z_range.1])]

theorem Profile.windows [IsProbabilityMeasure ν] (h : Profile ν S π g F r) :
    Windows ν S (window S g) r (energy ν S g) := by
  have ig : Integrable (fun x => g (S x)) ν :=
    h.pres.integrable_comp_of_integrable h.int
  have idif : Integrable (fun x => g (S x) - g x) ν := ig.sub h.int
  have ii : Integrable (window S g) ν := (integrable_const (1:ℝ)).add idif
  have im : ∫ x, window S g x ∂ν = 1 := by
    unfold window
    rw [integral_add (integrable_const _) idif, integral_sub ig h.int,
      h.pres.integral_comp h.emb g, integral_const, measureReal_univ_eq_one]
    simp
  have i₂ : Integrable (fun x => window S g x ^ 2) ν := by
    apply (integrable_const ((1+(1-z)*r)^2)).mono' (ii.aestronglyMeasurable.pow 2)
    filter_upwards [h.single] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hx.1 hx.2 2
  refine ⟨h.pres,h.emb,⟨ii,i₂,im,?_⟩,h.single,.of_forall h.three,.of_forall h.four⟩
  have hj : Integrable (fun x => window S g x ^ 2 - 2 * window S g x) ν :=
    i₂.sub (ii.const_mul 2)
  have hh : energy ν S g =
      ∫ x, (window S g x ^ 2 - 2 * window S g x) + 1 ∂ν := by
    unfold energy
    apply integral_congr_ae
    exact .of_forall fun x => by unfold window; ring
  rw [hh, integral_add hj (integrable_const _), integral_sub i₂ (ii.const_mul 2),
    integral_const_mul, im, integral_const, measureReal_univ_eq_one, one_smul]
  ring

end Separation.Square.InfiniteJumps.Peaks
