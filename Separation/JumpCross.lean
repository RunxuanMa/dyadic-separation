import Separation.JumpGlue
import Separation.RightSlope

/-! # Every maximizing tuple at a counted spacing spans opposite walls

A feasible affine continuation would provide an affine minorant for the
optimal value on both sides, excluding both kinds of downward change.
When no contact component spans opposite walls, each can be dilated
around a corner incident to all walls touched by that component.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Filter Topology Cube
open scoped RealInnerProductSpace Classical
variable {n : ℕ} {t : ℝ} {x : Fin n → Plane}

lemma pos_of_break (ht : t ∈ breaks n) : 0 < t := by
  rcases ht with h|h <;> exact h.1

lemma two_of_break (ht : t ∈ breaks n) : 2 ≤ n := by
  by_contra hn
  have he : value n = fun _ => 0 := by
    funext s
    have h0 : allPairs (Fin n) = ∅ := by
      ext ⟨i,j⟩
      simp only [allPairs,Finset.mem_offDiag,Finset.notMem_empty,iff_false]
      exact fun h => h.2.2 (Fin.ext (by omega))
    delta value
    by_cases hk : (levelAt (V := Fin n) N B s).Nonempty
    · simp [best,maximumScore,h0,score,hk.image_const]
    simp [best,maximumScore,Set.not_nonempty_iff_eq_empty.mp hk]
  exact nondiff_of_break ht (by rw [he];exact differentiableAt_const _)

theorem no_lower_line (ht : t ∈ breaks n) (p : ℝ)
    (hr : ∀ᶠ h : ℝ in 𝓝[>] 0, value n t + h*p ≤ value n (t+h))
    (hl : ∀ᶠ h : ℝ in 𝓝[>] 0, value n t - h*p ≤ value n (t-h)) : False := by
  have hn := two_of_break ht
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  rcases ht with he|he
  · have hlim : Tendsto (fun h : ℝ => value n t + h*p) (𝓝[>] 0) (𝓝 (value n t)) := by
      simpa using (h0.mul_const p).const_add (value n t)
    have hh := le_of_tendsto_of_tendsto hlim (right_limit hn he.1 he.2.1) hr
    exact he.2.2.not_ge (sub_nonpos.mpr hh)
  obtain ⟨l,hle,hri⟩ := he.2.2.2
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.neg,?_⟩
    exact hp.mono fun _ hh => neg_neg_of_pos hh
  have hlp : l ≤ p := by
    apply le_of_tendsto (hle.comp hneg)
    filter_upwards [hp,hl] with h hh hw
    rw [Function.comp_apply,quotient,div_le_iff_of_neg (neg_neg_of_pos hh),← sub_eq_add_neg]
    linarith only [hw]
  have hpr : ∀ᶠ h in 𝓝[>] (0:ℝ), p ≤ quotient n t h := by
    filter_upwards [hp,hr] with h hh hw
    exact (le_div_iff₀ hh).mpr (by linarith only [hw])
  rcases hri with h|⟨r,h,h'⟩
  · obtain ⟨_,h₁,h₂⟩ := (hpr.and (tendsto_atBot.mp h (p-1))).exists
    linarith
  exact h.not_ge (hlp.trans (ge_of_tendsto h' hpr))

private lemma no_rays (ht : t ∈ breaks n) (hx : Old (allPairs (Fin n)) N B t x)
    (v : Fin n → Plane)
    (hr : ∀ᶠ h : ℝ in 𝓝[>] 0, x + h • v ∈ levelAt N B (t+h))
    (hl : ∀ᶠ h : ℝ in 𝓝[>] 0, x + h • (-v) ∈ levelAt N B (t-h)) : False := by
  have H := zero_eligible (Fin n) (by simpa using two_of_break ht)
  have hd : LeftData (allPairs (Fin n)) N B t :=
    ⟨H.list,H.wide,pos_of_break ht,H.compact,x,hx.1⟩
  apply no_lower_line ht (gradient (allPairs (Fin n)) x v / 2)
  · filter_upwards [hr] with h hh
    have hb := Distance.support (hd.sep hx) (h • v)
    rw [shift_zero,hx.2,map_smul,smul_eq_mul,shift] at hb
    unfold value
    linarith only [hb,hd.max hh]
  filter_upwards [hl] with h hh
  have hb := Distance.support (hd.sep hx) (h • (-v))
  rw [shift_zero,hx.2,map_smul,map_neg,smul_eq_mul,shift] at hb
  unfold value
  linarith only [hb,hd.max hh]

/-- No exact two-sided feasible affine continuation through a maximizer. -/
theorem no_affine (ht : t ∈ breaks n) (hx : Old (allPairs (Fin n)) N B t x) :
    ¬ ∃ v : Fin n → Plane, ∀ᶠ h : ℝ in 𝓝 0, x + h • v ∈ levelAt N B (t+h) := by
  rintro ⟨v,hv⟩
  apply no_rays ht hx v (hv.filter_mono nhdsWithin_le_nhds)
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝 0) := by simpa using h0.neg
  simpa only [neg_smul,smul_neg,sub_eq_add_neg] using hneg.eventually hv

/-- No velocity opens each contact at unit speed while remaining tangent
to every active wall. Both signs would give feasible affine rays. -/
theorem no_velocity (ht : t ∈ breaks n) (hx : Old (allPairs (Fin n)) N B t x) :
    ¬ ∃ v : Fin n → Plane,
      (∀ i j, edge x (t^2) i j → ⟪x i-x j,v i-v j⟫ = t) ∧
      (∀ i a, x i a = 0 ∨ x i a = 1 → v i a = 0) := by
  rintro ⟨v,he,hw⟩
  have ha (e) (hh : e ∈ pairs (active x N B (t^2))) : A x e v = 2*t := by
    rw [A_apply,he _ _ ((mem_pairs _ _).mp hh)]
  have hb (w) (hh : w ∈ walls (active x N B (t^2))) : Geometry.B N w v = 0 := by
    have h := (mem_walls _ _).mp hh
    change ⟪N w.2,x w.1⟫ = B w.2 at h
    rcases w with ⟨i,a|a⟩
    · rw [lower] at h
      rw [B_apply,lower]
      exact hw i a (Or.inl h)
    rw [upper] at h
    rw [B_apply,upper,hw i a (Or.inr (neg_injective h)),neg_zero]
  have hr : Advance N B t x v := ⟨fun e h => (ha e h).ge,fun w h => (hb w h).ge⟩
  have hl : Motion N B t x (-v) := by
    constructor
    · intro e h
      rw [map_neg,ha e h]
    intro w h
    rw [map_neg,hb w h,neg_zero]
  exact no_rays ht hx v (advance_ray (pos_of_break ht) hx.1 hr)
    (left_ray (pos_of_break ht) hx.1 hl)

/-- Some connected component of the actual contact graph joins opposite
sides of the square. The quantifier is over *all* maximizing tuples. -/
theorem crosses (ht : t ∈ breaks n) (hx : Old (allPairs (Fin n)) N B t x) :
    ∃ a : Fin 2, ∃ i j, x i a = 0 ∧ x j a = 1 ∧
      Relation.ReflTransGen (edge x (t^2)) i j := by
  by_contra hex
  let L (i : Fin n) (a : Fin 2) :=
    ∃ k, x k a = 0 ∧ Relation.ReflTransGen (edge x (t^2)) k i
  let c (i : Fin n) : Plane := WithLp.toLp 2 (fun a => if L i a then (0:ℝ) else 1)
  have hc (i a) : c i a = if L i a then 0 else 1 := rfl
  have he (i j) (h : edge x (t^2) i j) : c i = c j := by
    ext a
    have hl : L i a ↔ L j a := by
      constructor
      · rintro ⟨k,hk,hu⟩
        exact ⟨k,hk,hu.tail h⟩
      rintro ⟨k,hk,hu⟩
      exact ⟨k,hk,hu.tail h.symm⟩
    simp only [hc,hl]
  let v (i : Fin n) := t⁻¹ • (x i-c i)
  apply no_velocity ht hx
  refine ⟨v,?_,?_⟩
  · intro i j h
    have hv : v i-v j = t⁻¹ • (x i-x j) := by
      unfold v
      rw [he _ _ h,← smul_sub,sub_sub_sub_cancel_right]
    rw [hv,real_inner_smul_right,real_inner_self_eq_norm_sq,h.2,sq,
      ← mul_assoc,inv_mul_cancel₀ (pos_of_break ht).ne',one_mul]
  intro i a h
  have hia : c i a = x i a := by
    rw [hc]
    rcases h with h|h
    · rw [if_pos (show L i a from ⟨i,h,.refl⟩),h]
    have hn : ¬ L i a := by
      rintro ⟨j,hj,hu⟩
      exact hex ⟨a,j,i,hj,h,hu⟩
    rw [if_neg hn,h]
  unfold v
  rw [PiLp.smul_apply,PiLp.sub_apply,hia,sub_self,smul_zero]

end Separation.Square.Jump
