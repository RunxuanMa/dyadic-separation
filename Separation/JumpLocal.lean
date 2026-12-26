import Separation.JumpPopulation
import Separation.JumpStagger
import Separation.JumpStaggerRigid
import Separation.JumpSize

/-! # Unboundedly many distinct losses of isolated components at one population

These events are defined without any objective. They are not a lower
bound on the number of jumps of the upper envelope.
-/
noncomputable section
namespace Separation.Square.Stagger
open Geometry Filter Topology Finset
open scoped Classical

/-- All witnesses are on the same labelled configuration space. -/
def IsolatedLoss (n : ℕ) (t : ℝ) : Prop :=
  0 < t ∧ Jump.Room n t ∧ ∃ x : Fin n → Plane, x ∈ levelAt N B t ∧
    (∀ᶠ y in 𝓝 x, y ∈ levelAt N B t → y = x) ∧ x ∉ Trace N B (t^2)

private lemma relabel {V W : Type} (e : W ≃ V) {x : V → Plane} {s r : ℝ}
    (hx : RealFeas N B s x r) : RealFeas N B s (x ∘ e) r :=
  ⟨fun i j h => hx.1 (e i) (e j) (e.injective.ne h),fun i => hx.2 (e i)⟩

private lemma transfer {V W : Type} [Fintype V] [Fintype W] (e : W ≃ V)
    {x : V → Plane} {t : ℝ} (hx : x ∈ levelAt N B t)
    (hi : ∀ᶠ y in 𝓝 x, y ∈ levelAt N B t → y = x)
    (hr : x ∉ Trace N B (t^2)) :
    ∃ z : W → Plane, z ∈ levelAt N B t ∧
      (∀ᶠ y in 𝓝 z, y ∈ levelAt N B t → y = z) ∧ z ∉ Trace N B (t^2) := by
  let f (z : W → Plane) := z ∘ e.symm
  have hf : Continuous f := continuous_pi fun a => continuous_apply (e.symm a)
  have he : f (x ∘ e) = x := by ext i; simp [f]
  refine ⟨x ∘ e,relabel e hx,?_,?_⟩
  · have ht : Tendsto f (𝓝 (x ∘ e)) (𝓝 x) := by
      have ht := hf.tendsto (x ∘ e)
      rwa [he] at ht
    filter_upwards [ht.eventually hi] with y hy
    intro hy'
    have hh := hy (relabel e.symm hy')
    funext i
    simpa [f] using congrFun hh (e i)
  intro hm
  apply hr
  have hc : IsClosed (f ⁻¹' Trace N B (t^2)) := (isClosed_trace ..).preimage hf
  have hsub : Trace (V := W) N B (t^2) ⊆ f ⁻¹' Trace N B (t^2) := by
    refine closure_minimal ?_ hc
    rintro z ⟨u,hu,hz⟩
    exact mem_trace_of_positive _ _ _ _ hu (relabel e.symm hz)
  have hz : f (x ∘ e) ∈ Trace N B (t^2) := hsub hm
  rwa [he] at hz

theorem many (r L : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ ∃ S : Finset ℝ, S.card = r ∧ ∀ t ∈ S, IsolatedLoss n t := by
  obtain ⟨n,m,k,hn,hmono,hs⟩ := populations r L
  choose d h H using fun i => shape_exists (hs i).1 (hs i).2.1 (hs i).2.2.1
  let t (i : Fin (r+1)) := 1/((m i:ℝ)+d i)
  have pos (i) : 0 < (m i:ℝ)+d i := add_pos_of_nonneg_of_pos (by positivity) (H i).dpos
  have ha : StrictAnti t := by
    intro i j hij
    apply one_div_lt_one_div_of_lt (pos i)
    have hle : (m i:ℝ)+1 ≤ m j := by exact_mod_cast hmono hij
    linarith [(H i).dlt,(H j).dpos]
  have hw (i) : ∃ x : Fin n → Plane, x ∈ levelAt N B (t i) ∧
      (∀ᶠ y in 𝓝 x, y ∈ levelAt N B (t i) → y = x) ∧ x ∉ Trace N B ((t i)^2) := by
    have hc : Fintype.card (Site (m i) (k i)) = n := by
      simpa [Site] using (hs i).2.2.2
    exact transfer (Fintype.equivFinOfCardEq hc).symm (grid_ok (H i))
      (grid_isolated (H i)).1 (grid_isolated (H i)).2
  let u (i : Fin r) := t i.succ
  have hi : Function.Injective u := (show StrictAnti u from
    fun _ _ h => ha (Fin.succ_lt_succ_iff.mpr h)).injective
  refine ⟨n,hn,univ.image u,by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin],?_⟩
  intro a hmem
  obtain ⟨i,_,rfl⟩ := mem_image.mp hmem
  obtain ⟨w,hw₀,_⟩ := hw 0
  exact ⟨one_div_pos.mpr (pos i.succ),⟨t 0,ha i.succ_pos,w,hw₀⟩,hw i.succ⟩

end Separation.Square.Stagger
