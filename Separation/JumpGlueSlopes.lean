import Separation.JumpWindow
import Separation.ValuePuiseux

/-! # Downward turns of the actual optimum in the unit square

Both difference quotients use the same positive orientation on the spacing
axis. A right derivative of minus infinity counts when the value is continuous.
The finite set below requires no assumptions on an atlas.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Filter Topology Set

def quotient (n : ℕ) (t : ℝ) := fun h : ℝ => (value n (t+h) - value n t) / h

def Turn (n : ℕ) (t : ℝ) : Prop :=
  0 < t ∧ Room n t ∧ ContinuousAt (value n) t ∧
    ∃ l : ℝ, Tendsto (quotient n t) (𝓝[<] 0) (𝓝 l) ∧
      (Tendsto (quotient n t) (𝓝[>] 0) atBot ∨
        ∃ r : ℝ, r < l ∧ Tendsto (quotient n t) (𝓝[>] 0) (𝓝 r))

def breaks (n : ℕ) : Set ℝ := {t | Event n t ∨ Turn n t}

variable {n : ℕ} {t : ℝ}

lemma Event.not_continuous (he : Event n t) : ¬ ContinuousAt (value n) t := by
  intro hc
  by_cases hn : 2 ≤ n
  · have ht : Tendsto (fun h : ℝ => t+h) (𝓝[>] 0) (𝓝 t) := by
      simpa using (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).const_add t
    have eq := tendsto_nhds_unique (hc.tendsto.comp ht) (right_limit hn he.1 he.2.1)
    exact he.2.2.ne' (sub_eq_zero.mpr eq)
  have hs (K : Set (Fin n → Plane)) : maximumScore (allPairs (Fin n)) K = 0 := by
    have h0 : allPairs (Fin n) = ∅ := by
      ext ⟨i,j⟩
      simp only [allPairs,Finset.mem_offDiag,Finset.notMem_empty,iff_false]
      exact fun h => h.2.2 (Fin.ext (by omega))
    by_cases hk : K.Nonempty
    · simp [maximumScore,h0,score,hk.image_const]
    simp [maximumScore,not_nonempty_iff_eq_empty.mp hk]
  exact he.2.2.not_ge (by delta drop; delta value; simp [right,best,hs])

lemma Turn.not_differentiable (ht : Turn n t) : ¬ DifferentiableAt ℝ (value n) t := by
  rintro hd
  have hL : Tendsto (quotient n t) (𝓝[<] 0) (𝓝 (deriv (value n) t)) := by
    unfold quotient
    simpa only [div_eq_inv_mul,smul_eq_mul] using hd.hasDerivAt.tendsto_slope_zero_left
  have hR : Tendsto (quotient n t) (𝓝[>] 0) (𝓝 (deriv (value n) t)) := by
    unfold quotient
    simpa only [div_eq_inv_mul,smul_eq_mul] using hd.hasDerivAt.tendsto_slope_zero_right
  obtain ⟨l,hl,hr⟩ := ht.2.2.2
  rw [tendsto_nhds_unique hL hl] at hR
  rcases hr with h | ⟨r,h,h'⟩
  · exact (sub_one_lt l).not_ge (le_of_tendsto hR (tendsto_atBot.mp h (l-1)))
  exact h.ne (tendsto_nhds_unique h' hR)

lemma nondiff_of_break (ht : t ∈ breaks n) : ¬ DifferentiableAt ℝ (value n) t := by
  rcases ht with h|h
  · exact fun hd => h.not_continuous hd.continuousAt
  exact h.not_differentiable

theorem breaks_finite (n : ℕ) : (breaks n).Finite := by
  have h := Field.value_nash (allPairs (Fin n)) (square_compact (Fin n))
  refine (eventually_cofinite.mp h).subset ?_
  intro t ht ha
  exact nondiff_of_break ht (ha.1.differentiableAt.div_const 2)

theorem count_breaks (n : ℕ) :
    (breaks n).ncard = {t | Event n t}.ncard + {t | Turn n t}.ncard := by
  refine ncard_union_eq (s := {t | Event n t}) (t := {t | Turn n t}) ?_
    ((breaks_finite n).subset (fun _ h => Or.inl h))
    ((breaks_finite n).subset (fun _ h => Or.inr h))
  exact disjoint_left.mpr fun _ he ht => Event.not_continuous he ht.2.2.1

/-- If right difference quotients are bounded above by p, their right
limit exists either as a real number ≤ p or as minus infinity. The proof
uses only eventual constancy of each semialgebraic sublevel test. -/
lemma right_alternative (n : ℕ) (t p : ℝ)
    (h : ∀ᶠ h in 𝓝[>] (0:ℝ), quotient n t h ≤ p) :
    Tendsto (quotient n t) (𝓝[>] 0) atBot ∨
      ∃ r : ℝ, r ≤ p ∧ Tendsto (quotient n t) (𝓝[>] 0) (𝓝 r) := by
  let U : Set ℝ := {a | ∀ᶠ h in 𝓝[>] (0:ℝ), quotient n t h ≤ a}
  have hu : U.Nonempty := ⟨p,h⟩
  have test (a : ℝ) (ha : a ∉ U) : ∀ᶠ h in 𝓝[>] (0:ℝ), a < quotient n t h := by
    have hf := (Field.value_graphs (allPairs (Fin n)) (square_compact (Fin n))).1
    have hg := hf.affine t 1
    have hs := hg.along (P := fun h y => y ≤ 2 * a * h + 2 * value n t)
      (.le (.lin (Field.snd (X := ℝ) (Y := ℝ))) (((Field.Term.const (2*a)).mul (.lin (Field.fst (X := ℝ) (Y := ℝ)))).add
        (.const (2 * value n t))))
    obtain ⟨b,hb⟩ := hs.right_constant
    have he : ∀ᶠ h in 𝓝[>] (0:ℝ), (quotient n t h ≤ a) ↔ b := by
      filter_upwards [hb,self_mem_nhdsWithin] with h hh h0
      simp only [one_mul] at hh
      rw [← hh,quotient,div_le_iff₀ (show 0 < h from h0)]
      delta value
      constructor <;> intro e <;> linarith
    have hn : ¬ b := fun hb => ha (he.mono fun _ hh => hh.mpr hb)
    exact he.mono fun _ hh => lt_of_not_ge (fun hle => hn (hh.mp hle))
  by_cases hb : BddBelow U
  · right
    refine ⟨sInf U,csInf_le hb (show p ∈ U from h),tendsto_order.mpr ⟨?_,?_⟩⟩
    · exact fun a ha => test a fun hm => ha.not_ge (csInf_le hb hm)
    intro b hb'
    obtain ⟨a,ha,hab⟩ := exists_lt_of_csInf_lt hu hb'
    exact Eventually.mono ha fun _ h' => h'.trans_lt hab
  left
  apply tendsto_atBot.mpr
  intro a
  have hu' : ∃ b ∈ U, b < a := by
    by_contra! hn
    exact hb ⟨a,hn⟩
  obtain ⟨b,hh,hba⟩ := hu'
  exact Eventually.mono hh fun _ h' => h'.trans hba.le

end Separation.Square.Jump
