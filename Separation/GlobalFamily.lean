import Separation.Domination

/-! # Global orbit theorem in every dimension d ≥ 2 -/
noncomputable section
namespace Separation.Path
open Filter Topology Finset Family Family.Collapse
open scoped RealInnerProductSpace
variable {d i j : ℕ}

def Optimal (s : ℝ) (y : Tuple d) : Prop :=
  Admissible s y ∧ ∀ x, Admissible s x →
    total x ≤ total y ∧ (total x = total y ↔ Orbit x y)

lemma optimal_of_domination {s : ℝ} {y : Tuple d} (hy : Admissible s y)
    (he : ∀ x, Admissible s x → total y ≤ total x → Orbit x y) : Optimal s y := by
  have h (x : Tuple d) : Orbit x y → total x = total y := by
    rintro ⟨e,rfl⟩
    exact reindex y e
  refine ⟨hy,fun x hx => ⟨?_,fun hh => he x hx hh.ge,h x⟩⟩
  exact le_of_not_gt fun ht => ht.ne' (h x (he x hx ht.le))

theorem plateau_optimal (hd : 2 ≤ d) {s : ℝ} (hs : s ≤ 1) :
    Optimal s (base d) := optimal_of_domination (base_admissible d hs)
  (fun _ hx => (plateau hd hx.1).2)

private lemma all_filters {α : Type*} {l : Filter α} {P : α → Prop}
    (h : ∀ u : Ultrafilter α, (u : Filter α) ≤ l → ∀ᶠ a in (u : Filter α), P a) :
    ∀ᶠ a in l, P a := by
  apply (tendsto_principal (f := id) (s := {a | P a})).mp
  exact (tendsto_iff_ultrafilter _ _ _).mpr fun u hu => tendsto_principal.mpr (h u hu)

/-- Distant competitors would accumulate at an unrestricted maximum.
A single permutation then puts the converging competitors in the region
covered by local_domination. -/
theorem radical_optimal (hd : 2 ≤ d) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Optimal (1+h) (candidate d h) := by
  suffices ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x, Admissible (1+h) x →
      total (candidate d h) ≤ total x → Orbit x (candidate d h) from
    ((candidate_feasible hd).and this).mono fun _ h => optimal_of_domination h.1 h.2
  apply all_filters
  intro u hu
  by_contra he
  have bad := Ultrafilter.eventually_not.mpr he
  push_neg at bad
  obtain ⟨y,hy⟩ := selectEventually bad
  have hc : IsCompact {x : Tuple d | InPoly x} := isCompact_pi_infinite
    (s := fun _ : Site d => poly d) (fun _ => compactPoly d)
  obtain ⟨x,hx,hl⟩ := compactLimit hc (y := y) (hy.mono fun _ h => h.1.1)
  have h0 : total (base d) ≤ total x := le_of_tendsto_of_tendsto
    (((total_continuous d).tendsto _).comp ((candidate_limit d).mono_left hu))
    (((total_continuous d).tendsto _).comp hl) (hy.mono fun _ h => h.2.1)
  obtain ⟨e,he⟩ := (plateau hd hx).2 h0
  let z := fun a => y a ∘ e.symm
  have hz : Tendsto z (u : Filter ℝ) (𝓝 (base d)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [z,he] using tendsto_pi_nhds.mp hl (e.symm i)
  obtain ⟨h,⟨hf,hs,hn⟩,hd'⟩ := (hy.and (local_domination hd hu hz)).exists
  have ha : Admissible (1+h) (z h) := ⟨fun i => hf.1 _,fun i j hij =>
    hf.2 _ _ (e.symm.injective.ne hij)⟩
  have eq := hd' ha (hs.trans_eq (reindex (y h) e.symm).symm)
  apply hn
  refine ⟨e,?_⟩
  rw [← eq]
  funext i
  simp [z]

def branch (d : ℕ) (s : ℝ) : Tuple d := if s ≤ 1 then base d else candidate d (s-1)

def optimum (d : ℕ) (s : ℝ) : ℝ := sSup (total '' {x : Tuple d | Admissible s x})

lemma Optimal.value {s : ℝ} {x : Tuple d} (hx : Optimal s x) : optimum d s = total x := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨x,hx.1,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (hx.2 y hy).1

/-- The parameter is the ordinary Euclidean separation. All competitors in
the full product of the convex hull are quantified over. -/
theorem global_optimality (hd : 2 ≤ d) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Set.Icc (0:ℝ) (1+η), Optimal s (branch d s) := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhdsWithin_iff.mp (radical_optimal hd)
  refine ⟨δ/2,by positivity,?_⟩
  rintro s ⟨_,hs⟩
  unfold branch
  split
  next h => exact plateau_optimal hd h
  next h =>
    have hp : 0 < s-1 := by linarith
    have he : Optimal (1+(s-1)) (candidate d (s-1)) :=
      hh ⟨by rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg hp.le];linarith,hp⟩
    rwa [add_sub_cancel] at he

/-- The limiting coefficient is for the actual supremum. -/
theorem optimum_coefficient (hd : 2 ≤ d) :
    Tendsto (fun h => (optimum d 1 - optimum d (1+h)) / h ^ ((1/2 : ℝ)^d))
      (𝓝[>] 0) (𝓝 (gradient d * (2 : ℝ) ^ (1 - (1/2 : ℝ)^d))) := by
  refine (branch_coefficient hd).congr' ?_
  filter_upwards [radical_optimal hd] with h he
  rw [(plateau_optimal hd (le_refl 1)).value,he.value]

end Separation.Path
