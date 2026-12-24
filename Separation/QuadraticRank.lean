import Separation.Monomials

/-! # The square-free evaluation bound for a diagonal perturbation

For each monomial with a repeated factor one can replace that square by
an equation of the system. On each fixed degree truncation this defines
a surjective linear relation in the first variable. Choose a linear section.
Outside a finite spectrum, square-free evaluations span all evaluations.
-/
noncomputable section
namespace Separation.Quadratic
open Set Filter Topology
variable {X I J : Type*} {u : I → X → ℝ} {m : ℕ}


lemma regular_relation {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (R : Submodule ℝ (M × M)) (h : ∀ a, ∃ b, (a,b) ∈ R) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ p : M, ∃ a b, (a,b) ∈ R ∧ t • a - b = p := by
  let L := (LinearMap.fst ℝ M M).comp R.subtype
  have hl : LinearMap.range L = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    obtain ⟨b,hb⟩ := h a
    exact ⟨⟨(a,b),hb⟩,rfl⟩
  obtain ⟨g,hg⟩ := L.exists_rightInverse_of_surjective hl
  let B := (LinearMap.snd ℝ M M).comp (R.subtype.comp g)
  have hB (a) : (a,B a) ∈ R := by
    have he : (g a).val.1 = a := LinearMap.congr_fun hg a
    exact (show (g a).val = (a,B a) by exact Prod.ext he rfl) ▸ (g a).property
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ r ∈ spectrum ℝ B, t ≠ r := by
    apply (Module.End.finite_spectrum B).eventually_all.mpr
    intro r _
    by_cases hr : r = 0
    · subst r
      filter_upwards [self_mem_nhdsWithin] with t h using (show 0 < t from h).ne'
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_ne (Ne.symm hr)
  filter_upwards [ht] with t h p
  have hs : t ∉ spectrum ℝ B := fun he => h t he rfl
  obtain ⟨a,ha⟩ := ((Module.End.isUnit_iff _).mp (spectrum.notMem_iff.mp hs)).2 p
  refine ⟨a,B a,hB a,?_⟩
  simpa only [LinearMap.sub_apply,Module.algebraMap_end_apply] using ha

variable {f : X → I → ℝ}

def roots (f : X → I → ℝ) (u : I → X → ℝ) (t : ℝ) (z : J → X) :=
  ∀ j i, f (z j) i = t * (u i (z j))^2

def flat (u : I → X → ℝ) (z : J → X) : Submodule ℝ (J → ℝ) :=
  Submodule.span ℝ (Set.range (fun S : Finset I => (∏ i ∈ S, u i) ∘ z))

def relation (f : X → I → ℝ) (u : I → X → ℝ) (m : ℕ) (J : Type*) :
    Submodule ℝ (space u m × space u m) where
  carrier := {p | ∀ t, ∀ z : J → X, roots f u t z →
    (t • p.1.val - p.2.val) ∘ z ∈ flat u z}
  zero_mem' := by
    intro t z _
    change (t • (0:X → ℝ) - 0) ∘ z ∈ flat u z
    rw [smul_zero,sub_zero]
    exact (flat u z).zero_mem
  add_mem' := by
    intro a b ha hb t z hz
    have he := (flat u z).add_mem (ha t z hz) (hb t z hz)
    change (t • (a.1.val+b.1.val) - (a.2.val+b.2.val)) ∘ z ∈ flat u z
    rw [smul_add,← sub_add_sub_comm]
    exact he
  smul_mem' := by
    intro c p hp t z hz
    change (t • c • p.1.val - c • p.2.val) ∘ z ∈ flat u z
    rw [smul_comm,← smul_sub]
    exact (flat u z).smul_mem c (hp t z hz)

lemma relation_total (hf : ∀ i, (fun x => f x i) ∈ space u 2) (m : ℕ) (J : Type*)
    (p : space u m) : ∃ q, (p,q) ∈ relation f u m J := by
  classical
  obtain ⟨p,hp⟩ := p
  induction hp using Submodule.span_induction with
  | zero => exact ⟨0,(relation f u m J).zero_mem⟩
  | add a b ha hb h1 h2 =>
    obtain ⟨p,hp⟩ := h1
    obtain ⟨q,hq⟩ := h2
    refine ⟨p+q,?_⟩
    have hh := (relation f u m J).add_mem hp hq
    rw [Prod.mk_add_mk] at hh
    exact hh
  | smul c a ha h =>
    obtain ⟨p,hp⟩ := h
    refine ⟨c • p,?_⟩
    have hh := (relation f u m J).smul_mem c hp
    rw [Prod.smul_mk] at hh
    exact hh
  | mem p h =>
    obtain ⟨l,hl,rfl⟩ := h
    change l.length ≤ m at hl
    by_cases hn : l.Nodup
    · refine ⟨0,?_⟩
      intro t z _
      change (t • mono u l - 0) ∘ z ∈ flat u z
      rw [sub_zero]
      apply (flat u z).smul_mem t (x := mono u l ∘ z)
      exact Submodule.subset_span ⟨l.toFinset,by dsimp only;rw [List.prod_toFinset _ hn];rfl⟩
    obtain ⟨i,r,hr,he⟩ := repeated u hn
    let q := (fun x => f x i) * mono u r
    have hq : q ∈ space u m :=
      increase (show 2 + r.length ≤ m by omega) (mul_mem (hf i) (monomial le_rfl))
    refine ⟨⟨q,hq⟩,?_⟩
    intro t z hz
    change (t • mono u l - q) ∘ z ∈ flat u z
    have he' : (t • mono u l - q) ∘ z = 0 := by
      funext j
      simp only [q,Function.comp_apply,he,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,
        Pi.pow_apply,smul_eq_mul,hz j i,mul_assoc,sub_self,Pi.zero_apply]
    rw [he']
    exact (flat u z).zero_mem

theorem generic_bound [Fintype I] (hu : ∀ x y : X, x ≠ y → ∃ i, u i x ≠ u i y)
    (hf : ∀ i, (fun x => f x i) ∈ space u 2) (J : Type*) [Fintype J] :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z : J → X, Function.Injective z → roots f u t z →
      Fintype.card J ≤ 2 ^ Fintype.card I := by
  let m := Fintype.card J
  letI := finite_space (m := m) (u := u)
  filter_upwards [regular_relation _ (relation_total hf m J)] with t ht z hinj hz
  have he : flat u z = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    obtain ⟨p,hp,rfl⟩ := interpolate hu hinj v
    obtain ⟨a,b,hab,he⟩ := ht ⟨p,hp⟩
    have he' : t • a.val - b.val = p := congrArg Subtype.val he
    simpa only [he'] using hab t z hz
  have hc : Module.finrank ℝ (flat u z) ≤ Fintype.card (Finset I) :=
    finrank_range_le_card (R := ℝ) _
  rw [he,finrank_top] at hc
  simpa [Module.finrank_pi] using hc

end Separation.Quadratic
