import FineSlope

/-! An attained common bound for the interior residual and the mean negative penalty. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}

def Controls (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D : ℝ) : Prop :=
  phaseMass j (lossFall p f) ≤ D*P j ∧
  ∀ i, Interior s (tick j) i → |remMass p f b s i| ≤ D

structure Scale (p : Params j) (B : ℝ) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D : ℝ) : Prop where
  chall : Challenger p B f
  spaced : WellSpaced s
  tight : ∀ n, 100*(s.cut (n+1)-s.cut n-Y j) ≤ tick j
  big : 200*B ≤ (P j:ℝ)
  cap : ∀ i, |remMass p f b s i| ≤ 5
  zero : remMass p f b s (s.cut 0-10*tick j) = 0
  small : D ≤ 1/10000
  control : Controls p f b s D
  least : ∀ d, Controls p f b s d → D ≤ d

lemma controls_least (h : Challenger p B f) (hw : WellSpaced s) (b : ℝ) :
    ∃ D, Controls p f b s D ∧ ∀ d, Controls p f b s d → D ≤ d := by
  classical
  let I := (residues (P j)).filter (Interior s (tick j))
  have ht (i : ℤ) : i%P j = i+P j*(-(i/P j)) := by linarith [Int.emod_add_mul_ediv i (P j)]
  have hr (i : ℤ) (hi : Interior s (tick j) i) : i%P j ∈ I :=
    mem_filter.mpr ⟨res_emod (p_pos j) i,by rw [ht,interior_period]; exact hi⟩
  have hn : I.Nonempty := ⟨_,hr _ (hw.some_core 0).1⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image I (fun a => |remMass p f b s a|) hn
  have hp := real_period j
  refine ⟨max (phaseMass j (lossFall p f)/(P j:ℝ)) |remMass p f b s i|,⟨?_,?_⟩,?_⟩
  · exact (div_le_iff₀ hp).mp (le_max_left _ _)
  · intro l hl
    rw [← (remMass_per h.size p h.per b s).mod l]
    exact (hm _ (hr l hl)).trans (le_max_right _ _)
  intro d hd
  exact max_le ((div_le_iff₀ hp).mpr hd.1) (hd.2 i (mem_filter.mp hi).2)

namespace Scale
variable (h : Scale p B f b s D)
include h

lemma nn : 0 ≤ D := (abs_nonneg _).trans (h.control.2 _ (h.spaced.some_core 0).1)

lemma negative : phaseMass j (dFall p f) ≤ 2*D := by
  apply le_of_mul_le_mul_left _ (real_period j)
  linarith [h.chall.fine_total h.big,h.control.1]

lemma per : Cyclic (P j) (remMass p f b s) := remMass_per h.chall.size p h.chall.per b s

lemma drop {i l : ℤ} (hi : i ≤ l) (hu : l ≤ i+P j) (hq : s.q i = s.q l) :
    remMass p f b s i - remMass p f b s l ≤ 2*D :=
  (rem_drop p h.chall.per b s hi hu hq).trans h.negative

end Scale

theorem small_scale (hb : 100 ≤ B) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
      expense p f ≤ C → ∃ (b : ℝ) (s : Stairs j) (D : ℝ), Scale p B f b s D ∧ D ≤ ε := by
  let δ := min (ε/3000) (1/100000000)
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ ε/3000 := min_le_left _ _
  have h₂ : δ ≤ 1/100000000 := min_le_right _ _
  filter_upwards [rounded_gaps hb C hδ,loss_fall_small hb hδ,negative_small hb hδ,
    grid_grows_int 1000000,grid_grows (200*B)] with j hr hl hn hg hp
  intro p f h hd
  obtain ⟨b,s,hr',hs⟩ := hr p f h hd
  have hw := wellSpaced_of_gaps hs (by linarith) h.size hg.2.2
  have hc {i : ℤ} (hi : Interior s (tick j) i) := hr'.core_bound h hw hδ (hn p f h) hi
  let z := s.cut 0-10*tick j
  let a := b + remMass p f b s z
  have hz := hc (hw.some_core 0).1
  have eq (i : ℤ) : remMass p f a s i = remMass p f b s i - remMass p f b s z := by
    unfold a remMass; ring
  have hq : Controls p f a s (2004*δ) := by
    constructor
    · exact (hl p f h).trans (mul_le_mul_of_nonneg_right (by linarith) (real_period j).le)
    intro i hi
    rw [eq]
    exact (abs_sub _ _).trans (by unfold z; linarith [hc hi])
  obtain ⟨D,hu,hv⟩ := controls_least h hw a
  have hD := hv _ hq
  have ht (n : ℤ) : 100*(s.cut (n+1)-s.cut n-Y j) ≤ tick j := by
    have hl : (P j:ℝ) ≤ 1001*(tick j:ℝ) := by exact_mod_cast hw.len.2
    exact_mod_cast (by linarith [hs n,mul_le_mul_of_nonneg_right h₂ (real_period j).le,real_period j] : 100*((s.cut (n+1):ℝ)-s.cut n-Y j) ≤ tick j)
  refine ⟨a,s,D,⟨h,hw,ht,hp.2.2,?_,?_,by linarith,hu,hv⟩,by linarith⟩
  · intro i
    rw [eq]
    apply (abs_sub _ _).trans
    unfold z
    linarith [hr'.half i,hn p f h,p.amp.2]
  change remMass p f a s z = 0
  rw [eq,sub_self]

end Separation.Square.InfiniteJumps.Grid
