import Jammed.MovableSites
import Jammed.MovableSlack

/-! # Exponentially many fully jammed cores at each chosen radius
-/

noncomputable section
namespace Jammed.Plane.Movable
open Finset Filter Jammed.Population

open Refinement

variable {n m p : ℕ} {c ρ : ℝ}

/-- The open disks of independent motion are common to the entire
family of cores. The cores are counted modulo square symmetries. -/
def RichFree (n : ℕ) (ρ c : ℝ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ c*n ≤ (t:ℝ) ∧ ∃ z : Fin t → Pt, ∃ D : Finset (Finset Pt),
    (∀ X ∈ D, Family n ρ X z) ∧
    (∀ X ∈ D, ∀ Y ∈ D, Equivalent 1 X Y → X = Y) ∧
    Real.exp (c*n) ≤ D.card

theorem binary_cores (h : Required m p) (hm : 0 < m) (hb : Budget n m p c) :
    ∃ t : ℕ, 0 < t ∧ c*n ≤ (t:ℝ) ∧ ∃ z : Fin t → Pt,
      ∃ G : (Fin (Board.F m) → Bool) → Finset Pt,
        Function.Injective G ∧ ∀ u, Family n (R' m p) (G u) z := by
  obtain ⟨a,b,t,ht,hct,htb,hroom,hpop⟩ := hb
  obtain ⟨f,e,he,hz,hw⟩ := letters htb hroom
  obtain ⟨K,c₀,hi,hk⟩ := h
  have sc := scale_at hm p
  let Y (u : Fin (Board.F m) → Bool) := Alphabet.graft (turn (K u)) (rotate ∘ c₀) f
  have hs (u) := (hk u).2.2.turn_sites (hk u).2.1
  have hg (u) : SoundAt (4*T m p) (Y u) := (hk u).2.1.turn_sound.graft (hs u) f
  have hcnt (u) : (Y u).card = Board.base m + E m p + ∑ i, Gaps.weight (f i) := by
    unfold Y
    rw [(hs u).graft_card,turn_card,(hk u).1]
  refine ⟨t,ht,hct,affine (R' m p) ∘ (rotate ∘ c₀) ∘ e,
    fun u => normalize (R' m p) (Y u),?_,?_⟩
  · intro u v huv
    have eq := normalize_inj sc.pos huv
    obtain ⟨hK,_⟩ := Alphabet.graft_unique (f := f) (g := f) (hs u) (hs v) eq
    exact hi (turn_inj hK)
  · intro u
    have hres := socket_reserve sc (hk u).2.1.turn_sound (hs u) he hz
    have hpos : 0 < (Y u).card := by
      rw [hcnt]
      unfold Board.base
      positivity
    apply hres.family sc.pos sc.lt ht
    · rw [normalize_card sc.pos]
      exact sc.jam (hg u) hpos rfl
    · rw [normalize_card sc.pos,hcnt]
      omega

theorem free_event {d : ℝ} (hd : d ≤ c) (hd' : d ≤ Real.log 2 / 120) :
    ∀ᶠ n : ℕ in atTop, ∀ m p : ℕ, Required m p → 0 < m → Budget n m p c →
      (1/60:ℝ)*n ≤ Board.F m → RichFree n (R' m p) d := by
  filter_upwards [exponential_representatives (by norm_num : (0:ℝ) < 1/60)] with n hrich
  intro m p hr hm hb hF
  obtain ⟨t,ht,hc,z,G,hi,hg⟩ := binary_cores hr hm hb
  obtain ⟨D,hD,hsep,hcount⟩ := hrich _ hF 1 G hi
  have hrate : d ≤ (1/60)*Real.log 2/2 := by linarith only [hd']
  refine ⟨t,ht,(mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)).trans hc,z,D,?_,hsep,
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg n))).trans hcount⟩
  intro X hX
  obtain ⟨u,rfl⟩ := hD X hX
  exact hg u

end Jammed.Plane.Movable
