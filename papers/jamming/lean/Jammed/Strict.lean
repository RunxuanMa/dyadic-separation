import Jammed.Unit
import Jammed.Construction

/-! # From a packed point set to full jamming and strict local maximality -/

noncomputable section
namespace Jammed.Plane

open Finset

variable {m n : ℕ} {S : Finset Pt}

def liftPt (m : ℕ) (p : Pt) (h : p ∈ S) : physical m S :=
  ⟨unit m p,mem_image_of_mem _ h⟩

def pull (v : physical m S → Bool → ℝ) (p : Pt) : Pt :=
  if h : p ∈ S then (v (liftPt m p h) false,v (liftPt m p h) true) else 0

theorem pull_val (v : physical m S → Bool → ℝ) {p : Pt} (h : p ∈ S) :
    pull v p = (v (liftPt m p h) false,v (liftPt m p h) true) := dif_pos h

theorem pull_motion {v : physical m S → Bool → ℝ}
    (hv : Motion (1-2*R m) ((2*R m)^2) (Physical.center (R m) (tuple (physical m S))) v) :
    Play m S (pull v) := by
  constructor
  · intro p hp q hq hd
    let a := liftPt m p hp
    let b := liftPt m q hq
    have hn : a ≠ b := by
      intro e
      have hpq : p = q := unit_inj m (congrArg Subtype.val e)
      simp [dist2,hpq] at hd
    have he : DistSq (Physical.center (R m) (tuple (physical m S))) a b = (2*R m)^2 := by
      rw [Physical.center_dist,dist_tuple]
      exact (dist_unit m p q).trans (by rw [hd,unit_gap])
    have h := hv.pair a b hn he
    rw [rate_tuple] at h
    apply nonneg_of_mul_nonneg_right _ (scale_pos m)
    rw [pull_val _ hp,pull_val _ hq]
    have e : dot (a.val-b.val) ((v a false,v a true) - (v b false,v b true)) =
        factor m * dot (p-q) ((v a false,v a true) - (v b false,v b true)) := by
      simp only [a,b,liftPt,unit,dot,Prod.fst_sub,Prod.snd_sub]
      ring
    exact e ▸ h
  · intro p hp h
    rw [pull_val _ hp]
    exact hv.lo (liftPt m p hp) false (by simp [Physical.center,tuple,liftPt,unit,h])
  · intro p hp h
    rw [pull_val _ hp]
    exact hv.hi (liftPt m p hp) false (by
      simp [Physical.center,tuple,liftPt,unit,h,unit_width])
  · intro p hp h
    rw [pull_val _ hp]
    exact hv.lo (liftPt m p hp) true (by simp [Physical.center,tuple,liftPt,unit,h])
  · intro p hp h
    rw [pull_val _ hp]
    exact hv.hi (liftPt m p hp) true (by
      simp [Physical.center,tuple,liftPt,unit,h,unit_width])

theorem physical_rigid (h : Sound m S) :
    Rigid (1-2*R m) ((2*R m)^2) (Physical.center (R m) (tuple (physical m S))) := by
  intro v hv q a
  obtain ⟨p,hp,e⟩ := mem_image.mp q.property
  have hz := h.2.2 _ (pull_motion hv) p hp
  rw [pull_val _ hp, show liftPt m p hp = q from Subtype.ext e] at hz
  cases a
  · exact congrArg Prod.fst hz
  · exact congrArg Prod.snd hz

def Jam (n : ℕ) (ρ : ℝ) (X : Finset Pt) : Prop :=
  X.card = n ∧ Physical.Packing ρ (tuple X) ∧
    Physical.StrictMaximum ρ (tuple X) ∧
    Isolated (1 - 2*ρ) ((2*ρ)^2) (Physical.center ρ (tuple X))

def Interior (n : ℕ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∃ σ : ℝ, ρ < σ ∧ ∃ Y : Finset Pt, Y.card = n ∧ Physical.Packing σ (tuple Y)

theorem physical_jam (hm : 0 < m) (hn : 0 < n) (h : Sound m S) (hc : S.card = n) :
    Jam n (R m) (physical m S) := by
  have he : (physical m S).card = n := (physical_card _ _).trans hc
  have hp := physical_feasible h
  have hr := physical_rigid h
  haveI : Nonempty ↥(physical m S) := (card_pos.mp (by omega)).to_subtype
  exact ⟨he,hp,(Physical.strictMaximum_iff hp (radius_pos _).le (radius_lt hm)).mpr hr,
    hr.isolated⟩

theorem subset_feasible {T : Finset Pt} {ρ : ℝ}
    (h : Physical.Packing ρ (tuple S)) (ht : T ⊆ S) :
    Physical.Packing ρ (tuple T) := by
  let e : T → S := fun p => ⟨p.val,ht p.property⟩
  constructor
  · exact fun p a => h.walls (e p) a
  · intro p q hn
    have hb : e p ≠ e q := fun he => hn (Subtype.ext (congrArg (fun x : S => x.val) he))
    exact h.pairs (e p) (e q) hb

/-- A strictly larger radius at exactly the same population. -/
theorem room (hm : 3 ≤ m)
    (hn : n ≤ 23*(m-1)^2 + 4*(m-1) + 7*(m-1-1)^2) : Interior n (R m) := by
  obtain ⟨S,h,hc⟩ := capacity (show 0 < m-1 by omega)
  have hh : n ≤ (physical (m-1) S).card := by rw [physical_card,hc]; exact hn
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hh
  exact ⟨radius_pos _, R (m-1),Population.radius_strictAnti L_pos (by omega : m-1 < m),
    T,he,subset_feasible (physical_feasible h) ht⟩

theorem Many.physical {k : ℕ} (h : Many m n k) (hm : 0 < m) (hn : 0 < n) :
    ∃ f : (Fin k → Bool) → Finset Pt, Function.Injective f ∧ ∀ q, Jam n (R m) (f q) := by
  obtain ⟨f,hi,hf⟩ := h
  exact ⟨Plane.physical m ∘ f,(physical_inj m).comp hi,
    fun q => physical_jam hm hn (hf q).1 (hf q).2⟩

end Jammed.Plane
