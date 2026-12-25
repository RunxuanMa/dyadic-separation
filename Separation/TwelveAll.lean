import Separation.TwelveClassification
import Separation.TwelveOrbit

/-!
# Depth at every maximizing tuple

At a switch the departing row can be feasible on the right even though
it loses. The one extra geometric input here is that continuation for
the five departing rows. We do not need optimality on the extension.
-/
noncomputable section
namespace Separation.Square.Twelve
open Geometry Filter Topology Event

variable {d : Data} {y : ℝ → ℝ} {t : ℝ} {X : Sites}

def Extends (d : Data) : Prop :=
  ∀ i, event i = tie → ∀ᶠ h : ℝ in 𝓝[>] 0,
    d.outgoing i (d.atCut i+h) ∈ levelAt N B (d.atCut i+h)

private lemma continuing_winner {P : ℝ → Sites} (ht : 0 < t)
    (ho : Old edges N B t (P t)) (hj : jump edges N B t = 0)
    (hd : DifferentiableAt ℝ P t)
    (h : ∀ᶠ u : ℝ in 𝓝[>] 0, P (t+u) ∈ levelAt N B (t+u)) :
    P t ∈ Winners edges N B (t^2) := by
  refine ⟨?_,ho.2.trans (sub_eq_zero.mp hj)⟩
  have hl : Tendsto (fun u : ℝ => P (t+u)) (𝓝[>] 0) (𝓝 (P t)) :=
    hd.continuousAt.tendsto.comp (shifted t)
  apply mem_closure_of_tendsto hl
  filter_upwards [h,self_mem_nhdsWithin] with u hu hp
  have hpos : 0 < u := hp
  exact ⟨2*t*u,by positivity,fun i j hij => by nlinarith [hu.1 i j hij],hu.2⟩

theorem at_cut_depth (S : Starts d y) (H : Atlas d) (J : Joins d) (b : Kinks.Bounds d)
    (E : Extends d) (i : Fin 11) (ho : Old edges N B (d.atCut i) X) :
    rounds N B ((d.atCut i)^2) X = index i := by
  have h := classify S H i
  obtain ⟨hs,hu⟩ := cut_interior S.ordered i
  have hIn (he : orbit X = orbit (d.incoming i (d.atCut i))) :
      rounds N B ((d.atCut i)^2) X = index i :=
    (rounds_invariant hs he.symm h.winner).symm.trans h.localDepth
  have hx : orbit X ∈ orbits (d.atCut i) := ⟨X,ho,rfl⟩
  rw [H.at_transition S.ordered,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with he|he
  · by_cases hp : event i = tie
    · have hd := b.smooth i (by rw [hp]; decide)
      have hext := E i hp
      have hw : Old edges N B (d.atCut i) (d.outgoing i (d.atCut i)) := by
        obtain ⟨r,hc,hr⟩ := (H.complete _ hs hu X).mp ho
        exact (H.complete _ hs hu _).mpr ⟨r,hc,he.symm.trans hr⟩
      have winner := continuing_winner hs hw h.noJump hd hext
      rw [← rounds_invariant hs he.symm winner,continuing_depth hs hd hext,index,hp]
      rfl
    · exact hIn (he.trans ((J.criterion i).mpr hp))
  · exact hIn he

/-- Includes the maximizer that loses immediately to the right at a tie. -/
theorem all_optima (S : Starts d y) (H : Atlas d) (J : Joins d) (b : Kinks.Bounds d)
    (E : Extends d) (ht : 0 < t) (hu : t < terminal) (ho : Old edges N B t X) :
    rounds N B (t^2) X = bestDepth edges N B (t^2) ∧ rounds N B (t^2) X ≤ 1 := by
  suffices h : rounds N B (t^2) X = bestDepth edges N B (t^2) from
    ⟨h,h.le.trans (depth_le_one S H ht hu).1⟩
  by_cases he : ∃ i, t = d.atCut i
  · obtain ⟨i,rfl⟩ := he
    exact (at_cut_depth S H J b E i ho).trans (classify S H i).depth.symm
  obtain ⟨r,hr,hx⟩ := H.interior ht hu (not_exists.mp he)
  obtain ⟨q,hq,eq⟩ := (H.complete _ ht hu X).mp ho
  have ha := S.ordered.lt_iff_lt.mp (show d.cut q.castSucc < d.cut r.succ from hq.1.trans_lt hr.2)
  have hb := S.ordered.lt_iff_lt.mp (show d.cut r.castSucc < d.cut q.succ from hr.1.trans_le hq.2)
  have hrq : q = r := by
    change q.val < r.val+1 at ha
    change r.val < q.val+1 at hb
    omega
  subst q
  exact (rounds_invariant ht eq.symm hx.winner).symm.trans (hx.localDepth.trans hx.depth.symm)

end Separation.Square.Twelve
