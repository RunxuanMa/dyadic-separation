import Separation.TwelveCost
import Separation.TwelveMiddle
import Separation.TwelveTail

/-!
# The closed twelve-row atlas, transitions, and orbit counts

The global input is Paper I's statement about the maximizing lists in the
closed rows, together with interior regularity. We distinguish two orbits
by an invariant sum of squares, independent of the score used to optimize.
Indices of rows and transitions in Lean start at zero.
-/

noncomputable section
namespace Separation.Square.Twelve
open Geometry Filter Topology Real Set
open Readout (pt)

/-- A symmetry of the square and an arbitrary relabelling. -/
def Same (X Y : Sites) : Prop :=
  ∃ g : Plane ≃ᵢ Plane, (∀ p, Inside (g p) ↔ Inside p) ∧
    ∃ e : Equiv.Perm (Fin 12), ∀ i, Y (e i) = g (X i)

def symmetries : Setoid Sites where
  r := Same
  iseqv := by
    constructor
    · exact fun _ => ⟨IsometryEquiv.refl _,fun _ => Iff.rfl,Equiv.refl _,fun _ => rfl⟩
    · rintro X Y ⟨g,h,e,eq⟩
      refine ⟨g.symm,fun p => ?_,e.symm,fun i => ?_⟩
      · simpa using (h (g.symm p)).symm
      · simpa using congrArg (fun p => g.symm p) (eq (e.symm i)).symm
    · rintro X Y Z ⟨g,h,e,eq⟩ ⟨g',h',e',eq'⟩
      refine ⟨g.trans g',fun p => (h' _).trans (h p),e.trans e',fun i => ?_⟩
      exact (eq' _).trans (congrArg g' (eq i))

def orbit (X : Sites) : Quotient symmetries := Quotient.mk _ X
def orbits (t : ℝ) := orbit '' {X | Old edges N B t X}

def moment (X : Sites) := (∑ i, ∑ j, dist (X i) (X j) ^ 2) / 2

theorem moment_invariant {X Y : Sites} (h : orbit X = orbit Y) :
    moment X = moment Y := by
  obtain ⟨g,_,e,eq⟩ := (show Same X Y from Quotient.exact h)
  unfold moment
  congr 1
  rw [← Equiv.sum_comp e (fun i => ∑ j, dist (Y i) (Y j) ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp e (fun j => dist (Y (e i)) (Y j) ^ 2)]
  simp only [eq,g.dist_eq]

def rowI (t : ℝ) : Sites :=
  ![pt 0 0,pt t 0,pt (1-t) 0,pt 1 0,pt 1 t,pt 1 (1-t),
    pt 1 1,pt (1-t) 1,pt t 1,pt 0 1,pt 0 (1-t),pt 0 t]

def terminal := √34/15

/-- Eight isolated spacings. The other three have explicit radicals.
The five scalar functions are the root germs in the coordinate tables. -/
structure Data where
  s3 : ℝ
  s4 : ℝ
  s5 : ℝ
  s6 : ℝ
  s7 : ℝ
  s8 : ℝ
  s9 : ℝ
  s10 : ℝ
  x6 : ℝ → ℝ
  x8 : ℝ → ℝ
  x9 : ℝ → ℝ
  x11 : ℝ → ℝ
  x12 : ℝ → ℝ

namespace Data

def cut (d : Data) : Fin 13 → ℝ :=
  ![0,1/3,Middle.s₂,d.s3,d.s4,d.s5,d.s6,d.s7,d.s8,d.s9,d.s10,Tail.s₁₁,terminal]

def row (d : Data) : Fin 12 → ℝ → Sites :=
  ![rowI,Middle.rowII,Middle.rowIII,Middle.rowIV,Middle.rowV,Middle.rowVI d.x6,
    Middle.rowVII,Tail.rowVIII d.x8,Tail.rowIX d.x9,Tail.rowX,Tail.rowXI d.x11,
    Tail.rowXII d.x12]

def lo (d : Data) (r : Fin 12) := d.cut r.castSucc
def hi (d : Data) (r : Fin 12) := d.cut r.succ
def atCut (d : Data) (i : Fin 11) := d.lo i.succ
def incoming (d : Data) (i : Fin 11) := d.row i.succ
def outgoing (d : Data) (i : Fin 11) := d.row i.castSucc
def gap (d : Data) (i : Fin 11) :=
  moment (d.outgoing i (d.atCut i)) - moment (d.incoming i (d.atCut i))

/-- The four square-root rows carry their actual velocities. For each
regular row the velocity is the ordinary coordinate derivative. -/
def speed (d : Data) : Fin 11 → Sites :=
  ![√(1:ℝ) • Middle.velII (1/3),
    √(1+1/(2*Middle.s₂)) • Middle.velIII Middle.s₂,
    deriv Middle.rowIV d.s3,deriv Middle.rowV d.s4,
    √(Middle.cVI d.x6 d.s5) • Middle.velVI d.x6 d.s5,deriv Middle.rowVII d.s6,
    √(Tail.cVIII d.s7 d.x8) • Tail.velocity d.s7,
    deriv (Tail.rowIX d.x9) d.s8,deriv Tail.rowX d.s9,
    deriv (Tail.rowXI d.x11) d.s10,deriv (Tail.rowXII d.x12) Tail.s₁₁]

def a (d : Data) (i : Fin 11) := coeff (d.incoming i (d.atCut i)) (d.speed i)

end Data

inductive Event where
  | root
  | tie
  | kink
  deriving DecidableEq

open Event
def event : Fin 11 → Event :=
  ![root,root,tie,kink,root,tie,root,tie,tie,tie,kink]
def index (i : Fin 11) : ℕ := if event i = root then 1 else 0
def multiplicity (i : Fin 11) : ℕ := if event i = tie then 2 else 1

theorem counts :
    (Finset.univ.filter (fun i => event i = root)).card = 4 ∧
    (Finset.univ.filter (fun i => event i = tie)).card = 5 ∧
    (Finset.univ.filter (fun i => event i = kink)).card = 2 := by
  decide

/-- Input from the global localization and analytic continuation of the rows.
The formula specifies the entire family of maximizers as a union of closed rows.
It contains no leading order, coefficient, depth, or orbit count. -/
structure Atlas (d : Data) : Prop where
  complete : ∀ t : ℝ, 0 < t → t < terminal → ∀ X : Sites,
    Old edges N B t X ↔ ∃ r : Fin 12, t ∈ Icc (d.lo r) (d.hi r) ∧ orbit X = orbit (d.row r t)
  smooth : ∀ r, DifferentiableOn ℝ (d.row r) (Ioo (d.lo r) (d.hi r))

/-- Additional geometric checks at the six common joins and five exchanges.
The gaps are supplied by outward arithmetic on the two coordinate lists. -/
structure Joins (d : Data) : Prop where
  common : ∀ i, event i ≠ tie → Same (d.outgoing i (d.atCut i)) (d.incoming i (d.atCut i))
  gap3 : 0.03491 < d.gap 2
  gap6 : d.gap 5 < -0.03554
  gap8 : 0.00661 < d.gap 7
  gap9 : 0.000161 < d.gap 8
  gap10 : 0.00000398 < d.gap 9

variable {d : Data}

theorem Joins.criterion (J : Joins d) (i : Fin 11) :
    orbit (d.outgoing i (d.atCut i)) = orbit (d.incoming i (d.atCut i)) ↔
      event i ≠ tie := by
  refine ⟨fun h he => ?_,fun h => Quotient.sound (J.common i h)⟩
  have hz : d.gap i = 0 := sub_eq_zero.mpr (moment_invariant h)
  have cases : i = 2 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
    revert he
    have rule : ∀ k, event k = tie → k = 2 ∨ k = 5 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by decide
    exact rule i
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · linarith only [hz,J.gap3]
  · linarith only [hz,J.gap6]
  · linarith only [hz,J.gap8]
  · linarith only [hz,J.gap9]
  · linarith only [hz,J.gap10]

theorem cut_interior (hm : StrictMono d.cut) (i : Fin 11) :
    0 < d.atCut i ∧ d.atCut i < terminal :=
  ⟨hm (show (0 : Fin 13) < i.succ.castSucc by change 0 < i.val + 1; omega),
   hm (show i.succ.castSucc < (12 : Fin 13) by change i.val + 1 < 12; omega)⟩

theorem Atlas.wins (H : Atlas d) {r : Fin 12} {t : ℝ} (ht : 0 < t)
    (ht' : t < terminal) (hl : d.lo r ≤ t) (hu : t < d.hi r) :
    Wins t (d.row r) := by
  refine ⟨(H.complete t ht ht' _).mpr ⟨r,⟨hl,hu.le⟩,rfl⟩,?_⟩
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hid.eventually_lt_const (sub_pos.mpr ht'),
    hid.eventually_lt_const (sub_pos.mpr hu)] with h hp ht1 ht2
  have hh : 0 < h := hp
  exact (H.complete (t+h) (by linarith) (by linarith) _).mpr
    ⟨r,⟨by linarith,by linarith⟩,rfl⟩

theorem Atlas.incoming_wins (H : Atlas d) (hm : StrictMono d.cut) (i : Fin 11) :
    Wins (d.atCut i) (d.incoming i) :=
  H.wins (r := i.succ) (cut_interior hm i).1 (cut_interior hm i).2 le_rfl
    (hm (Fin.castSucc_lt_succ i.succ))

theorem Atlas.at_transition (H : Atlas d) (hm : StrictMono d.cut) (i : Fin 11) :
    orbits (d.atCut i) = {orbit (d.outgoing i (d.atCut i)),orbit (d.incoming i (d.atCut i))} := by
  obtain ⟨ht,ht'⟩ := cut_interior hm i
  ext u
  constructor
  · rintro ⟨X,hX,rfl⟩
    obtain ⟨r,⟨hl,hu⟩,he⟩ := (H.complete _ ht ht' X).mp hX
    have h₁ := hm.le_iff_le.mp (show d.cut r.castSucc ≤ d.cut i.succ.castSucc from hl)
    have h₂ := hm.le_iff_le.mp (show d.cut i.succ.castSucc ≤ d.cut r.succ from hu)
    rw [he]
    have h : r = i.castSucc ∨ r = i.succ := by
      change r.val ≤ i.val + 1 at h₁
      change i.val + 1 ≤ r.val + 1 at h₂
      simp only [Fin.ext_iff]
      change r.val = i.val ∨ r.val = i.val + 1
      omega
    rcases h with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|h)
    · refine ⟨_,(H.complete _ ht ht' _).mpr ⟨i.castSucc,⟨?_,?_⟩,rfl⟩,rfl⟩
      · exact (hm (show i.castSucc.castSucc < i.succ.castSucc by change i.val < i.val + 1; omega)).le
      · exact le_rfl
    · rw [mem_singleton_iff] at h
      exact ⟨_,(H.incoming_wins hm i).1,h.symm⟩

theorem Atlas.orbit_count (H : Atlas d) (J : Joins d) (hm : StrictMono d.cut) (i : Fin 11) :
    (orbits (d.atCut i)).ncard = multiplicity i := by
  rw [H.at_transition hm,multiplicity]
  split
  · next he => exact ncard_pair (fun h => (J.criterion i).mp h he)
  · next he => rw [(J.criterion i).mpr he,pair_eq_singleton,ncard_singleton]

/-- Away from the cuts a regular winning row gives the actual minimum of
the linear jet problem and a zero selected depth. -/
theorem Atlas.interior (H : Atlas d) {t : ℝ}
    (ht : 0 < t) (ht' : t < terminal) (hoff : ∀ i, t ≠ d.atCut i) :
    ∃ r, t ∈ Ioo (d.lo r) (d.hi r) ∧ Solved t (d.row r) 0 (deriv (d.row r) t) := by
  let I := Finset.univ.filter (fun k => d.cut k ≤ t)
  have h0 : (0 : Fin 13) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht.le⟩
  obtain ⟨u,hU,hmax⟩ := Finset.exists_max_image I id ⟨0,h0⟩
  have hu : d.cut u ≤ t := (Finset.mem_filter.mp hU).2
  obtain ⟨r,rfl⟩ : ∃ r : Fin 12, u = r.castSucc := by
    have h : u ≠ 12 := by intro he; subst u; exact ht'.not_ge hu
    exact ⟨⟨u.val,by omega⟩,by ext; simp⟩
  have hl : d.lo r < t := by
    refine lt_of_le_of_ne hu fun he => ?_
    induction r using Fin.cases with
    | zero => exact ht.ne he
    | succ i => exact hoff i he.symm
  have htop : t < d.hi r := by
    by_contra! hh
    exact (Fin.castSucc_lt_succ r).not_ge
      (hmax r.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
  exact ⟨r,⟨hl,htop⟩,solve_regular ht ((H.smooth r).differentiableAt
    (Ioo_mem_nhds hl htop)) (H.wins ht ht' hl.le htop)⟩

end Separation.Square.Twelve
