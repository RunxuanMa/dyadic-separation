import Jammed.Alphabet

/-! # Independent translated cavities

The squared site separations 32 and 72 correspond to two and three
diameters. The hypotheses involve only the scaffold and its sites,
before any letters are chosen.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset Jammed.Population

def Separated (S : Finset Pt) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 8 ≤ dist2 p q

def Boxed (w : ℝ) (S : Finset Pt) : Prop :=
  ∀ p ∈ S, (0 ≤ p.1 ∧ p.1 ≤ w) ∧ (0 ≤ p.2 ∧ p.2 ≤ w)

def Pinned (m : ℕ) (S : Finset Pt) : Prop :=
  ∀ v, Play m S v → ∀ p ∈ S, v p = 0

variable {ι : Type*}

/-- Sites at which the entire inventory is legal. The ambient box and
the rigidity of the scaffold can be imposed separately. -/
structure Sites (K : Finset Pt) (c : ι → Pt) : Prop where
  sep : Separated K
  rim : ∀ i j, c i + rimAt j ∈ K
  clear : ∀ i p, p ∈ K → (∃ j, c i + rimAt j = p) ∨ 32 < dist2 (c i) p
  apart : ∀ i j, i ≠ j → 72 < dist2 (c i) (c j)

def blockAt (c : ι → Pt) (f : ι → Gaps.Filling) (i : ι) : Finset Pt :=
  (realize (f i)).image (fun p => c i+p)

private theorem two_steps (p q r : Pt) :
    dist2 p r ≤ 2*(dist2 p q + dist2 q r) := by
  unfold dist2
  linear_combination sq_nonneg (p.1-2*q.1+r.1) + sq_nonneg (p.2-2*q.2+r.2)

private theorem three_steps (p q r s : Pt) :
    dist2 p s ≤ 3*(dist2 p q + dist2 q r + dist2 r s) := by
  unfold dist2
  linear_combination sq_nonneg (p.1-2*q.1+r.1) + sq_nonneg (p.2-2*q.2+r.2)
    + sq_nonneg (p.1-q.1-r.1+s.1) + sq_nonneg (p.2-q.2-r.2+s.2)
    + sq_nonneg (q.1-2*r.1+s.1) + sq_nonneg (q.2-2*r.2+s.2)

variable {K : Finset Pt} {c : ι → Pt} {f : ι → Gaps.Filling} {i j : ι} {p q : Pt}

theorem block_near (hp : p ∈ blockAt c f i) : dist2 (c i) p ≤ 8 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  have he := dist_translate (c i) x 0
  rw [add_zero,dist_zero,dist_comm] at he
  rw [he]
  exact inner (sound _).1 hx

theorem Sites.outside (h : Sites K c) (i : ι) (hp : p ∈ K) : 8 < dist2 (c i) p := by
  rcases h.clear i p hp with ⟨a,rfl⟩ | ht
  · have he := dist_translate (c i) (rimAt a) 0
    rw [add_zero,dist_zero,rim_norm,dist_comm] at he
    rw [he]
    unfold T
    linarith only [r_pos]
  · linarith only [ht]

theorem Sites.block_sep (h : Sites K c) (hp : p ∈ blockAt c f i) (hq : q ∈ K) :
    8 ≤ dist2 p q := by
  rcases h.clear i q hq with ⟨a,rfl⟩ | ht
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rw [dist_translate]
    exact (sound _).1.rim _ hx a
  · linarith only [ht,block_near hp,two_steps (c i) p q]

theorem Sites.block_far (h : Sites K c) (hne : i ≠ j)
    (hp : p ∈ blockAt c f i) (hq : q ∈ blockAt c f j) : 8 < dist2 p q := by
  have hr := block_near hq
  rw [dist_comm] at hr
  linarith only [h.apart i j hne,block_near hp,hr,three_steps (c i) p q (c j)]

theorem Sites.unique_site (h : Sites K c) (hi : dist2 (c i) p ≤ 8)
    (hj : dist2 (c j) p ≤ 8) : i = j := by
  by_contra hn
  rw [dist_comm] at hj
  linarith only [h.apart i j hn,hi,hj,two_steps (c i) p (c j)]

/-- The four axial rim points supply all the necessary box bounds. -/
theorem Sites.block_box (h : Sites K c) {w : ℝ} (hb : Boxed w K)
    (hp : p ∈ blockAt c f i) : (0 ≤ p.1 ∧ p.1 ≤ w) ∧ (0 ≤ p.2 ∧ p.2 ≤ w) := by
  have h₀ := (hb _ (h.rim i 0)).1.2
  have h₃ := (hb _ (h.rim i 3)).2.2
  have h₆ := (hb _ (h.rim i 6)).1.1
  have h₉ := (hb _ (h.rim i 9)).2.1
  norm_num [rimAt,B,Jammed.Plane.rim,point,ev] at h₀ h₃ h₆ h₉
  have hle := block_near hp
  unfold dist2 at hle
  have hx : -3 ≤ (c i).1-p.1 ∧ (c i).1-p.1 ≤ 3 := by
    constructor <;> nlinarith only [hle,sq_nonneg ((c i).2-p.2)]
  have hy : -3 ≤ (c i).2-p.2 ∧ (c i).2-p.2 ≤ 3 := by
    constructor <;> nlinarith only [hle,sq_nonneg ((c i).1-p.1)]
  constructor <;> constructor <;> linarith only [hx,hy,h₀,h₃,h₆,h₉,r_lo]

end Jammed.Plane.Alphabet
