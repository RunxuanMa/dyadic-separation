import Jammed.TileGeometry

/-! # Fixed dodecagonal sockets and the 4- and 7-point fillings -/

namespace Jammed.Plane

/-- The three nonempty choices. `none` denotes the three-spoke filling. -/
abbrev Fill := Option Bool

def tips : Fill → List ℕ
  | none => [1,5,9]
  | some false => [1,3,5,7,9,11]
  | some true => [0,2,4,6,8,10]

def rim : ℕ → ZP
  | 0 => ((2,2),(0,0))
  | 1 => ((3,1),(1,1))
  | 2 => ((1,1),(3,1))
  | 3 => ((0,0),(2,2))
  | 4 => ((-1,-1),(3,1))
  | 5 => ((-3,-1),(1,1))
  | 6 => ((-2,-2),(0,0))
  | 7 => ((-3,-1),(-1,-1))
  | 8 => ((-1,-1),(-3,-1))
  | 9 => ((0,0),(-2,-2))
  | 10 => ((1,1),(-3,-1))
  | 11 => ((3,1),(-1,-1))
  | _ => ((0,0),(0,0))

def tip (k : ℕ) : ZP := xy (28+k)
def next (k : ℕ) := (k+1)%12
def arm (k j : ℕ) := sub (rim j) (tip k)

theorem tips_lt {f : Fill} {k : ℕ} (h : k ∈ tips f) : k < 12 := by
  have he : (tips f).all (fun i => decide (i < 12)) = true := by
    rcases f with _ | ⟨_ | _⟩ <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp he k h)

theorem arms : (List.range 12).all (fun k =>
    prod (tip k) (tip k) == ((8,0) : Z) &&
    gap (rim k) (tip k) == ((8,0) : Z) &&
    gap (rim (next k)) (tip k) == ((8,0) : Z) &&
    add (arm k k) (arm k (next k)) == sm (0,1) (tip k) &&
    apart (det (arm k k) (arm k (next k)))) = true := by decide +kernel

theorem triple (f : Fill) : ∃ a ∈ tips f, ∃ b ∈ tips f, ∃ c ∈ tips f,
    add (add (tip a) (tip b)) (tip c) = ((0,0),(0,0)) ∧
      apart (det (tip a) (tip b)) = true := by
  rcases f with _ | ⟨_ | _⟩
  · exact ⟨1,by decide,5,by decide,9,by decide,by decide +kernel⟩
  · exact ⟨1,by decide,5,by decide,9,by decide,by decide +kernel⟩
  · exact ⟨0,by decide,4,by decide,8,by decide,by decide +kernel⟩

noncomputable section
def A (k : ℕ) := point (tip k)
def B (k : ℕ) := point (rim k)
abbrev Velocity := Pt → Pt
def Contact (S : Finset Pt) (v : Velocity) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, dist2 p q = 8 → 0 ≤ dot (p-q) (v p-v q)

structure Play (m : ℕ) (S : Finset Pt) (v : Velocity) : Prop where
  strut : Contact S v
  loX : ∀ p ∈ S, p.1 = 0 → 0 ≤ (v p).1
  hiX : ∀ p ∈ S, p.1 = m*W → (v p).1 ≤ 0
  loY : ∀ p ∈ S, p.2 = 0 → 0 ≤ (v p).2
  hiY : ∀ p ∈ S, p.2 = m*W → (v p).2 ≤ 0

def Cage (S : Finset Pt) (v : Velocity) (c : Pt) : Prop :=
  ∀ i < 12, c+B i ∈ S ∧ v (c+B i) = 0

def Inside (S : Finset Pt) (c : Pt) (f : Fill) : Prop :=
  c ∈ S ∧ ∀ i ∈ tips f, c + A i ∈ S

theorem tip_geometry {k : ℕ} (hk : k < 12) :
    dist2 (A k) 0 = 8 ∧ dist2 (B k) (A k) = 8 ∧
    dist2 (B (next k)) (A k) = 8 ∧
    (B k - A k) + (B (next k) - A k) = (r*(A k).1, r*(A k).2) ∧
    cross (B k - A k) (B (next k) - A k) ≠ 0 := by
  have h := List.all_eq_true.mp arms k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨he,hf⟩,hg⟩,hs⟩,ht⟩ := h
  have hd := apart_sound ht
  have he' := congrArg ev he
  have hf' := congrArg ev hf
  have hg' := congrArg ev hg
  have hs' := congrArg point hs
  simp only [arm,ev_det,point_sub,ev_prod,ev_gap,ev_eight,point_add] at hd he' hf' hg' hs'
  refine ⟨?_,hf',hg',?_,hd⟩
  · simpa [A,dist2,dot,sq] using he'
  · rw [show (B k - A k) + (B (next k) - A k) = point (sm (0,1) (tip k)) from hs']
    simp [sm,point,A,show ev (0,1) = r by simp [ev]]

end
end Jammed.Plane
