import Jammed.ExpandedPack
import Jammed.ExpandedSymmetry

/-! # The finite set is exactly the diamond cut of the reflected array -/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular Finset

variable {d : Sheet} {m p : ℕ} {K : Finset Pt} {x : Pt} {w : Socket → Bool}

theorem Window.cut (h : d.Window m p K) (w : Socket → Bool) :
    Reflect.Cut (d.c m) (d.Field m w) (d.pack m K w) := by
  intro x
  rw [← box_iff]
  constructor
  · intro hx
    refine ⟨?_,h.pack_box hx⟩
    rcases mem_pack.mp hx with hx|⟨s,hs,k,hk,rfl⟩
    · exact .inl ((h.mem _).mp hx).1
    · exact .inr ⟨ix s,iy s,w s,
        (stamp_cell h.size w (forced_cell hs) _).mpr ⟨s,hs,rfl,rfl,rfl⟩,k,hk,rfl⟩
  · rintro ⟨hf,hb⟩
    apply mem_pack.mpr
    rcases hf with hf|⟨i,j,b,he,k,hk,rfl⟩
    · exact .inl ((h.mem _).mpr ⟨hf,hb⟩)
    have ho := stamp_odd h.size w i j (by rw [he]; simp)
    obtain ⟨a,c,_⟩ := offsets (tag_bound hk)
    have cell := h.from_box ho a c hb
    obtain ⟨s,hs,rfl,rfl,rfl⟩ := (stamp_cell h.size w cell b).mp he
    exact .inr ⟨s,hs,k,hk,rfl⟩

private theorem Window.sides (h : d.Window m p K) (hx : x ∈ d.pack m K w) :
    GoodWall d m x (fun z => z.1+z.2) ∧
    GoodWall d m x (fun z => 2*d.c m-(z.1+z.2)) ∧
    GoodWall d m x (fun z => z.1-z.2) ∧
    GoodWall d m x (fun z => 2*d.c m-(z.1-z.2)) := by
  rcases mem_pack.mp hx with hg|⟨s,hs,k,hk,rfl⟩
  · exact h.fourWalls ((h.mem _).mp hg).1 ((h.mem _).mp hg).2
  · obtain ⟨a,b,c,e⟩ := h.place_inner hs (tag_bound hk)
    exact ⟨.inl a,.inl (by dsimp; linarith only [b]),.inl c,
      .inl (by dsimp; linarith only [e])⟩

private theorem clearances {f : Pt → ℝ} (hs : GoodWall d m x f)
    (ht : GoodWall d m x (fun z => 2*d.c m-f z)) :
    (f x = 0 ∨ 1 ≤ f x) ∧ (f x = 2*d.c m ∨ 1 ≤ 2*d.c m-f x) := by
  constructor
  · exact hs.elim Or.inr (fun h => .inl h.1)
  · exact ht.elim Or.inr (fun h => .inl (sub_eq_zero.mp h.1).symm)

private theorem Window.edge_into (h : d.Window m p K) {f : Pt → ℝ}
    (hs : GoodWall d m x f) (ht : GoodWall d m x (fun z => 2*d.c m-f z))
    (he : f x = 0 ∨ f x = 2*d.c m) :
    ∃ y ∈ d.pack m K w, dist2 x y = 1 ∧ f y ≠ f x := by
  rcases he with e|e
  · rcases hs with a | ⟨_,y,hf,hb,hd,hg⟩
    · linarith only [a,e]
    · exact ⟨y,mem_pack.mpr (.inl ((h.mem _).mpr ⟨hf,hb⟩)),hd,by linarith only [hg,e]⟩
  · rcases ht with a | ⟨_,y,hf,hb,hd,hg⟩
    · dsimp at a
      linarith only [a,e]
    · dsimp at hg
      exact ⟨y,mem_pack.mpr (.inl ((h.mem _).mpr ⟨hf,hb⟩)),hd,by linarith only [hg,e]⟩

theorem Window.boundary (h : d.Window m p K) (w : Socket → Bool) :
    Reflect.Boundary (d.c m) (d.pack m K w) := by
  constructor <;> intro x hx <;> obtain ⟨a,b,c,e⟩ := h.sides hx
  · exact clearances a b
  · exact clearances c e
  · exact h.edge_into a b
  · exact h.edge_into c e

end Jammed.Plane.Expanded.Sheet
