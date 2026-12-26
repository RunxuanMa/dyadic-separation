import Jammed.TileStress
import Mathlib.Tactic.IntervalCases

/-! # Pinning the cells by two independent bars at each step -/

namespace Jammed.Plane

def link (E : List Edge) (i j : ℕ) := E.any fun e =>
  decide ((e.1 = i ∧ e.2.1 = j) ∨ (e.1 = j ∧ e.2.1 = i))

def brace (E : List Edge) (i j k : ℕ) : Bool :=
  link E i j && link E i k && apart (det (sub (xy i) (xy j)) (sub (xy i) (xy k)))

def rimIds : List ℕ := [1,2,4,6,7,9,11,12,14,16,17,19]
def wingIds : List ℕ := [0,3,5,8,10,13,15,18]

theorem rate_comm (v : Field) (i j : ℕ) : rate v i j = rate v j i := by
  simp only [rate, dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem Bar.linked {E : List Edge} {v : Field} (h : Bar E v) {i j : ℕ}
    (hl : link E i j = true) : rate v i j = 0 := by
  obtain ⟨e,he,hv⟩ := List.any_eq_true.mp hl
  rcases of_decide_eq_true hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h _ he
  · rw [rate_comm]; exact h _ he

theorem Bar.projection {E : List Edge} {v : Field} (h : Bar E v) {i j : ℕ}
    (hl : link E i j = true) (hj : v j = 0) : dot (P i - P j) (v i) = 0 := by
  simpa only [rate, hj, sub_zero] using h.linked hl

theorem Bar.fix {E : List Edge} {v : Field} (h : Bar E v) (i : ℕ) {j k : ℕ}
    (hj : v j = 0) (hk : v k = 0) (hb : brace E i j k = true) : v i = 0 := by
  simp only [brace, Bool.and_eq_true] at hb
  have hn := apart_sound hb.2
  rw [ev_det,point_sub,point_sub] at hn
  exact pin hn (h.projection hb.1.1 hj) (h.projection hb.1.2 hk)

theorem Bar.fix_x {E : List Edge} {v : Field} (h : Bar E v) {i j : ℕ}
    (hj : v j = 0) (hi : (v i).1 = 0) (hl : link E i j = true)
    (hb : apart (zsub (xy i).2 (xy j).2) = true) : v i = 0 := by
  have hn := apart_sound hb
  rw [ev_sub] at hn
  exact pin (p := (1,0)) (by simpa [P,point,cross] using hn)
    (by simpa [dot] using hi) (h.projection hl hj)

theorem full_pinned {v : Field} (h : Bar full v) (h26 : v 26 = 0)
    (hx22 : (v 22).1 = 0) (hx1 : (v 1).1 = 0) : ∀ i < 27, v i = 0 := by
  have h22 := h.fix_x h26 hx22 (by decide +kernel) (by decide +kernel)
  have h21 := h.fix 21 h22 h26 (by decide +kernel)
  have h20 := h.fix 20 h21 h26 (by decide +kernel)
  have h23 := h.fix 23 h22 h26 (by decide +kernel)
  have h24 := h.fix 24 h23 h26 (by decide +kernel)
  have h25 := h.fix 25 h20 h24 (by decide +kernel)
  have h1 := h.fix_x h25 hx1 (by decide +kernel) (by decide +kernel)
  have h2 := h.fix 2 h1 h25 (by decide +kernel)
  have h4 := h.fix 4 h2 h24 (by decide +kernel)
  have h3 := h.fix 3 h2 h4 (by decide +kernel)
  have h6 := h.fix 6 h4 h24 (by decide +kernel)
  have h5 := h.fix 5 h4 h6 (by decide +kernel)
  have h7 := h.fix 7 h6 h23 (by decide +kernel)
  have h9 := h.fix 9 h7 h23 (by decide +kernel)
  have h8 := h.fix 8 h7 h9 (by decide +kernel)
  have h11 := h.fix 11 h9 h22 (by decide +kernel)
  have h10 := h.fix 10 h9 h11 (by decide +kernel)
  have h12 := h.fix 12 h11 h22 (by decide +kernel)
  have h14 := h.fix 14 h12 h21 (by decide +kernel)
  have h13 := h.fix 13 h12 h14 (by decide +kernel)
  have h16 := h.fix 16 h14 h21 (by decide +kernel)
  have h15 := h.fix 15 h14 h16 (by decide +kernel)
  have h17 := h.fix 17 h16 h20 (by decide +kernel)
  have h19 := h.fix 19 h1 h17 (by decide +kernel)
  have h0 := h.fix 0 h1 h19 (by decide +kernel)
  have h18 := h.fix 18 h17 h19 (by decide +kernel)
  intro i hi
  interval_cases i <;> assumption

theorem bare_pinned {v : Field} (h : Bar bare v)
    (hw : ∀ i ∈ wingIds, v i = 0) : ∀ i < 20, v i = 0 := by
  have h0 := hw 0 (by decide)
  have h3 := hw 3 (by decide)
  have h5 := hw 5 (by decide)
  have h8 := hw 8 (by decide)
  have h10 := hw 10 (by decide)
  have h13 := hw 13 (by decide)
  have h15 := hw 15 (by decide)
  have h18 := hw 18 (by decide)
  have h4 := h.fix 4 h3 h5 (by decide +kernel)
  have h2 := h.fix 2 h3 h4 (by decide +kernel)
  have h1 := h.fix 1 h0 h2 (by decide +kernel)
  have h6 := h.fix 6 h4 h5 (by decide +kernel)
  have h7 := h.fix 7 h6 h8 (by decide +kernel)
  have h9 := h.fix 9 h7 h8 (by decide +kernel)
  have h11 := h.fix 11 h9 h10 (by decide +kernel)
  have h12 := h.fix 12 h11 h13 (by decide +kernel)
  have h14 := h.fix 14 h12 h13 (by decide +kernel)
  have h16 := h.fix 16 h14 h15 (by decide +kernel)
  have h17 := h.fix 17 h16 h18 (by decide +kernel)
  have h19 := h.fix 19 h0 h1 (by decide +kernel)
  intro i hi
  interval_cases i <;> assumption

end Jammed.Plane
