import Jammed.Seams
import Jammed.TileDiagonal

/-! # Rigidity for any independent collection of open interior cells -/

namespace Jammed.Plane

/-- The frame is full and no two open cells share a side. -/
structure Layout (m : ℕ) (cut : ℕ → ℕ → Prop) : Prop where
  inner : ∀ i < m, ∀ j < m, cut i j → 0 < i ∧ i+1 < m ∧ 0 < j ∧ j+1 < m
  sepX : ∀ i, i+1 < m → ∀ j < m, cut i j → ¬ cut (i+1) j
  sepY : ∀ i < m, ∀ j, j+1 < m → cut i j → ¬ cut i (j+1)

variable {m : ℕ} {cut : ℕ → ℕ → Prop} {x : Array2}

theorem propagate (f : Layout m cut) (s : Seams x)
    (hb : ∀ i < m, ∀ j < m, Bar bare (x i j))
    (hf : ∀ i < m, ∀ j < m, ¬cut i j → Full (x i j))
    (h0 : ∀ i < m, Frozen (x i 0)) :
    ∀ j < m, ∀ i < m, ¬cut i j → Frozen (x i j) := by
  intro j
  induction j with
  | zero => exact fun _ i hi _ => h0 i hi
  | succ j ih =>
    intro hj i hi hn
    have hj' := Nat.lt_of_succ_lt hj
    have ha := hf i hi _ hj hn
    by_cases hc : cut i j
    · obtain ⟨hi₀,hi₁,_⟩ := f.inner i hi j hj' hc
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
      have hu := Nat.lt_of_succ_lt hi
      have hl := ih hj' u hu (fun h => f.sepX _ hi _ hj' h hc)
      have hr := ih hj' _ hi₁ (f.sepX _ hi₁ _ hj' hc)
      have sw := s.vert u j
      have se := s.vert (u+2) j
      have lw := s.horiz u j
      have le := s.horiz (u+1) j
      exact lock_diagonal ha (hb u hu _ hj) (hb _ hi₁ _ hj) (hb _ hi _ hj')
        (s.horiz u _) (s.horiz _ _) (s.vert _ _)
        (sw.1.symm.trans (hl 15 (by decide))) (sw.2.symm.trans (hl 13 (by decide)))
        (se.1.symm.trans (hr 15 (by decide))) (se.2.symm.trans (hr 13 (by decide)))
        (lw.1.symm.trans (hl 8 (by decide))) (lw.2.symm.trans (hl 10 (by decide)))
        (le.1.trans (hr 0 (by decide))) (le.2.trans (hr 18 (by decide)))
    · have hd := ih hj' i hi hc
      exact ha.south ((s.vert i j).1.symm.trans (hd 15 (by decide)))
        ((s.vert i j).2.symm.trans (hd 13 (by decide)))

theorem surround (f : Layout m cut) (s : Seams x)
    (hb : ∀ i < m, ∀ j < m, Bar bare (x i j))
    (h : ∀ j < m, ∀ i < m, ¬cut i j → Frozen (x i j)) :
    ∀ i < m, ∀ j < m, Frozen (x i j) := by
  intro i hi j hj
  by_cases hc : cut i j
  · obtain ⟨hi₀,hi₁,hj₀,hj₁⟩ := f.inner i hi j hj hc
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
    have hw := h _ hj u (by omega) (fun e => f.sepX _ hi _ hj e hc)
    have he := h _ hj _ hi₁ (f.sepX _ hi₁ _ hj hc)
    have hs := h v (by omega) _ hi (fun e => f.sepY _ hi _ hj e hc)
    have hn := h _ hj₁ _ hi (f.sepY _ hi _ hj₁ hc)
    have w := s.horiz u (v+1)
    have e := s.horiz (u+1) (v+1)
    have b := s.vert (u+1) v
    have n := s.vert (u+1) (v+1)
    apply bare_pinned (hb _ hi _ hj)
    intro k hk
    simp only [wingIds,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w.1.symm.trans (hw _ (by decide))
    · exact b.1.symm.trans (hs _ (by decide))
    · exact b.2.symm.trans (hs _ (by decide))
    · exact e.1.trans (he _ (by decide))
    · exact e.2.trans (he _ (by decide))
    · exact n.2.trans (hn _ (by decide))
    · exact n.1.trans (hn _ (by decide))
    · exact w.2.symm.trans (hw _ (by decide))
  · exact h _ hj _ hi hc

/-- Only inequalities on the indicated geometric contacts are used. -/
theorem freeze (hm : 0 < m) (f : Layout m cut) (s : Seams x) (w : Walls m x)
    (hb : ∀ i < m, ∀ j < m, Strut 20 (x i j))
    (hf : ∀ i < m, ∀ j < m, ¬cut i j → ∃ b, Strut 27 (orient b (x i j))) :
    ∀ i < m, ∀ j < m, Frozen (x i j) := by
  obtain ⟨hz,hp,he⟩ := cancel s w hm (fun i hi j hj => (bare_equilibrium (hb i hi j hj)).1)
  have hbare : ∀ i < m, ∀ j < m, Bar bare (x i j) :=
    fun i hi j hj => (bare_equilibrium (hb i hi j hj)).2 (hz i hi j hj)
  have hfull : ∀ i < m, ∀ j < m, ¬cut i j → Full (x i j) := by
    intro i hi j hj hc
    obtain ⟨b,hg⟩ := hf i hi j hj hc
    exact ⟨b,(full_equilibrium hg).2 ((flux_orient _ _).trans (hz i hi j hj))⟩
  have hrow := first_row s hm (fun i hi =>
    hfull i hi 0 hm (fun hc => Nat.lt_irrefl _ (f.inner _ hi _ hm hc).2.2.1)) hp he
  exact surround f s hbare (propagate f s hbare hfull hrow)

end Jammed.Plane
