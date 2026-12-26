import Jammed.TileDistances

/-! # Locations and distances for arbitrary side index -/

noncomputable section
namespace Jammed.Plane

abbrev Node := ℕ × ℕ
abbrev Key := Node × ℕ
def loc (s : Key) : Pt := atTile s.1.1 s.1.2 s.2

theorem same_min {k l : ℕ} (hk : k ∈ anchors) (hl : l ∈ anchors) (hne : k ≠ l) :
    1 ≤ dist2 (P k) (P l) ∧ (compatible k l → 8 ≤ dist2 (P k) (P l)) := by
  have ht := List.all_eq_true.mp (List.all_eq_true.mp same_table k hk) l hl
  simp only [test, beq_iff_eq, hne, Bool.or_eq_true, false_or] at ht
  have h := zle_sound ht
  rw [ev_gap] at h
  cases ho : ok k l
  · rw [ho, if_neg Bool.false_ne_true, ev_one] at h
    exact ⟨h,fun e => (Bool.false_ne_true (ho.symm.trans (ok_sound e))).elim⟩
  · rw [ho, if_pos rfl, ev_eight] at h
    exact ⟨le_trans (by norm_num) h,fun _ => h⟩

theorem near_min {k l : ℕ} (hk : k ∈ anchors) (hl : l ∈ anchors)
    {p : ZP} (ht : anchors.all (fun i => anchors.all (near p i)) = true) :
    8 ≤ dist2 (P k) (point p + P l) := by
  have ht' := List.all_eq_true.mp (List.all_eq_true.mp ht k hk) l hl
  have h := zle_sound ht'
  rw [ev_eight, ev_gap, point_add] at h
  exact h

theorem outer {k : ℕ} (hk : k ∈ anchors) :
    (-3 ≤ (P k).1 ∧ (P k).1 ≤ W - 2) ∧ (-3 ≤ (P k).2 ∧ (P k).2 ≤ W - 2) := by
  have ht := List.all_eq_true.mp bounds_table k hk
  simp only [Bool.and_eq_true] at ht
  have h1 := zle_sound ht.1.1.1
  have h2 := zle_sound ht.1.1.2
  have h3 := zle_sound ht.1.2
  have h4 := zle_sound ht.2
  have hb : ev (-3,0) = -3 := by norm_num [ev]
  have hc : ev (2,0) = 2 := by norm_num [ev]
  rw [hb] at h1 h3
  rw [ev_sub, hc] at h2 h4
  exact ⟨⟨h1,h2⟩,h3,h4⟩

theorem too_far {i u : ℕ} {x y : ℝ} (h : i + 2 ≤ u) (hx : x ≤ W - 2) (hy : -3 ≤ y) :
    3 ≤ u*W + y - (i*W + x) := by
  have hu : (i:ℝ) + 2 ≤ u := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right hu (by linarith [W_gt] : 0 ≤ W), W_gt, hx, hy]

theorem dist_translate (a p q : Pt) : dist2 (a+p) (a+q) = dist2 p q := by
  simp only [dist2, Prod.fst_add, Prod.snd_add]
  ring

theorem dist_comm (p q : Pt) : dist2 p q = dist2 q p := by unfold dist2; ring

theorem shift_e (i j : ℕ) : shift (i+1) j = shift i j + point east := by
  ext <;> simp [shift, point, east, W, add_mul]

theorem shift_n (i j : ℕ) : shift i (j+1) = shift i j + point north := by
  ext <;> simp [shift, point, north, W, add_mul]

theorem shift_ne (i j : ℕ) : shift (i+1) (j+1) = shift i j + point ne := by
  ext <;> simp [shift, point, ne, W, add_mul]

theorem shift_se (i j : ℕ) : shift (i+1) j = shift i (j+1) + point se := by
  ext <;> simp [shift, point, se, W, add_mul, zneg, ev]
  ring

private theorem nearby {i j u v k l : ℕ} (hk : k ∈ anchors) (hl : l ∈ anchors)
    (h : i < u ∨ (i = u ∧ j < v)) : 8 ≤ dist2 (atTile i j k) (atTile u v l) := by
  by_cases hx : i + 2 ≤ u
  · have ha := too_far hx (outer hk).1.2 (outer hl).1.1
    simp only [dist2, atTile, shift, Prod.fst_add, Prod.snd_add]
    nlinarith only [ha, sq_nonneg ((j:ℝ)*W + (P k).2 - (v*W+(P l).2))]
  by_cases hy : j + 2 ≤ v
  · have ha := too_far hy (outer hk).2.2 (outer hl).2.1
    simp only [dist2, atTile, shift, Prod.fst_add, Prod.snd_add]
    nlinarith only [ha, sq_nonneg ((i:ℝ)*W + (P k).1 - (u*W+(P l).1))]
  by_cases hz : v + 2 ≤ j
  · have ha := too_far hz (outer hl).2.2 (outer hk).2.1
    simp only [dist2, atTile, shift, Prod.fst_add, Prod.snd_add]
    nlinarith only [ha, sq_nonneg ((i:ℝ)*W + (P k).1 - (u*W+(P l).1))]
  unfold atTile
  rcases h with h | ⟨rfl,h⟩
  · obtain rfl : u = i+1 := by omega
    rcases (show v = j ∨ v = j+1 ∨ j = v+1 by omega) with rfl | rfl | rfl
    · rw [shift_e, add_assoc, dist_translate]
      exact near_min hk hl east_table
    · rw [shift_ne, add_assoc, dist_translate]
      exact near_min hk hl ne_table
    · rw [shift_se, add_assoc, dist_translate]
      exact near_min hk hl se_table
  · obtain rfl : v = j+1 := by omega
    rw [shift_n, add_assoc, dist_translate]
    exact near_min hk hl north_table

theorem distinct_nodes {s t : Key} (hs : s.2 ∈ anchors) (ht : t.2 ∈ anchors)
    (h : s.1 ≠ t.1) : 8 ≤ dist2 (loc s) (loc t) := by
  rcases s with ⟨⟨i,j⟩,k⟩
  rcases t with ⟨⟨u,v⟩,l⟩
  have h' : ¬(i = u ∧ j = v) := fun e => h (Prod.ext e.1 e.2)
  by_cases e : i < u ∨ (i = u ∧ j < v)
  · exact nearby hs ht e
  · rw [dist_comm]
    apply nearby ht hs
    change u < i ∨ (u = i ∧ v < j)
    omega

/-- Different placements of the same socket still use unambiguous addresses. -/
theorem loc_inj {s t : Key} (hs : s.2 ∈ anchors) (ht : t.2 ∈ anchors)
    (h : loc s = loc t) : s = t := by
  have he : dist2 (loc s) (loc t) = 0 := by rw [h]; simp [dist2]
  by_cases hst : s.1 = t.1
  · apply Prod.ext hst
    by_contra hh
    have hd := (same_min hs ht hh).1
    unfold loc atTile at he
    rw [hst, dist_translate] at he
    linarith
  · linarith only [distinct_nodes hs ht hst, he]

theorem loc_min {s t : Key} (hs : s.2 ∈ anchors) (ht : t.2 ∈ anchors)
    (hne : s ≠ t) (hc : s.1 = t.1 → compatible s.2 t.2) : 8 ≤ dist2 (loc s) (loc t) := by
  by_cases hst : s.1 = t.1
  · unfold loc atTile
    rw [hst, dist_translate]
    exact (same_min hs ht (fun hh => hne (Prod.ext hst hh))).2 (hc hst)
  · exact distinct_nodes hs ht hst

end Jammed.Plane
