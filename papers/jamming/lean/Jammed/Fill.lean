import Jammed.Cavity

/-! # Rigidity of the fillings from the two outer contacts at each tip -/

noncomputable section
namespace Jammed.Plane

variable {S : Finset Pt} {v : Velocity} {c : Pt} {f : Fill}

theorem outward {a b p u : Pt} (hs : a+b = (r*p.1,r*p.2)) (hi : cross a b ≠ 0)
    (ha : dot a u ≤ 0) (hb : dot b u ≤ 0) :
    dot p u ≤ 0 ∧ (0 ≤ dot p u → u = 0) := by
  have he : r * dot p u = dot a u + dot b u := by
    calc
      _ = dot (r*p.1,r*p.2) u := by unfold dot; ring
      _ = _ := by rw [← hs]; simp [dot]; ring
  constructor
  · exact nonpos_of_mul_nonpos_right (by linarith : r * dot p u ≤ 0) r_pos
  · intro h
    have hn := mul_nonneg r_pos.le h
    exact pin hi (by linarith) (by linarith)

theorem tip_rule (h : Contact S v) (hc : Cage S v c) (hf : Inside S c f)
    {k : ℕ} (hk : k ∈ tips f) :
    dot (A k) (v c) ≤ 0 ∧ (v c = 0 → v (c + A k) = 0) := by
  have ht := tips_lt hk
  obtain ⟨hd,he,hg,hs,hi⟩ := tip_geometry ht
  have hm := hf.2 k hk
  have hc' : dot (A k) (v c) ≤ dot (A k) (v (c + A k)) := by
    have hh := h _ hm _ hf.1 (by simpa using (dist_translate c (A k) 0).trans hd)
    rw [add_sub_cancel_left] at hh
    simp only [dot,Prod.fst_sub,Prod.snd_sub] at hh ⊢
    linarith
  have hr (j : ℕ) (hj : j < 12) (hgap : dist2 (B j) (A k) = 8) :
      dot (B j - A k) (v (c + A k)) ≤ 0 := by
    obtain ⟨hm',hz⟩ := hc j hj
    have hh := h _ hm' _ hm ((dist_translate _ _ _).trans hgap)
    rw [add_sub_add_left_eq_sub,hz] at hh
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at hh ⊢
    linarith only [hh]
  have ho := outward hs hi (hr k ht he) (hr _ (Nat.mod_lt _ (by decide : 0 < 12)) hg)
  exact ⟨hc'.trans ho.1,fun hv => ho.2 (by simpa [hv,dot] using hc')⟩

theorem lock_hub (h : Contact S v) (hc : Cage S v c) (hf : Inside S c f) : v c = 0 := by
  obtain ⟨a,ha,b,hb,d,hd,hs,hn⟩ := triple f
  have h1 := (tip_rule h hc hf ha).1
  have h2 := (tip_rule h hc hf hb).1
  have h3 := (tip_rule h hc hf hd).1
  have hs' : A a + A b + A d = 0 := by
    have ht := congrArg point hs
    rw [point_add,point_add] at ht
    exact ht.trans (by ext <;> simp [point])
  have he : dot (A a) (v c) + dot (A b) (v c) + dot (A d) (v c) = 0 := by
    calc
      _ = dot (A a + A b + A d) (v c) := by simp [dot]; ring
      _ = _ := by simp [hs',dot]
  have hi := apart_sound hn
  rw [ev_det] at hi
  exact pin (p := A a) (q := A b) hi (by linarith only [h1,h2,h3,he])
    (by linarith only [h1,h2,h3,he])

theorem lock_tips (h : Contact S v) (hc : Cage S v c) (hf : Inside S c f) :
    ∀ i ∈ tips f, v (c + A i) = 0 :=
  fun _ hi => (tip_rule h hc hf hi).2 (lock_hub h hc hf)

end Jammed.Plane
