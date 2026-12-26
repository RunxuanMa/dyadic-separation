import MirrorPair

/-! From the discrete reflection pairing to the comparison required by the shift argument. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}
variable {R n : ℤ} {C : ℝ}

lemma base_cost (p : Params j) (s : Stairs j) (n z i : ℤ) :
    aboveMin p (baseIndex s n z+i) = aboveMin p (s.cut n+i) := by
  unfold baseIndex aboveMin
  rw [add_right_comm,cost_period]

lemma reflect_cost (p : Params j) (m z : ℤ) :
    aboveMin p (-1-m+P j*z) = aboveMin p m := by
  rw [aboveMin_cyclic p (-1-m+P j*z) (-1-m) ⟨z,by ring⟩]
  unfold aboveMin; rw [cost_reflect]

def SmallChanges (p : Params j) (R : ℤ) (C : ℝ) :=
  ∀ m u : ℤ, aboveMin p m ≤ C+1 → |u-m| ≤ R →
    |aboveMin p u-aboveMin p m| ≤ 1/1000

theorem small_changes (C : ℝ) (hr : 1 ≤ R) :
    ∀ᶠ j in atTop, ∀ p : Params j, SmallChanges p R C := by
  have hr' : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  let ε := 1/(1000*(R:ℝ))
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [min_local (C+1) R he] with j hh
  intro p m u hm hu
  have ht : |((u-m:ℤ):ℝ)| ≤ R := by exact_mod_cast hu
  unfold aboveMin; rw [sub_sub_sub_cancel_right]
  apply (hh p m u hm ht).trans
  apply (mul_le_mul_of_nonneg_right ht he.le).trans
  unfold ε; apply le_of_eq; field_simp

lemma PairedCuts.score {z : ℤ} (h : PairedCuts s R n z) (hc : CutEstimate p f s C)
    (hs : SmallChanges p R C) :
    2*p.A*(aboveMin p (baseIndex s n z)+aboveMin p (baseIndex s n z+X j)) -
      expense p f ≤ 1/10 := by
  have ha := hs (s.cut (n+1)) (s.cut n+X j) (hc.1 _) (by rw [abs_sub_comm]; exact h.1)
  have hb := hs (s.cut (n+3)) (-1-s.cut n+P j*(-z)) (hc.1 _) (by
    rw [mul_neg,abs_le]; have := abs_le.mp h.2.1; omega)
  have hd := hs (s.cut (n+2)) (-1-s.cut (n+1)+P j*(-z)) (hc.1 _) (by
    rw [mul_neg,abs_le]; have := abs_le.mp h.2.2; omega)
  rw [reflect_cost] at hb hd
  have he : aboveMin p (baseIndex s n z) = aboveMin p (s.cut n) := by
    simpa using base_cost p s n z 0
  rw [he,base_cost]
  have hh : 2*(aboveMin p (s.cut n)+aboveMin p (s.cut n+X j)) -
      fourSum s (aboveMin p) n ≤ 4/1000 := by
    unfold fourSum; linarith [abs_le.mp ha,abs_le.mp hb,abs_le.mp hd]
  linarith [hc.2 n,mul_le_mul_of_nonneg_left hh (amp_pos p).le,p.amp.2]

theorem challenger_cheap (hb : 100 ≤ B) : ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ),
    Challenger p B f → CheapPair p f := by
  obtain ⟨C,ha,ht⟩ := above_threshold
  obtain ⟨R,hr,hg⟩ := four_cuts hb C
  filter_upwards [ht,hg,grid_grows_int R,cut_estimate ha hr,small_changes C hr,
    min_safe (C+1) (5*R+100)] with j hu hx hp hy hs hw
  intro p f h
  rcases le_total C (expense p f) with he|he
  · exact hu p f he
  obtain ⟨b,s,hc⟩ := hx p f h he
  have hd := hy p f b s h.per hc he
  have hh (n : ℤ) : Away (V j) (s.cut n) (R+5) :=
    fun a => (show R+5 ≤ 5*R+100 by omega).trans ((hw p _ (hd.1 n)).2 a)
  obtain ⟨n,z,hz⟩ := hc.paired h hr hp.2.2 hh
  have hm : aboveMin p (baseIndex s n z) ≤ C+1 := by
    have hm' := base_cost p s n z 0
    simp only [add_zero] at hm'
    rw [hm']; exact hd.1 _
  have hf := hw p _ hm
  obtain ⟨h₁,h₂⟩ := hz.arc hr hc.upper
  exact ⟨baseIndex s n z,5*R,by omega,fun a => le_trans (by omega) (hf.1 a),
    ⟨fun a => le_trans (by omega) (hf.1 a),fun a => le_trans (by omega) (hf.2 a)⟩,
    h₁,h₂,hz.score hd (hs p)⟩

end Separation.Square.InfiniteJumps.Grid
