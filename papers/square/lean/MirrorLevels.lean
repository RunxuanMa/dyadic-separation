import ExactGaps

/-! Reflection on the integer levels is constant outside a bounded exceptional set. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}
variable {R n : ℤ} {C : ℝ}

lemma sum_reverse (hf : Cyclic (P j) f) :
    ∑ i ∈ residues (P j), f (-i) = phaseMass j f := by
  have h (i : ℤ) (hi : i ∈ residues (P j)) : -((-i)%P j)%P j = i := by
    rw [mem_res] at hi
    rw [show -((-i)%P j) = i+P j*((-i)/P j) by linarith [Int.emod_add_mul_ediv (-i) (P j)],
      Int.add_mul_emod_self_left,Int.emod_eq_of_lt hi.1 hi.2]
  exact sum_bij' (fun i _ => (-i)%P j) (fun i _ => (-i)%P j)
    (fun _ _ => res_emod (p_pos j) _) (fun _ _ => res_emod (p_pos j) _) h h
    (fun i _ => (hf.mod _).symm)

def mirrorIndex (p : Params j) (b : ℝ) := round ((-2*b)/p.A)

lemma mirror_level (h : Challenger p B f)
    (hi : |remMass p f b s i|+|remMass p f b s (-i)| ≤ 2) :
    s.q i + s.q (-i) = mirrorIndex p b := by
  let a := s.q i+s.q (-i)
  have he : |-2*b-(a:ℝ)*p.A| ≤ 2 := by
    have hh := (abs_add_le _ _).trans hi
    have hx : -2*b-(a:ℝ)*p.A = remMass p f b s i+remMass p f b s (-i) := by
      unfold a remMass primitive; rw [Int.cast_add,h.odd,Int.cast_neg]; ring
    rwa [hx]
  have hh : |-2*b-(mirrorIndex p b:ℝ)*p.A| ≤ 2 := (miss_min (amp_pos p) _ _).trans he
  change a = mirrorIndex p b
  by_contra hn
  have ha : (a:ℝ)+1 ≤ mirrorIndex p b ∨ (mirrorIndex p b:ℝ)+1 ≤ a := by
    exact_mod_cast (show a+1 ≤ mirrorIndex p b ∨ mirrorIndex p b+1 ≤ a by omega)
  rcases ha with ha|ha <;>
    linarith [abs_le.mp he,abs_le.mp hh,p.amp.1,mul_le_mul_of_nonneg_right ha (amp_pos p).le]

lemma FourCuts.some_mirror (hc : FourCuts p f b s R) (h : Challenger p B f)
    (hr : 1 ≤ R) (hp : R ≤ P j) (m : ℤ) :
    ∃ i, m ≤ i ∧ i < m+R ∧ s.q i+s.q (-i) = mirrorIndex p b := by
  let w := remMass p f b s
  have hw := (remMass_per h.size p h.per b s).absolute
  have hv : Cyclic (P j) (fun i => |w (-i)|) := by
    intro i l hi; exact hw _ _ (by rw [neg_sub_neg]; exact dvd_sub_comm.mp hi)
  have h₁ := (segment_dom hw (fun _ => abs_nonneg _) m hp).trans hc.rem
  have h₂ := segment_dom hv (fun _ => abs_nonneg _) m hp
  rw [phaseMass,sum_reverse hw] at h₂
  have h₂' := h₂.trans hc.rem
  have ht : 0 < R := by omega
  have hh : ∑ i ∈ residues R, (|w (m+i)|+|w (-(m+i))|) ≤ ∑ _ ∈ residues R, (2:ℝ) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,res_card ht]
    change segment m R (fun i => |remMass p f b s i|)+segment m R (fun i => |w (-i)|) ≤ _
    linarith
  obtain ⟨a,ha,hl⟩ := exists_le_of_sum_le ⟨_,res_emod ht 0⟩ hh
  rw [mem_res] at ha
  exact ⟨m+a,by omega,by omega,mirror_level h hl⟩

lemma FourCuts.mirror (hc : FourCuts p f b s R) (h : Challenger p B f)
    (hr : 1 ≤ R) (hp : R ≤ P j) (n : ℤ) :
    |s.cut (mirrorIndex p b-n-1) - (-1-s.cut n)| ≤ R := by
  obtain ⟨i,hi,hi',ha⟩ := hc.some_mirror h hr hp (s.cut n-R+1)
  obtain ⟨l,hl,hl',hb⟩ := hc.some_mirror h hr hp (s.cut n+1)
  have h₁ := (s.q_le n i).mpr (by omega)
  have h₂ := (s.lt_q n l).mpr (by omega)
  have h₃ := (s.lt_q (mirrorIndex p b-n-1) (-i)).mp (by omega)
  have h₄ := (s.q_le (mirrorIndex p b-n-1) (-l)).mp (by omega)
  rw [abs_le]; omega

end Separation.Square.InfiniteJumps.Grid
