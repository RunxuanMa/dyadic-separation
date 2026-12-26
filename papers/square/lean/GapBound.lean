import Rounding

/-! Empty rounded windows rule out long gaps between consecutive cuts. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {B D ε b : ℝ} {s : Stairs j}

lemma y_size (hj : 3 ≤ j) :
    275/1000 * (P j:ℝ) ≤ Y j ∧ (Y j:ℝ) ≤ 276/1000 * P j := by
  have hp := real_period j
  have h₁ := mul_lt_mul_of_pos_right (y_range hj).1 hp
  have h₂ := mul_lt_mul_of_pos_right (y_range hj).2 hp
  rw [mul_assoc,mul_comm (rate j),mul_rate hj,mul_one] at h₁ h₂
  constructor <;> linarith

lemma y_positive (hj : 3 ≤ j) : 0 < Y j := by
  exact_mod_cast (by linarith [(y_size hj).1,real_period j] : (0:ℝ) < Y j)

lemma Cyclic.absolute (h : Cyclic (P j) f) : Cyclic (P j) (fun i => |f i|) := by
  intro i t hh; dsimp; rw [h _ _ hh]

lemma Cyclic.translate (h : Cyclic (P j) f) (a : ℤ) : Cyclic (P j) (fun i => f (i+a)) := by
  intro i t hh
  exact h _ _ (by rwa [add_sub_add_right_eq_sub])

def Gaps (s : Stairs j) (ε : ℝ) : Prop :=
  ∀ n, (s.cut (n+1):ℝ)-s.cut n ≤ Y j+ε*P j

lemma Rounded.gaps (hr : Rounded p f b s ε) (h : Challenger p B f)
    (hh : phaseMass j (shortFall p f) ≤ ε*P j) (he : 0 < ε) : Gaps s ε := by
  intro n
  let l := s.cut (n+1)-s.cut n-Y j
  have hp := real_period j
  suffices (l:ℝ) ≤ ε*P j by
    unfold l at this; rw [Int.cast_sub,Int.cast_sub] at this; linarith
  by_cases hl : 0 < l
  · have hy := y_positive h.size
    have hu : l ≤ P j := by
      have h₁ := s.cut_mono (show n+1 ≤ n+4 by omega)
      rw [s.cut_four] at h₁
      unfold l; omega
    let m := s.cut n+1
    let r := remMass p f b s
    have ha (i : ℤ) (hi : i ∈ residues l) :
        p.A ≤ |r (m+i+Y j)|+|r (m+i)|+shortFall p f (m+i) := by
      rw [mem_res] at hi
      unfold l at hi
      have hq : s.q (m+i+Y j) = n+1 := s.slab (by unfold m; omega) (by unfold m; omega)
      have hq' : s.q (m+i) = n+1 := s.slab (by unfold m; omega) (by unfold m; omega)
      have hw := remMass_window p f b s (m+i)
      rw [hq,hq'] at hw
      unfold shortFall r
      linarith [minus_deficit (win p f (m+i)),le_abs_self (remMass p f b s (m+i+Y j)),
        neg_le_abs (remMass p f b s (m+i))]
    have hs := sum_le_sum ha
    rw [sum_const,nsmul_eq_mul,res_card hl,sum_add_distrib,sum_add_distrib] at hs
    have hx : Cyclic (P j) (fun i => |r i|) := (remMass_per h.size p h.per b s).absolute
    have h₁ := segment_dom (hx.translate (Y j)) (fun _ => abs_nonneg _) m hu
    have h₂ := (segment_dom hx (fun _ => abs_nonneg _) m hu).trans hr.error
    have h₃ := (segment_dom (h.per.shortFall p) (fun _ => deficit_nn _) m hu).trans hh
    unfold phaseMass segment at h₁
    rw [sum_shift (p_pos j) hx] at h₁
    have h₄ : ∑ i ∈ residues (P j), |r i| ≤ ε*P j := hr.error
    unfold segment at h₂ h₃
    have hl' : (0:ℝ) < l := by exact_mod_cast hl
    dsimp only at h₁ h₂
    linarith [mul_le_mul_of_nonneg_left p.amp.1 hl'.le]
  exact le_trans (by exact_mod_cast le_of_not_gt hl : (l:ℝ) ≤ 0) (by positivity)

lemma Gaps.lower (hg : Gaps s ε) (n : ℤ) :
    (P j:ℝ) - 3*((Y j:ℝ)+ε*P j) ≤ (s.cut (n+1):ℝ)-s.cut n := by
  have he := congrArg (Int.cast (R := ℝ)) (s.cut_four n)
  rw [Int.cast_add] at he
  have a := hg (n+1)
  have b := hg (n+2)
  have c := hg (n+3)
  rw [show n+1+1=n+2 by ring] at a
  rw [show n+2+1=n+3 by ring] at b
  rw [show n+3+1=n+4 by ring] at c
  linarith

lemma Gaps.separated (hg : Gaps s ε) (hj : 3 ≤ j) (he : ε ≤ 1/1000) (n : ℤ) :
    169*(P j) ≤ 1000*(s.cut (n+1)-s.cut n) ∧
    1000*(s.cut (n+1)-s.cut n) ≤ 277*P j := by
  have h₁ := mul_le_mul_of_nonneg_right he (real_period j).le
  have h₂ := (y_size hj).2
  have h₃ : 169*(P j:ℝ) ≤ 1000*((s.cut (n+1):ℝ)-s.cut n) ∧
      1000*((s.cut (n+1):ℝ)-s.cut n) ≤ 277*P j := by
    constructor <;> linarith [hg.lower n,hg n]
  exact_mod_cast h₃

theorem rounded_gaps (hb : 100 ≤ B) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
      expense p f ≤ D → ∃ (b : ℝ) (s : Stairs j), Rounded p f b s ε ∧ Gaps s ε := by
  filter_upwards [rounding hb D he,short_fall_small hb he] with j hr hh
  intro p f h hd
  obtain ⟨b,s,hs⟩ := hr p f h hd
  exact ⟨b,s,hs,hs.gaps h (hh p f h) he⟩

end Separation.Square.InfiniteJumps.Grid
