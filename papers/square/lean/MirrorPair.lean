import CutCost

/-! A near-horizontal pair and its reflection use four distinct centers. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}
variable {R n : ℤ} {C : ℝ}

lemma away_twice {m : ℤ} (hm : Away (V j) m (R+5)) (z a : ℤ) :
    ¬ |2*m+P j*z+X j*a| ≤ 2*R+2 := by
  intro hh
  have ht := hm (-(W j*z+(L j:ℤ)*a))
  have he : 2*m+P j*z+X j*a = 2*(m-(-(W j*z+(L j:ℤ)*a))*V j) := by
    rw [area,hor_step]; ring
  rw [he,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at hh
  omega

def PairedCuts (s : Stairs j) (R n z : ℤ) : Prop :=
  |s.cut (n+1)-(s.cut n+X j)| ≤ R ∧
  |s.cut (n+3)+P j*z-(-1-s.cut n)| ≤ R ∧
  |s.cut (n+2)+P j*z-(-1-s.cut (n+1))| ≤ R

lemma FourCuts.paired (hc : FourCuts p f b s R) (h : Challenger p B f)
    (hr : 1 ≤ R) (hp : R ≤ P j) (ha : ∀ n, Away (V j) (s.cut n) (R+5)) :
    ∃ n z, PairedCuts s R n z := by
  obtain ⟨n,hn⟩ := hc.reach
  have hu := hc.upper n
  have hh := hc.mirror h hr hp n
  have hk := hc.mirror h hr hp (n+1)
  let w := mirrorIndex p b-2*n-1
  let z := w/4
  have h₁ : mirrorIndex p b-n-1 = n+w%4+4*z := by unfold z w; omega
  have h₂ : mirrorIndex p b-(n+1)-1 = n+w%4-1+4*z := by unfold z w; omega
  rw [h₁,s.cut_period] at hh
  rw [h₂,s.cut_period] at hk
  have he : w%4=0 ∨ w%4=1 ∨ w%4=2 ∨ w%4=3 := by omega
  rcases he with e|e|e|e
  · rw [e,add_zero,abs_le] at hh
    exact False.elim (away_twice (ha n) z 0 (by rw [abs_le,mul_zero]; omega))
  · rw [e,abs_le] at hh
    exact False.elim (away_twice (ha n) z 1 (by rw [abs_le,mul_one]; omega))
  · rw [e,show n+2-1=n+1 by ring,abs_le] at hk
    exact False.elim (away_twice (ha (n+1)) z 0 (by rw [abs_le,mul_zero]; omega))
  rw [e] at hh hk
  rw [show n+3-1=n+2 by ring] at hk
  exact ⟨n,z,by rw [abs_le]; omega,hh,hk⟩

def baseIndex (s : Stairs j) (n z : ℤ) := s.cut n+P j/2*(z+1)

lemma PairedCuts.arc {z : ℤ} (h : PairedCuts s R n z) (hr : 1 ≤ R)
    (hu : ∀ n, s.cut (n+1)-s.cut n ≤ X j+R) :
    P j-3*X j-5*R ≤ 2*baseIndex s n z ∧ 2*baseIndex s n z ≤ X j+5*R := by
  have h₁ := hu n
  have h₂ := hu (n+1)
  have h₃ := hu (n+2)
  have h₄ := hu (n+3)
  rw [show n+1+1=n+2 by ring] at h₂
  rw [show n+2+1=n+3 by ring] at h₃
  rw [show n+3+1=n+4 by ring,s.cut_four] at h₄
  have he : 2*baseIndex s n z = 2*s.cut n + P j*z + P j := by
    unfold baseIndex
    linarith [congrArg (fun a => a*(z+1)) (twice_half j)]
  rw [he]; have hh := abs_le.mp h.2.1
  omega

end Separation.Square.InfiniteJumps.Grid
