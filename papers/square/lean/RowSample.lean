import Transfer

/-! Sampling a clean horizontal edge near every index using bounded conjugate shifts. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}

def Hit (s : Stairs j) (i : ℤ) := ∃ x z : ℤ,
  Y j*i = x+P j*z ∧ s.cut (-1)+10*tick j ≤ x ∧ x < s.cut (-1)+10*tick j+margin j

def Samples (j : ℕ) (J : ℤ) := ∀ s : Stairs j, WellSpaced s →
  ∀ m, ∃ i, m ≤ i ∧ i ≤ m+J ∧ CleanRow j i ∧ Hit s i

lemma no_two {x y w : ℤ} (h : x < y) (hu : y-x < w) (hx : w ∣ x) (hy : w ∣ y) :
    False := hu.not_ge (Int.le_of_dvd (by omega) (dvd_sub hy hx))

lemma clean_triple {x y z : ℤ} (h₁ : x < y) (h₂ : y < z)
    (hw : z-x < W j) (hv : z-x < V j) :
    CleanRow j x ∨ CleanRow j y ∨ CleanRow j z := by
  unfold CleanRow
  by_contra! h
  have aux (a l : ℤ) (ha : x ≤ a) (hal : a < l) (hl : l ≤ z) :
      (¬ (W j ∣ a+1 ∧ W j ∣ l+1)) ∧ (¬ (V j ∣ a ∧ V j ∣ l)) :=
    ⟨fun u => no_two (by omega) (by omega) u.1 u.2,fun u => no_two hal (by omega) u.1 u.2⟩
  have := aux x y le_rfl h₁ h₂.le
  have := aux y z h₁.le h₂ le_rfl
  have := aux x z le_rfl (by omega) le_rfl
  tauto

theorem samples_exist : ∃ J : ℤ, 1 ≤ J ∧ ∀ᶠ j in atTop, Samples j J := by
  let ε : ℝ := 1/100000
  obtain ⟨a,ha⟩ := phase_cover (show 0 < ε/4 by unfold ε; norm_num)
  refine ⟨6*(a:ℤ)+2,by omega,?_⟩
  filter_upwards [ha,absorb_period (2*(a:ℝ)) (show 0 < ε/4 by unfold ε; norm_num),
    grid_grows_int (6*(a:ℤ)+3)] with j hh hd hw
  intro s hs m
  have hn := hs.many
  have hl := hs.len
  have hit (t : ℤ) : ∃ i, t ≤ i ∧ i ≤ t+2*a ∧ Hit s i := by
    have hp : stepPair j 1 (Y j) := .inl ⟨rfl,rfl⟩
    let v := s.cut (-1)+10*tick j+margin j-1
    obtain ⟨d,z,u,he,hb,hu,hu'⟩ := hp.cover hh hd (Y j*(t+a)) v
    rw [abs_le] at hb
    have hu'' : 200000*u ≤ P j := by
      unfold ε at hu'; exact_mod_cast (by linarith : 200000*(u:ℝ) ≤ P j)
    refine ⟨t+a+d,by omega,by omega,v-u,-z,by linarith,?_,?_⟩
    · unfold v margin; omega
    unfold v; omega
  obtain ⟨x,hx,hx',ha⟩ := hit m
  obtain ⟨y,hy,hy',hb⟩ := hit (m+2*a+1)
  obtain ⟨z,hz,hz',hc⟩ := hit (m+4*a+2)
  rcases clean_triple (j := j) (show x < y by omega) (show y < z by omega)
      (by omega) (by omega) with h|h|h
  · exact ⟨x,hx,by omega,h,ha⟩
  · exact ⟨y,by omega,by omega,h,hb⟩
  exact ⟨z,by omega,by omega,h,hc⟩

end Separation.Square.InfiniteJumps.Grid
