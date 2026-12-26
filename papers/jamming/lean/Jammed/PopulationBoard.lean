import Jammed.PopulationBoardBase

/-! # Closed-band coverage for the checkerboard

The result holds along every sufficiently large population. Both
limiting densities can be retained in the target interval. The mesh
stays inside the interval, even when approximating an endpoint.
-/

noncomputable section
namespace Jammed.Population.Board
open Filter Topology

/-- The first coefficient controls both the number of widths and the
number of compulsory orientation choices. -/
def coefficient (u v : ℝ) : ℝ := min ((v-u)/4) (1/60)

/-- The second coefficient also accounts for the boundary trimming. -/
def modulus (P u v q : ℝ) : ℝ := error P u v * (3+q)

/-- In particular, the number of disks could fit on the smaller array
with all of its holes full. -/
def Mesh (L A B c C : ℝ) (n : ℕ) (M : Finset ℕ) : Prop :=
  c * Real.sqrt n ≤ (M.card:ℝ) ∧ Set.InjOn (radius L) (↑M : Set ℕ) ∧
    (∀ m ∈ M, 3 ≤ m ∧ n ≤ 23*(m-1)^2 + 4*(m-1) + 7*(m-1-1)^2 ∧
      0 < radius L m ∧ density L n m ∈ Set.Icc A B ∧ c * (n:ℝ) ≤ F m ∧
      ∃ a b : ℕ, a ≤ 6 ∧ a + b ≤ H m ∧ base m + 4*a + 7*b = n) ∧
    (∀ φ ∈ Set.Icc A B, ∃ m ∈ M, |density L n m - φ| ≤ C / Real.sqrt n)

theorem mesh_explicit {L A B : ℝ} (hL : 0 < L)
    (ha : (39/2)*Real.pi/(4*L^2) ≤ A) (hab : A < B) (hb : B ≤ 30*Real.pi/(4*L^2)) :
    let P := Real.pi / (4 * L^2)
    let u := Real.sqrt (P / B)
    let v := Real.sqrt (P / A)
    0 < coefficient u v ∧ 0 < modulus P u v (1/L) ∧
      ∀ᶠ n : ℕ in atTop, ∃ M : Finset ℕ,
        Mesh L A B (coefficient u v) (modulus P u v (1/L)) n M := by
  let P := Real.pi / (4 * L^2)
  let u := Real.sqrt (P / B)
  let v := Real.sqrt (P / A)
  have hP : 0 < P := by unfold P; positivity
  have ha' : (39/2)*P ≤ A := by unfold P; rwa [← mul_div_assoc]
  have hb' : B ≤ 30*P := by unfold P; rwa [← mul_div_assoc]
  have hA : 0 < A := by linarith only [ha',hP]
  have hB := hA.trans hab
  have hu : 0 < u := by unfold u; positivity
  have huv : u < v := root_anti hP hA hab
  have hv := hu.trans huv
  have hu2 : 1 ≤ 30*u^2 := by
    rw [show u^2 = P / B from Real.sq_sqrt (by positivity), ← mul_div_assoc]
    exact (le_div_iff₀ hB).mpr (by simpa using hb')
  have hv2 : 39*v^2 ≤ 2 := by
    rw [show v^2 = P / A from Real.sq_sqrt (by positivity), ← mul_div_assoc]
    exact (div_le_iff₀ hA).mpr (by linarith only [ha'])
  have hrate : 0 < coefficient u v :=
    lt_min (by linarith only [huv]) (by norm_num)
  have herr : 0 < error P u v := by unfold error; positivity
  have hmod : 0 < modulus P u v (1/L) := mul_pos herr (by positivity)
  refine ⟨hrate,hmod,?_⟩
  filter_upwards [eventually_ge_atTop 1, trimmed_grid hu huv (show 0 ≤ 1/L by positivity)]
    with n hn hgrid
  have hs : 0 < Real.sqrt n := by positivity
  obtain ⟨M,hcard,hsel,hcov⟩ := hgrid
  refine ⟨M,?_,(radius_strictAnti hL).injective.injOn,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le).trans hcard
  · intro m hm
    obtain ⟨hl,hr,ht⟩ := hsel m hm
    obtain ⟨hm3,hroom,hF,hfill⟩ := allocate_window hn hu hu2 hv2 hl hr
    refine ⟨hm3,hroom,radius_pos hL m,?_,?_,hfill⟩
    · rw [density_eq hL hn]
      exact profile_mem hP hA hB ht
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans hF
  · intro φ hφ
    have ht : Real.sqrt (P / φ) ∈ Set.Icc u v := root_mem hP hA hφ
    obtain ⟨m,hm,hd⟩ := hcov _ ht
    refine ⟨m,hm,?_⟩
    have hbnd := profile_bound hP hu (hsel m hm).2.2 ht
    rw [profile_sqrt hP (hA.trans_le hφ.1)] at hbnd
    rw [density_eq hL hn]
    exact hbnd.trans ((mul_le_mul_of_nonneg_left hd herr.le).trans_eq
      (by rw [← mul_div_assoc]; rfl))

/-- At least order √n radii for every sufficiently large n, simultaneously
covering the target interval and allowing a linear number of orientation
bits. The two band inequalities are weak. -/
theorem mesh_room {L A B : ℝ} (hL : 0 < L)
    (ha : (39/2)*Real.pi/(4*L^2) ≤ A) (hab : A < B) (hb : B ≤ 30*Real.pi/(4*L^2)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ M : Finset ℕ, c * Real.sqrt n ≤ (M.card:ℝ) ∧ Set.InjOn (radius L) (↑M : Set ℕ) ∧
        (∀ m ∈ M, 3 ≤ m ∧ n ≤ 23*(m-1)^2 + 4*(m-1) + 7*(m-1-1)^2 ∧
          0 < radius L m ∧ density L n m ∈ Set.Icc A B ∧ c * (n:ℝ) ≤ F m ∧
          ∃ a b : ℕ, a ≤ 6 ∧ a + b ≤ H m ∧ base m + 4*a + 7*b = n) ∧
        (∀ φ ∈ Set.Icc A B, ∃ m ∈ M, |density L n m - φ| ≤ C / Real.sqrt n) := by
  exact ⟨_,_,mesh_explicit hL ha hab hb⟩

/-- Select side indices and both filling counts along all natural populations.
Only the finite initial segment may have arbitrary values. -/
theorem limit {L φ : ℝ} (hL : 0 < L)
    (hφ : φ ∈ Set.Icc ((39/2)*Real.pi/(4*L^2)) (30*Real.pi/(4*L^2))) :
    ∃ c : ℝ, 0 < c ∧ ∃ m a b : ℕ → ℕ,
      Tendsto (fun n => density L n (m n)) atTop (𝓝 φ) ∧
      ∀ᶠ n : ℕ in atTop, 3 ≤ m n ∧
        n ≤ 23*(m n-1)^2 + 4*(m n-1) + 7*(m n-1-1)^2 ∧ 0 < radius L (m n) ∧
        density L n (m n) ∈ Set.Icc ((39/2)*Real.pi/(4*L^2)) (30*Real.pi/(4*L^2)) ∧
        c * (n:ℝ) ≤ F (m n) ∧ a n ≤ 6 ∧ a n + b n ≤ H (m n) ∧
        base (m n) + 4*a n + 7*b n = n := by
  let A := (39/2)*Real.pi/(4*L^2)
  let B := 30*Real.pi/(4*L^2)
  have hab : A < B := by
    unfold A B
    apply div_lt_div_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_right (by norm_num) Real.pi_pos
  obtain ⟨c,C,hc,_,hmesh⟩ := mesh_room hL le_rfl hab le_rfl
  obtain ⟨N,hN⟩ := eventually_atTop.mp hmesh
  have pick : ∀ n : ℕ, ∃ i j k : ℕ, N ≤ n →
      |density L n i - φ| ≤ C / Real.sqrt n ∧ 3 ≤ i ∧
      n ≤ 23*(i-1)^2 + 4*(i-1) + 7*(i-1-1)^2 ∧ 0 < radius L i ∧
      density L n i ∈ Set.Icc A B ∧ c * (n:ℝ) ≤ F i ∧ j ≤ 6 ∧ j + k ≤ H i ∧
      base i + 4*j + 7*k = n := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨M,_,_,hsel,hcov⟩ := hN n hn
      obtain ⟨i,hi,hd⟩ := hcov φ hφ
      obtain ⟨hm3,hroom,hpos,hI,hF,j,k,hj,hH,hpop⟩ := hsel i hi
      exact ⟨i,j,k,fun _ => ⟨hd,hm3,hroom,hpos,hI,hF,hj,hH,hpop⟩⟩
    · exact ⟨0,0,0,fun h => (hn h).elim⟩
  obtain ⟨m,h₁⟩ := Classical.axiomOfChoice pick
  obtain ⟨a,h₂⟩ := Classical.axiomOfChoice h₁
  obtain ⟨b,h₃⟩ := Classical.axiomOfChoice h₂
  refine ⟨c,hc,m,a,b,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε hε
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1,
      eventually_sqrt_mul (show 0 < ε/2 by positivity) C] with n hn hn' hs
    rw [Real.dist_eq]
    exact ((h₃ n hn).1.trans ((div_le_iff₀ (by positivity : 0 < Real.sqrt n)).mpr hs)).trans_lt
      (half_lt_self hε)
  · exact (eventually_ge_atTop N).mono fun n hn => (h₃ n hn).2

end Jammed.Population.Board
