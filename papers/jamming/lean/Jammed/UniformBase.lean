import Jammed.Refinement
import Jammed.PopulationRoot

/-! # Entropy as a function of physical density

The rate is the explicit checkerboard rate expressed in physical
coordinates. Its minimum on any closed subinterval is attained.
-/

noncomputable section
namespace Jammed.Plane.Uniform
open Filter Topology Refinement Jammed.Population Jammed.Population.Entropy

def average (φ : ℝ) := (2*φ/kappa-39)/3
def value (φ : ℝ) := diskRate (average φ)
def minimum (a b : ℝ) := sInf (value '' Set.Icc a b)

def chart (n m p : ℕ) := coord (1/L) (Real.sqrt n) (m,p)
def extra (n m p : ℕ) := n - (Board.base m + E m p)

theorem lower_eq : lower = (39/2)*kappa := by rw [kappa,← mul_div_assoc]; rfl
theorem upper_eq : upper = 30*kappa := by rw [kappa,← mul_div_assoc]; rfl
theorem target_eq (x : ℝ) : target L x = (39+3*x)/2*kappa := by
  rw [kappa,← mul_div_assoc]
  rfl

theorem average_target (x : ℝ) : average (target L x) = x := by
  have h := kappa_pos
  rw [average,target_eq]
  field_simp
  ring

theorem average_inside {φ : ℝ} (h : φ ∈ Set.Ioo lower upper) :
    average φ ∈ Set.Ioo (0:ℝ) 7 := by
  obtain ⟨hl,hu⟩ := h
  rw [lower_eq] at hl
  rw [upper_eq] at hu
  unfold average
  have hp := kappa_pos
  constructor <;> field_simp <;> linarith only [hl,hu]

theorem target_inside {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 7) :
    target L x ∈ Set.Ioo lower upper := by
  rw [target_eq,lower_eq,upper_eq]
  constructor <;> apply mul_lt_mul_of_pos_right _ kappa_pos <;> linarith only [hx.1,hx.2]

theorem continuous_value : ContinuousOn value (Set.Ioo lower upper) := by
  have ha : Continuous average :=
    (((continuous_const.mul continuous_id).div_const _).sub continuous_const).div_const _
  exact continuous_diskRate.comp ha.continuousOn
    (fun _ h => Set.Ioo_subset_Icc_self (average_inside h))

theorem minimum_attained {a b : ℝ} (ha : lower < a) (hab : a ≤ b) (hb : b < upper) :
    ∃ φ ∈ Set.Icc a b, value φ = minimum a b ∧ ∀ y ∈ Set.Icc a b, value φ ≤ value y := by
  have hsub : Set.Icc a b ⊆ Set.Ioo lower upper :=
    fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  obtain ⟨φ,hφ,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab)
    (continuous_value.mono hsub)
  have hlow : IsLeast (value '' Set.Icc a b) (value φ) := by
    refine ⟨⟨φ,hφ,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmin hy
  exact ⟨φ,hφ,hlow.csInf_eq.symm,fun _ hy => hmin hy⟩

theorem minimum_pos {a b : ℝ} (ha : lower < a) (hab : a ≤ b) (hb : b < upper) :
    0 < minimum a b := by
  obtain ⟨φ,hφ,he,_⟩ := minimum_attained ha hab hb
  rw [← he]
  exact positive_diskRate (Set.Ioo_subset_Icc_self
    (average_inside ⟨ha.trans_le hφ.1,hφ.2.trans_lt hb⟩))

theorem average_profile {t : ℝ} (ht : 0 < t) :
    average (profile kappa t) = (2/t^2-39)/3 := by
  have hp := kappa_pos
  rw [average,profile]
  field_simp

end Jammed.Plane.Uniform
