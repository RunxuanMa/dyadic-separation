import Separation.Halfspaces
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Exact ambient halfspaces of the path polytope and their tangent tests -/
noncomputable section
namespace Separation.Path
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {F : Type} {d i j k : ℕ} {n : F → Space d} {b : F → ℝ}

def Represents (n : F → Space d) (b : F → ℝ) :=
  ∀ y, y ∈ poly d ↔ ∀ f, b f ≤ ⟪n f,y⟫

theorem wall_exists (d : ℕ) :
    ∃ (F : Type) (_ : Fintype F) (n : F → Space d) (b : F → ℝ), Represents n b := by
  let p : Label d → Space d × ℝ := fun i => (point d i,1)
  obtain ⟨S,hS⟩ := cut_span p univ
  let fn := fun a : S => (a.val.comp (LinearMap.inl ℝ (Space d) ℝ)).toContinuousLinearMap
  let n := fun a : S => (InnerProductSpace.toDual ℝ (Space d)).symm (fn a)
  let b := fun a : S => -(a.val (0,1))
  have he (a : S) (x : Space d) : b a ≤ ⟪n a,x⟫ ↔ 0 ≤ a.val (x,1) := by
    unfold n b
    rw [InnerProductSpace.toDual_symm_apply]
    change -a.val (0,1) ≤ a.val (x,0) ↔ _
    rw [show (x,(1:ℝ)) = (x,0)+(0,1) by simp,map_add]
    constructor <;> intro h <;> linarith
  have hp (w : Label d → ℝ) : ∑ i, w i • p i = (∑ i, w i • point d i,∑ i, w i) := by
    ext <;> simp [p,Prod.fst_sum,Prod.snd_sum]
  refine ⟨S,inferInstance,n,b,fun x => ?_⟩
  constructor
  · intro hx a
    obtain ⟨w,hw,h1,h2⟩ := decompose hx
    exact (he a x).mpr ((hS _).mp ⟨w,fun i _ => hw i,by rw [hp,h1,h2]⟩ _ a.property)
  intro h
  obtain ⟨w,hw,hc⟩ := (hS (x,1)).mpr (fun a ha => (he ⟨a,ha⟩ x).mp (h _))
  rw [hp] at hc
  obtain ⟨h1,h2⟩ := Prod.mk.inj hc
  rw [← h1]
  exact (convex_convexHull ℝ _).sum_mem hw h2
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range.mpr ⟨i,rfl⟩))

lemma short_ray [Fintype F] (H : Represents n b) (a : Site d) {v : Space d}
    (hv : ∀ f, ⟪n f,base d a⟫ = b f → 0 ≤ ⟪n f,v⟫) :
    ∃ t : ℝ, 0 < t ∧ base d a + t • v ∈ poly d := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ f, b f ≤ ⟪n f,base d a + t • v⟫ := by
    apply eventually_all.mpr
    intro f
    by_cases e : ⟪n f,base d a⟫ = b f
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [inner_add_right,real_inner_smul_right,e]
      exact le_add_of_nonneg_right (mul_nonneg (le_of_lt (show 0 < t from ht)) (hv _ e))
    have hh := lt_of_le_of_ne ((H _).mp (vertex_mem (Nat.le_of_lt_succ a.isLt)) f) (Ne.symm e)
    have hc : Continuous (fun t : ℝ => ⟪n f,base d a+t • v⟫) := by fun_prop
    have h0 : b f < ⟪n f,base d a+(0:ℝ) • v⟫ := by simpa using hh
    exact ((hc.tendsto 0).eventually_const_lt h0).filter_mono nhdsWithin_le_nhds |>.mono
      fun _ h => h.le
  obtain ⟨t,ht,he⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and h).exists
  exact ⟨t,ht,(H _).mpr he⟩

lemma edge_velocity (H : Represents n b) (hd : 2 ≤ d) (a : Site d)
    (f : F) (hf : ⟪n f,base d a⟫ = b f) : 0 ≤ ⟪n f,dir d a⟫ := by
  have h := (H _).mp (face_segment hd (Nat.le_of_lt_succ a.isLt) (eps_props hd).1.le le_rfl) f
  rw [inner_add_right,real_inner_smul_right] at h
  exact nonneg_of_mul_nonneg_right (by linarith [show ⟪n f,vertex d a⟫ = b f from hf])
    (eps_props hd).1

end Separation.Path
