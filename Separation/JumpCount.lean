import Separation.JumpMesh
import Separation.JumpGlueSlopes

/-! # Counting genuine jumps and continuous downward turns separately -/
noncomputable section
namespace Separation.Square.Jump
open Set Filter Topology JumpMesh

def J (n : ℕ) := {t | Event n t}.ncard
def K (n : ℕ) := {t | Turn n t}.ncard

theorem event_finite (n : ℕ) : {t | Event n t}.Finite :=
  (breaks_finite n).subset (fun _ h => Or.inl h)

theorem turn_finite (n : ℕ) : {t | Turn n t}.Finite :=
  (breaks_finite n).subset (fun _ h => Or.inr h)

theorem J_pos {n : ℕ} : 0 < J n ↔ ∃ t, Event n t :=
  ncard_pos (event_finite n)

def Growth (r : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^((1:ℝ)/4) ≤ r n

lemma Growth.tends {r : ℕ → ℕ} (h : Growth r) : Tendsto r atTop atTop := by
  obtain ⟨c,hc,h⟩ := h
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [h,root_top.eventually (eventually_ge_atTop ((b:ℝ)/c))]
    with n hn hb
  rw [← root_eq] at hn
  have h' : (b:ℝ) ≤ r n := (div_le_iff₀ hc).mp hb |>.trans (by rwa [mul_comm])
  exact_mod_cast h'

theorem growth_max (h : Growth (fun n => J n + K n)) :
    Growth (fun n => max (J n) (K n)) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [h] with n hn
  simp only [Nat.cast_add] at hn
  rw [Nat.cast_max,le_max_iff]
  by_contra! hh
  linarith

theorem unbounded_alternative (h : Growth (fun n => J n + K n)) :
    (∀ m, ∃ n, m < J n) ∨ (∀ m, ∃ n, m < K n) := by
  by_contra! hb
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := hb
  obtain ⟨n,hn⟩ := (h.tends.eventually (eventually_gt_atTop (p+q))).exists
  exact hn.not_ge (Nat.add_le_add (hp n) (hq n))

/-- Even an infinite sparse subsequence with few turns would suffice. -/
theorem jumps_of_sparse_turns (h : Growth (fun n => J n + K n))
    (hk : ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, (K n:ℝ) ≤ δ * root n) :
    (∀ m, ∃ n ≥ m, m < J n) ∧ {n | ∃ t, Event n t}.Infinite := by
  obtain ⟨c,hc,h⟩ := h
  have ht (m : ℕ) : ∃ n ≥ m, m < J n := by
    have hs := root_top.eventually (eventually_gt_atTop ((m:ℝ)/(c/2)))
    obtain ⟨n,hk',hn,he,hs'⟩ :=
      ((hk (c/2) (by positivity)).and_eventually
        ((eventually_ge_atTop m).and (h.and hs))).exists
    rw [← root_eq,Nat.cast_add] at he
    rw [div_lt_iff₀ (by positivity : 0 < c/2)] at hs'
    have hle : (m:ℝ) < J n := by linarith
    exact ⟨n,hn,by exact_mod_cast hle⟩
  refine ⟨ht,fun hf => ?_⟩
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨n,hn,hj⟩ := ht (b+1)
  exact (Nat.not_succ_le_self b) (hn.trans (hb (J_pos.mp (Nat.zero_lt_of_lt hj))))

def scaled (n : ℕ) (d : ℝ) (s : ℝ) := 2 * value n (s*d) / (n:ℝ)^2

/-- The normalized spacings in a fixed open observation window. -/
def observed (n : ℕ) (d a b : ℝ) := Ioo a b ∩ ((fun s => s*d) ⁻¹' breaks n)

lemma observed_le (n : ℕ) {a b d : ℝ} (hd : 0 < d) :
    (observed n d a b).Finite ∧ (observed n d a b).ncard ≤ J n + K n := by
  have hi : Function.Injective (fun s : ℝ => s*d) := fun _ _ hh => mul_right_cancel₀ hd.ne' hh
  have hs : (fun s : ℝ => s*d) '' observed n d a b ⊆ breaks n := by
    rintro _ ⟨s,hs,rfl⟩
    exact hs.2
  have hf := breaks_finite n
  refine ⟨(hf.preimage hi.injOn).subset inter_subset_right,?_⟩
  have hh := ncard_le_ncard hs hf
  rw [ncard_image_of_injective _ hi,count_breaks] at hh
  exact hh

end Separation.Square.Jump
