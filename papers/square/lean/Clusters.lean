import Flat

/-! First-moment bounds for two reflected pairs of concentrated increments. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ}

def represents (j : ℕ) (i z : ℤ) := P j ∣ z-i ∨ P j ∣ z-(-1-i)

lemma represented (p : Params j) {i z : ℤ} (h : represents j i z) :
    aboveMin p z = aboveMin p i := by
  unfold aboveMin
  rcases h with h|h
  · rw [cost_cyclic p _ _ h]
  rw [cost_cyclic p _ _ h,cost_reflect]

def weightedCost (p : Params j) (u : ℤ → ℝ) :=
  ∑ i ∈ residues (P j), u i * aboveMin p i

/-- One nonnegative cluster on the quotient by reflection. The lift can
choose either reflected representative independently at each index. -/
def Cluster (p : Params j) (B : ℝ) (m : ℤ) (u : ℤ → ℝ) : Prop :=
  (∀ i ∈ residues (P j), 0 ≤ u i) ∧
  (∑ i ∈ residues (P j), u i) = 2*p.A ∧
  ∃ r : ℤ → ℤ, (∀ i ∈ residues (P j), represents j i (r i)) ∧
    ∑ i ∈ residues (P j), u i * |((r i-m:ℤ):ℝ)| ≤ B

/-- The two clusters and the residual of the normalized positive masses. -/
def Localized (p : Params j) (B : ℕ) (f : ℤ → ℝ) : Prop :=
  ∃ m : ℤ, P j-3*X j-B ≤ 2*m ∧ 2*m ≤ X j+B ∧
  ∃ u v : ℤ → ℝ, Cluster p B m u ∧ Cluster p B (m+X j) v ∧
    (P j:ℝ)*(∑ i ∈ residues (P j), |density p f i - u i - v i|) ≤ B

lemma Cluster.lower {p : Params j} {B ε : ℝ} {m : ℤ} {u : ℤ → ℝ} (h : Cluster p B m u)
    (he : 0 ≤ ε) (hd : ∀ z : ℤ, aboveMin p m - aboveMin p z ≤ |((z-m:ℤ):ℝ)| * ε) :
    2*p.A*aboveMin p m - weightedCost p u ≤ B*ε := by
  obtain ⟨hu,hs,r,hr,hb⟩ := h
  apply le_trans _ (mul_le_mul_of_nonneg_right hb he)
  rw [← hs,weightedCost,sum_mul,← sum_sub_distrib,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub,mul_assoc,← represented p (hr i hi)]
  exact mul_le_mul_of_nonneg_left (hd _) (hu _ hi)

lemma Cluster.coarse (hj : 3 ≤ j) {p : Params j} {B : ℝ} {m : ℤ} {u : ℤ → ℝ}
    (h : Cluster p B m u) : 2*p.A*aboveMin p m - weightedCost p u ≤ B*3200 := by
  apply h.lower (by norm_num)
  intro z
  have hh := cost_dist hj p m (z-m)
  rw [add_sub_cancel] at hh
  unfold aboveMin; linarith [(abs_le.mp hh).1]

lemma weightedCost_error {p : Params j} {ε B : ℝ} (he : 0 ≤ ε)
    (hs : ∀ i : ℤ, aboveMin p i ≤ ε*P j) {g u v : ℤ → ℝ}
    (hb : (P j:ℝ)*(∑ i ∈ residues (P j), |g i-u i-v i|) ≤ B) :
    weightedCost p u + weightedCost p v - weightedCost p g ≤ B*ε := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hb he)
  rw [weightedCost,weightedCost,weightedCost,← sum_add_distrib,← sum_sub_distrib,mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hh := mul_le_mul (neg_le_abs (g i-u i-v i)) (hs i)
    (aboveMin_nn p i) (abs_nonneg _)
  linarith

def expense (p : Params j) (f : ℤ → ℝ) := weightedCost p (density p f)

theorem expense_eq (hj : 3 ≤ j) (p : Params j) {f : ℤ → ℝ} (hf : Cyclic (P j) f)
    (ho : ∀ z, f (-z) = -f z) :
    expense p f = 4*p.A * (-(k j:ℝ) * work (ref j) (pack j p.t f) - bottom p) := by
  simp only [expense,weightedCost,aboveMin,mul_sub,sum_sub_distrib,← sum_mul,
    signed_expansion hj p hf ho,density_sum hj p hf]

def CheapPair (p : Params j) (f : ℤ → ℝ) : Prop :=
  ∃ m e : ℤ, 0 ≤ e ∧ Away (W j) m (e+45) ∧ Safe j m 80 ∧
    P j-3*X j-e ≤ 2*m ∧ 2*m ≤ X j+e ∧
    2*p.A*(aboveMin p m+aboveMin p (m+X j)) - expense p f ≤ 1/10

theorem above_threshold : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop,
    ∀ (p : Params j) (f : ℤ → ℝ), C ≤ expense p f → CheapPair p f := by
  obtain ⟨A,ha,h⟩ := bounded_pair
  refine ⟨20*A,by positivity,?_⟩
  filter_upwards [h] with j hh
  intro p f hf
  obtain ⟨m,hs,hl,hu,hc⟩ := hh p
  refine ⟨m,0,le_rfl,fun a => le_trans (by decide) (hs.1 a),hs,by omega,by omega,?_⟩
  have ht : 0 ≤ 2*p.A := by linarith [p.amp.1]
  linarith [mul_le_mul_of_nonneg_left hc ht,
    mul_le_mul_of_nonneg_right p.amp.2 ha]

theorem localized_pair (C : ℝ) (B : ℕ) : ∀ᶠ j in atTop,
    ∀ (p : Params j) (f : ℤ → ℝ), expense p f ≤ C → Localized p B f → CheapPair p f := by
  let ε := 1/(100*((B:ℝ)+1))
  let D := C + 6400*(B:ℝ)+1
  have he : 0 < ε := by unfold ε; positivity
  have hb : (B:ℝ)*ε ≤ 1/100 := by
    unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [eventually_ge_atTop 3,aboveMin_small he,min_flat D he,
    min_safe D (B+80)] with j hj hs hh hf
  rintro p f ht ⟨m,hl,hu,u,v,hu',hv',hr⟩
  have hr' := weightedCost_error he.le (hs p) hr
  change weightedCost p u + weightedCost p v - expense p f ≤ (B:ℝ)*ε at hr'
  have hn := aboveMin_nn p m
  have hn' := aboveMin_nn p (m+X j)
  have hc : aboveMin p m + aboveMin p (m+X j) ≤ D := by
    have he' : 1 ≤ 2*p.A := by linarith [p.amp.1]
    unfold D
    linarith [hu'.coarse hj,hv'.coarse hj,mul_le_mul_of_nonneg_right he' (add_nonneg hn hn')]
  have hm := hf p m (by linarith)
  refine ⟨m,B,by omega,fun a => le_trans (by omega) (hm.1 a),
    ⟨fun a => le_trans (by omega) (hm.1 a),fun a => le_trans (by omega) (hm.2 a)⟩,
    hl,hu,?_⟩
  have h₁ := hu'.lower he.le fun z => hh p m z (by linarith)
  have h₂ := hv'.lower he.le fun z => hh p (m+X j) z (by linarith)
  linarith

end Separation.Square.InfiniteJumps.Grid
