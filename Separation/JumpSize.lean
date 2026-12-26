import Separation.JumpHall
import Separation.Characterizations

/-! # A uniform bound on a single jump of the square optimum -/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Finset Filter Topology
open scoped Classical
variable {V : Type} [Fintype V] {x y : V → Plane} {t : ℝ}

lemma strict_trace (ht : 0 < t) (hx : ∀ i, Inside (x i))
    (hd : ∀ i j, i ≠ j → t < ‖x i-x j‖) : x ∈ Trace N B (t^2) := by
  have hu : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → t^2+h ≤ ‖x i-x j‖^2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => (h e).elim
    have a : 0 < ‖x i-x j‖^2-t^2 := by nlinarith [hd i j e]
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [h0.eventually_lt_const a] with h hh
    intro _
    linarith
  have h0 : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hf⟩ := (h0.and hu).exists
  exact mem_trace_of_positive _ _ _ _ hh ⟨hf,fun i => inside_iff.mp (hx i)⟩

/-- Every feasible tuple has a strict competitor of mean displacement
at most 12t. The competitor need not be in its connected component. -/
theorem transport (ht : 0 < t) (hx : x ∈ levelAt N B t)
    (room : ∃ s : ℝ, t < s ∧ (levelAt (V := V) N B s).Nonempty) :
    ∃ y : V → Plane, (∀ i, Inside (y i)) ∧ (∀ i j, i ≠ j → t < ‖y i-y j‖) ∧
      ∑ i, ‖x i-y i‖ ≤ 12*t*(Fintype.card V:ℝ) := by
  obtain ⟨s,hs,w,hw⟩ := room
  have xb (i) : Inside (x i) := inside_iff.mpr (hx.2 i)
  have wb (i) : Inside (w i) := inside_iff.mpr (hw.2 i)
  have ws (i j) (h : i ≠ j) : t < ‖w i-w j‖ := by
    nlinarith [hw.1 _ _ h,norm_nonneg (w i-w j)]
  by_cases h : t ≤ 1/6
  · have xs (i j) (e : i ≠ j) : t ≤ ‖x i-x j‖ := by
      nlinarith [hx.1 _ _ e,norm_nonneg (x i-x j)]
    obtain ⟨D,y,hD,hy,hsep⟩ := cut ht h xb xs
    obtain ⟨P,hP,hm⟩ := largest ht
    obtain ⟨f,hf,hr⟩ := representatives ht hP hm (fits ht hm w wb ws)
      D y (fun i hi => (hy i hi).1) hsep
    have fb (i) := hP.1 _ (hr i).1
    refine ⟨f,fb,fun i j hij => hP.2 _ (hr i).1 _ (hr j).1 (hf.ne hij),?_⟩
    calc
      _ ≤ ∑ i, (5/4*t + 2*(if i ∈ D then (1:ℝ) else 0)) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i ∈ D
        · rw [if_pos hi]; linarith [diameter (xb i) (fb i)]
        rw [if_neg hi]
        linarith [norm_sub_le_norm_sub_add_norm_sub (x i) (y i) (f i),
          (hy i hi).2, (hr i).2 hi]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_boole,
          show univ.filter (· ∈ D) = D by ext;simp]
        linarith
  refine ⟨w,wb,ws,?_⟩
  calc
    _ ≤ ∑ _i : V, 12*t := sum_le_sum fun i _ => by linarith [diameter (xb i) (wb i)]
    _ = _ := by simp [mul_comm]

/-- The diagonal contributes zero, so each displacement occurs 2(n-1) times. -/
lemma score_change (x y : V → Plane) :
    score (allPairs V) x - score (allPairs V) y ≤
      2*((Fintype.card V:ℝ)-1) * ∑ i, ‖x i-y i‖ := by
  let d i := ‖x i-y i‖
  rw [score_all,score_all,← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, (d i + d j - if j = i then 2*d i else 0) := by
      apply sum_le_sum
      intro i _
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro j _
      by_cases he : j = i
      · subst j; simp; linarith
      rw [if_neg he]
      have eh := norm_sub_le_norm_sub_add_norm_sub (y i) (y j) (x j)
      rw [norm_sub_rev (y j)] at eh
      unfold d
      linarith [norm_sub_le_norm_sub_add_norm_sub (x i) (y i) (x j)]
    _ = _ := by
      simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
        sum_ite_eq', mem_univ, if_true,← mul_sum]
      change _ = 2*((Fintype.card V:ℝ)-1) * ∑ i, d i
      ring

/-- Right limit of the optimum with each pair counted once. -/
def right (n : ℕ) (t : ℝ) : ℝ :=
  maximumScore (allPairs (Fin n)) (Trace N B (t^2)) / 2

def drop (n : ℕ) (t : ℝ) : ℝ := value n t - right n t

variable {n : ℕ}
def Room (n : ℕ) (t : ℝ) : Prop :=
  ∃ s : ℝ, t < s ∧ (levelAt (V := Fin n) N B s).Nonempty

theorem right_limit (hn : 2 ≤ n) (ht : 0 < t) (hr : Room n t) :
    Tendsto (fun h => value n (t+h)) (𝓝[>] 0) (𝓝 (right n t)) :=
  (right_trace_value (zero_eligible (Fin n) (by simpa)) ht.le hr).div_const 2

theorem drop_bound (hn : 2 ≤ n) (ht : 0 < t) (hr : Room n t) :
    0 ≤ drop n t ∧ 2 * drop n t ≤ 24*t*(n:ℝ)*(n-1:ℝ) := by
  have hc := (square_compact (Fin n)).of_isClosed_subset (isClosed_level N B (t^2) 0)
    (level_subset_zero t)
  obtain ⟨s,hs,w,hw⟩ := hr
  have hne : (levelAt (V := Fin n) N B t).Nonempty := ⟨w,nested ht.le hs.le hw⟩
  obtain ⟨⟨x,hx,he⟩,hm⟩ := attained (allPairs (Fin n)) hc hne
  obtain ⟨y,hy,hd,hdist⟩ := transport ht hx ⟨s,hs,w,hw⟩
  have hy' := strict_trace ht hy hd
  obtain ⟨⟨z,hz,he'⟩,hm'⟩ := attained (allPairs (Fin n)) (isCompact_trace N B _ hc) ⟨y,hy'⟩
  have h1 := hm z (trace_subset_level _ _ _ hz)
  have h2 := hm' y hy'
  have h3 := score_change x y
  rw [Fintype.card_fin] at h3 hdist
  have nn : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh := h3.trans (mul_le_mul_of_nonneg_left hdist (by linarith))
  unfold drop right value best levelAt
  constructor <;> linarith

theorem mean_drop (hn : 2 ≤ n) (ht : 0 < t) (hr : Room n t) :
    0 ≤ 2 * drop n t / ((n:ℝ)*(n-1:ℝ)) ∧
    2 * drop n t / ((n:ℝ)*(n-1:ℝ)) ≤ 24*t := by
  have nn : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ)*(n-1:ℝ) := mul_pos (by linarith) (by linarith)
  obtain ⟨hl,hu⟩ := drop_bound hn ht hr
  exact ⟨div_nonneg (by linarith) hpos.le,(div_le_iff₀ hpos).mpr (by linarith)⟩

end Separation.Square.Jump
