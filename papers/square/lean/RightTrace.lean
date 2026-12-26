import Orbit
import Separation.JumpCount

/-!
A certificate for a genuine jump, using the project's actual square optimum.
The comparison point at spacing t may depend on the strict competitor.
-/

noncomputable section
namespace Separation.Square.InfiniteJumps
open Geometry Distance Jump Filter Topology

abbrev Config (n : ℕ) := Fin n → Plane

variable {n : ℕ} {s t ε : ℝ}

def total (x : Config n) := score (allPairs (Fin n)) x / 2

def Fits (t : ℝ) (x : Config n) : Prop := x ∈ levelAt N B t

def Above (t : ℝ) (x : Config n) : Prop := ∃ s : ℝ, t < s ∧ Fits s x

def Advantage (n : ℕ) (t ε : ℝ) : Prop :=
  ∀ y : Config n, Above t y → ∃ x : Config n, Fits t x ∧ ε ≤ total x - total y

theorem total_le_value {x : Config n} (hx : Fits t x) : total x ≤ value n t := by
  have hc := (square_compact (Fin n)).of_isClosed_subset (isClosed_level N B (t^2) 0)
    (level_subset_zero t)
  have h := (attained (allPairs (Fin n)) hc ⟨x,hx⟩).2 x hx
  exact div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)

theorem drop_of_advantage (hn : 2 ≤ n) (ht : 0 < t) (hr : Room n t)
    (gap : Advantage n t ε) : ε ≤ drop n t := by
  have htend := right_limit hn ht hr
  obtain ⟨s,hs,w,hw⟩ := hr
  have hlim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hup : ∀ᶠ h : ℝ in 𝓝[>] 0, value n (t+h) ≤ value n t - ε := by
    have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    filter_upwards [hp, hlim.eventually_lt_const (sub_pos.mpr hs)] with h hh hl
    have hc := (square_compact (Fin n)).of_isClosed_subset
      (isClosed_level N B ((t+h)^2) 0) (level_subset_zero (t+h))
    have hw' : Fits (t+h) w := nested (by linarith) (show t+h ≤ s by linarith) hw
    obtain ⟨y,hy,he⟩ := (attained (allPairs (Fin n)) hc ⟨w,hw'⟩).1
    obtain ⟨x,hx,hxy⟩ := gap y ⟨t+h, by linarith, hy⟩
    have hv : total y = value n (t+h) := congrArg (· / 2) he
    linarith [total_le_value hx]
  unfold drop
  linarith [le_of_tendsto htend hup]

theorem event_of_advantage (hn : 2 ≤ n) (ht : 0 < t) (hr : Room n t)
    (he : 0 < ε) (gap : Advantage n t ε) :
    Event n t ∧ ε ≤ drop n t := by
  have h := drop_of_advantage hn ht hr gap
  exact ⟨⟨ht,hr,he.trans_le h⟩, h⟩

def target (j : ℕ) : ℝ := 1 / (100 * k j : ℝ)

theorem target_pos (j : ℕ) : 0 < target j := by
  have h : 0 < k j := by have := lower j; omega
  unfold target
  positivity

/-- A counterexample to the pointwise comparison in InfiniteJumps (3). -/
def Challenger (j : ℕ) (t : ℝ) (y : Config (population j)) : Prop :=
  Above t y ∧ ∀ x : Config (population j), Fits t x → total x - total y < target j

theorem no_challenger_iff (j : ℕ) (t : ℝ) :
    (¬ ∃ y, Challenger j t y) ↔ Advantage (population j) t (target j) := by
  unfold Challenger Advantage
  push Not
  rfl

theorem jumps_of_no_challengers {ts : ℕ → ℝ}
    (inside : ∀ᶠ j in atTop, 0 < ts j ∧ Room (population j) (ts j))
    (win : ∀ᶠ j in atTop, ¬ ∃ y, Challenger j (ts j) y) :
    ∀ᶠ j in atTop, Event (population j) (ts j) ∧
      target j ≤ drop (population j) (ts j) := by
  filter_upwards [inside,win] with j hi hw
  exact event_of_advantage (by have := population_lower j; omega) hi.1 hi.2
    (target_pos j) ((no_challenger_iff j _).mp hw)

theorem infinite_of_events (events : ∀ᶠ j in atTop, ∃ t, Event (population j) t) :
    {n : ℕ | 0 < J n}.Infinite := by
  intro hf
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨j,hj,he⟩ := ((eventually_ge_atTop b).and events).exists
  have hm : population j ≤ b := hb (J_pos.mpr he)
  have := population_lower j
  omega

theorem infinite_of_no_challengers {ts : ℕ → ℝ}
    (inside : ∀ᶠ j in atTop, 0 < ts j ∧ Room (population j) (ts j))
    (win : ∀ᶠ j in atTop, ¬ ∃ y, Challenger j (ts j) y) :
    {n : ℕ | 0 < J n}.Infinite := by
  apply infinite_of_events
  filter_upwards [jumps_of_no_challengers inside win] with j hj
  exact ⟨_,hj.1⟩

end Separation.Square.InfiniteJumps
