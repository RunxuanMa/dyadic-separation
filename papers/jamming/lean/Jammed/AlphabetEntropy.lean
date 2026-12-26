import Jammed.AlphabetArray
import Jammed.ExpandedGraftWord
import Jammed.PopulationDiskRate
import Jammed.Spectrum

/-! # A density-dependent exponential lower bound for the physical packings

Every prescribed mean population of the free sites, including the
two extreme means, gives choices for every sufficiently large integer
number of disks. The exponent concerns this explicit family only.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Filter Topology Jammed.Population Jammed.Population.Entropy

private theorem has_word {a b h : ℕ} (hab : a+b ≤ h) :
    0 < (poly^h).coeff (4*a+7*b) := by
  obtain ⟨f,_⟩ := Refinement.binary_words hab 0
  rw [← cavity_inventory,← Slots.card_word]
  exact Fintype.card_pos_iff.mpr ⟨(f (fun _ => false)).2⟩

theorem rich_count {m k : ℕ} {c : ℝ} (hm : 0 < m)
    (hc : Real.exp (c * (Board.base m + k:ℕ)) ≤ lowerCount m k) :
    Rich (Board.base m + k) (R m) c := by
  obtain ⟨S,hs,hsep,hcard⟩ := checkerboard_inventory hm k
  refine ⟨S,hs,hsep,hc.trans ?_⟩
  rw [lowerCount,div_le_iff₀' (by norm_num : (0:ℝ) < 8)]
  exact_mod_cast hcard

/-- An explicit exponent at every density in the closed checkerboard band.
The chosen radii are interior for the same population. -/
theorem entropy_band {x c : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 7) (hc : c < diskRate x) :
    ∃ ρ : ℕ → ℝ, Tendsto (fun n => fraction n (ρ n)) atTop (𝓝 (target L x)) ∧
      ∀ᶠ n in atTop, Interior n (ρ n) ∧ Rich n (ρ n) c := by
  obtain ⟨_,_,m,a,b,ht,he⟩ := Board.limit L_pos (target_band L_pos hx)
  let k (n : ℕ) := 4*a n+7*b n
  have hm : ∀ᶠ n in atTop, 3 ≤ m n ∧ Board.base (m n) + k n = n := by
    filter_upwards [he] with n h
    obtain ⟨h₃,_,_,_,_,_,_,hh⟩ := h
    exact ⟨h₃,by unfold k; omega⟩
  have hp : ∀ᶠ n in atTop, k n ≤ 7*Board.H (m n) ∧ 0 < (poly^Board.H (m n)).coeff (k n) := by
    filter_upwards [he] with n h
    obtain ⟨_,_,_,_,_,_,hab,_⟩ := h
    exact ⟨by unfold k; omega,has_word hab⟩
  have hl := log_count_limit L_pos hx ht hm hp
  refine ⟨fun n => R (m n),ht,?_⟩
  filter_upwards [he,hm,hp,hl.eventually_const_le hc,eventually_gt_atTop (0:ℕ)]
    with n h h' h'' hn' hn
  have hex := (Real.le_log_iff_exp_le (count_positive h''.2)).mp
    ((le_div_iff₀ (by positivity : (0:ℝ) < n)).mp hn')
  have hr := rich_count (k := k n) (c := c) (show 0 < m n by omega) (by rw [h'.2]; exact hex)
  rw [h'.2] at hr
  exact ⟨Plane.room h.1 h.2.1,hr⟩

end Jammed.Plane.Alphabet
