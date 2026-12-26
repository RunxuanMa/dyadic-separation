import Jammed.PopulationMoments
import Jammed.PopulationGaps

/-! # Suffix corrections at exact weights -/

noncomputable section
namespace Jammed.Population.Entropy
open Finset Slots

variable {α : Type*} {w : α → ℕ}

/-- A fixed margin suffices at each end of a weight interval. -/
def CanFill (w : α → ℕ) (Q B : ℕ) : Prop :=
  ∀ h D : ℕ, B ≤ D → D+B ≤ Q*h → ∃ f : Fin h → α, score w f = D

theorem append_score {n m : ℕ} (f : Fin n → α) (g : Fin m → α) :
    score w (Fin.append f g) = score w f + score w g := by
  rw [score,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,score]

theorem constant_score (a : α) (n : ℕ) :
    score w (fun _ : Fin n => a) = w a * n := by
  simp [score,Nat.mul_comm]

theorem fill047 {x y z : α} (hx : w x = 0) (hy : w y = 4) (hz : w z = 7) :
    CanFill w 7 24 := by
  intro h D hD hh
  obtain ⟨a,b,_,hab,he,_⟩ := allocate hD (H := h) (by omega)
  have hc : a+b+(h-(a+b)) = h := by omega
  rw [← hc]
  refine ⟨Fin.append (Fin.append (fun _ : Fin a => y) (fun _ : Fin b => z))
    (fun _ : Fin (h-(a+b)) => x),?_⟩
  rw [append_score,append_score,constant_score,constant_score,constant_score,hx,hy,hz]
  omega

theorem can_fill_cavity : CanFill Gaps.weight 7 24 := by
  obtain ⟨a⟩ : Nonempty (Gaps.Pattern 2) := Fintype.card_pos_iff.mp
    (by rw [Gaps.card_three]; decide)
  obtain ⟨b⟩ : Nonempty (Gaps.Pattern 5) := Fintype.card_pos_iff.mp
    (by rw [Gaps.card_six]; decide)
  exact fill047 (x := .inl ()) (y := .inr (.inl a))
    (z := .inr (.inr (.inr (.inr (.inr b))))) rfl rfl rfl

variable [Fintype α] {Q B h t k : ℕ}

theorem append_injection (hw : CanFill w Q B) (s : Finset (Fin h → α))
    (hs : ∀ f ∈ s, score w f + B ≤ k ∧ k+B ≤ score w f + Q*t) :
    s.card ≤ ((inventory w)^(h+t)).coeff k := by
  have hf : ∀ f : ↥s, ∃ g : Fin t → α, k = score w (Fin.append f.val g) := by
    intro f
    obtain ⟨h₁,h₂⟩ := hs f.val f.property
    obtain ⟨g,hg⟩ := hw t (k-score w f.val) (by omega) (by omega)
    exact ⟨g,by rw [append_score,hg];omega⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice hf
  let build (f : ↥s) : Word w (h+t) k := ⟨Fin.append f.val (g f),hg f⟩
  have hi : Function.Injective build := by
    intro f f' he
    apply Subtype.ext
    funext i
    have hh := congrFun (congrArg Subtype.val he) (Fin.castAdd t i)
    simpa only [build,Fin.append_left] using hh
  simpa only [Fintype.card_coe,card_word] using Fintype.card_le_of_injective build hi

variable {d : α → ℝ} {b : ℝ}

theorem padding_bounds
    (hl : h * mean w d + b + B ≤ k) (hu : (k:ℝ) + B ≤ h * mean w d - b + Q*t)
    {f : Fin h → α} (hf : f ∈ typical w d h b) :
    score w f + B ≤ k ∧ k+B ≤ score w f + Q*t := by
  have he := abs_le.mp (mem_filter.mp hf).2
  unfold centered at he
  constructor
  · exact_mod_cast show (score w f:ℝ) + B ≤ k by linarith only [hl,he]
  · exact_mod_cast show (k:ℝ)+B ≤ score w f+(Q:ℝ)*t by linarith only [hu,he]

end Jammed.Population.Entropy
