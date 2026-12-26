import Jammed.VacancyLargeCode
import Mathlib.Data.Finset.Powerset

/-! # Optimal independent vacancy counts

For an odd integer side, the protected region is a disjoint union of
binary cubes. A deletion pattern in any one cube is an even binary code
of minimum distance at least four. Repeating a largest such code gives
the exact optimum over all independent vacancy patterns.
-/

noncomputable section
namespace Jammed.Vacancy
open Finset
open scoped Classical

variable {d u : ℕ} {C D : Finset (Point d)}

private def codes (d : ℕ) := (full d 1).powerset.filter Code

private lemma mem_codes : C ∈ codes d ↔ Code C := by
  rw [codes, mem_filter,mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩

/-- Maximum number of binary words of even weight and distance at least four. -/
def optimum (d : ℕ) := (codes d).sup card

theorem Code.le_optimum (h : Code C) : C.card ≤ optimum d :=
  le_sup (mem_codes.mpr h)

theorem optimum_pos (d : ℕ) : 0 < optimum d :=
  (card_pos.mpr (singleton_nonempty _)).trans_le (singleton_code d).le_optimum

theorem largest_code (d : ℕ) :
    ∃ C : Finset (Point d), Code C ∧ C.Nonempty ∧ C.card = optimum d := by
  have h : (codes d).Nonempty := ⟨_,mem_codes.mpr (singleton_code d)⟩
  obtain ⟨C,hC,he⟩ := exists_mem_eq_sup _ h card
  exact ⟨C, mem_codes.mp hC, card_pos.mp ((optimum_pos d).trans_eq he),he.symm⟩

private def block (D : Finset (Point d)) (x : Fin d → Fin u) :=
  (full d 1).filter fun p => cell (p,x) ∈ D

private lemma block_code (hD : Independent (side u) D) (x : Fin d → Fin u) :
    Code (block D x) := by
  refine ⟨filter_subset _ _,?_⟩
  intro p hp q hq i j hij h
  obtain ⟨hp',h₁⟩ := mem_filter.mp hp
  obtain ⟨hq',h₂⟩ := mem_filter.mp hq
  have hs (z) (hz : p z ≠ q z) : sign (q z-p z) := by
    have := (mem_full.mp hp').1 z
    have := (mem_full.mp hq').1 z
    unfold sign
    omega
  have he : step (cell (p,x)) i j (q i-p i) (q j-p j) = cell (q,x) := by
    funext z
    rcases eq_or_ne z i with rfl | hzi
    · rw [step_left hij]
      simp only [cell]
      ring
    rcases eq_or_ne z j with rfl | hzj
    · rw [step_right hij]
      simp only [cell]
      ring
    have hh : p z = q z := by_contra fun hn => ((h z).mp hn).elim hzi hzj
    simp only [step_else hzi hzj,cell,hh]
  exact hD.apart _ h₁ i j hij _ _ (hs _ ((h i).mpr (Or.inl rfl)))
    (hs _ ((h j).mpr (Or.inr rfl))) (he.symm ▸ h₂)

private lemma covers (hD : Independent (side u) D) :
    D ⊆ univ.biUnion fun x : Fin d → Fin u => (block D x).image fun p => cell (p,x) := by
  intro z hz
  let p : Point d := fun i => z i % 2
  let x : Fin d → Fin u := fun i => ⟨(z i / 2 - 1).toNat, by
    have hh := hD.deep z hz i
    unfold side at hh
    omega⟩
  have he : cell (p,x) = z := by
    funext i
    have hh := hD.deep z hz i
    simp only [cell,p,x]
    omega
  have hp : p ∈ full d 1 := by
    rw [mem_full]
    constructor
    · intro i
      unfold p
      omega
    simpa only [p, ← sum_int_mod] using (mem_full.mp (hD.sub hz)).2
  exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by rwa [he]⟩,he⟩⟩

/-- Exact upper bound allowing different choices in different blocks. -/
theorem Independent.card_bound (hD : Independent (side u) D) :
    D.card ≤ optimum d * u^d := by
  calc
    _ ≤ _ := card_le_card (covers hD)
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _x : Fin d → Fin u, optimum d :=
      sum_le_sum fun x _ => card_image_le.trans (block_code hD x).le_optimum
    _ = _ := by simp [mul_comm]

theorem optimum_attained (d u : ℕ) : ∃ D : Finset (Point d), Independent (side u) D ∧
    D.card = optimum d * u^d := by
  obtain ⟨C,hC,_,he⟩ := largest_code d
  exact ⟨_, candidates_independent hC u, by rw [card_candidates hC, he]⟩

private def toggle (p : Point d) (i : Fin d) : Point d :=
  fun z => p z + if z = i then 1 - 2 * p i else 0

private lemma toggle_mem {p : Point d} (h : p ∈ full d 1) (i : Fin d) :
    toggle p i ∈ box d 1 \ full d 1 := by
  rw [mem_sdiff,mem_box]
  constructor
  · intro z
    have := (mem_full.mp h).1 z
    by_cases he : z = i
    · subst z
      simp only [toggle,if_true]
      omega
    simpa [toggle,he] using (mem_full.mp h).1 z
  intro h'
  have hh := (mem_full.mp h').2
  have := (mem_full.mp h).2
  simp only [toggle,sum_add_distrib,sum_ite_eq',mem_univ,if_true] at hh
  omega

private lemma toggle_inj (hC : Code C) :
    Set.InjOn (fun x : Point d × Fin d => toggle x.1 x.2) ↑(C ×ˢ (univ : Finset (Fin d))) := by
  rintro ⟨p,i⟩ hp ⟨q,j⟩ hq he
  have h : toggle p i = toggle q j := he
  rcases eq_or_ne i j with rfl | hij
  · refine Prod.ext ?_ rfl
    change p = q
    funext z
    have hh := congrFun h z
    by_cases hz : z = i
    · subst z
      simp only [toggle,if_true] at hh
      omega
    simpa [toggle,hz] using hh
  exfalso
  apply hC.apart p (mem_product.mp hp).1 q (mem_product.mp hq).1 i j hij
  intro z
  have hh := congrFun h z
  rcases eq_or_ne z i with rfl | hzi
  · simp only [toggle, if_true, if_neg hij] at hh
    omega
  rcases eq_or_ne z j with rfl | hzj
  · simp only [toggle, if_true, if_neg hzi] at hh
    omega
  simp only [toggle, if_neg hzi, if_neg hzj, add_zero] at hh
  simp [hzi,hzj,hh]

/-- Counting the odd vertices one bit away from each selected word. -/
theorem optimum_bound (hd : 0 < d) : d * optimum d ≤ mass d := by
  obtain ⟨C,hC,_,he⟩ := largest_code d
  have h : (C ×ˢ (univ : Finset (Fin d))).card ≤ (box d 1 \ full d 1).card :=
    card_le_card_of_injOn _ (fun x hx => toggle_mem (hC.sub (mem_product.mp hx).1) x.2)
      (toggle_inj hC)
  rw [card_product,card_univ,Fintype.card_fin,he,mul_comm] at h
  have hs := card_sdiff_add_card_eq_card (show full d 1 ⊆ box d 1 from filter_subset _ _)
  have hc := half_box hd (by decide : 1 % 2 = 1)
  have hm : (full d 1).card = mass d := by simpa using full_odd hd 0
  rw [card_box] at hs
  omega

/-- In power-of-two dimensions the binary labels attain this upper bound. -/
theorem optimum_power (k : ℕ) : 2^k * optimum (2^k) = mass (2^k) := by
  have hd : 0 < 2^k := Nat.pow_pos (by decide)
  obtain ⟨_,hC,_,hc⟩ := code_exists hd le_rfl
  exact le_antisymm (optimum_bound hd) (hc.trans (Nat.mul_le_mul_left _ hC.le_optimum))

theorem optimum_eight : optimum 8 = 16 := by
  have h := optimum_power 3
  rw [show (2:ℕ)^3 = 8 by decide, show mass 8 = 128 by decide] at h
  omega

end Jammed.Vacancy
