import Jammed.VacancyOrder
import Jammed.VacancyWall

/-! # Balance and rigidity after arbitrary independent deletions -/

noncomputable section
namespace Jammed.Vacancy
open Finset

variable {d m : ℕ} {p : Point d} {i j k : Fin d} {a b : ℤ}
  {D : Finset (Point d)} {v : Velocity d}

private lemma kept_sign (R : Rows m D v) (hij : i ≠ j) (hp : p ∈ full d m)
    (a b : ℤ) (ha : sign a) (hb : sign b) :
    0 ≤ if step p i j a b ∈ full d m then kept D v i j p a b else 0 := by
  unfold kept
  split
  · next hq =>
      split
      · exact le_rfl
      next he =>
        obtain ⟨h₁,h₂⟩ := not_or.mp he
        exact R.edge p (mem_sdiff.mpr ⟨hp,h₁⟩) i j hij _ _ ha hb
          (mem_sdiff.mpr ⟨hq,h₂⟩)
  exact le_rfl

private lemma kept_nonneg (R : Rows m D v) (hij : i ≠ j) :
    0 ≤ total m i j (kept D v i j) :=
  sum_nonneg fun _ hp => four_nonneg (kept_sign R hij hp)

private lemma kept_zero (R : Rows m D v) (hij : i ≠ j)
    (hz : total m i j (kept D v i j) = 0) (hp : p ∈ full d m \ D)
    (ha : sign a) (hb : sign b) (hq : step p i j a b ∈ full d m \ D) :
    rate v p i j a b = 0 := by
  have ht := (sum_eq_zero_iff_of_nonneg
    (s := full d m) (f := outgoing m i j (kept D v i j))
    (fun _ hf => four_nonneg (kept_sign R hij hf))).mp hz _ (mem_sdiff.mp hp).1
  have hh := four_zero (kept_sign R hij (mem_sdiff.mp hp).1) ht ha hb
  simpa only [if_pos (mem_sdiff.mp hq).1, kept,
    if_neg (not_or.mpr ⟨(mem_sdiff.mp hp).2,(mem_sdiff.mp hq).2⟩)] using hh

private lemma lost_at (C : Independent m D) (hij : i ≠ j) (hp : p ∈ D) :
    outgoing m i j (lost D v i j) p = four (rate v p i j) := by
  have hs (a b : ℤ) (ha : sign a) (hb : sign b) : step p i j a b ∈ full d m :=
    (mem_sdiff.mp (C.shell hp hij ha hb)).1
  simp only [outgoing, lost, four, if_pos hp, if_pos (hs _ _ pos_sign pos_sign),
    if_pos (hs _ _ pos_sign neg_sign), if_pos (hs _ _ neg_sign pos_sign),
    if_pos (hs _ _ neg_sign neg_sign)]

private lemma lost_triple (C : Independent m D) (R : Rows m D v)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 ≤ total m i j (lost D v i j) + total m i k (lost D v i k) +
      total m j k (lost D v j k) := by
  unfold total
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_nonneg
  intro p _
  by_cases hp : p ∈ D
  · rw [lost_at C hij hp, lost_at C hik hp, lost_at C hjk hp]
    exact shell_nonneg C R hp hij hik hjk
  simp [outgoing, lost, four, hp]

/-- Projection sums and surviving edge-rate sums vanish for each coordinate pair. -/
theorem balance (hd : 3 ≤ d) (hm : 1 ≤ m) (C : Independent m D) (R : Rows m D v)
    (hij : i ≠ j) :
    total m i j (load v i j) = 0 ∧ total m i j (kept D v i j) = 0 := by
  obtain ⟨k,hki,hkj⟩ := third hd hij
  have hb {a b : Fin d} (hab : a ≠ b) :
      total m a b (kept D v a b) + 2 * total m a b (lost D v a b) +
        2 * total m a b (load v a b) = 0 := by
    rw [← total_split C hab]
    exact total_raw _ _ _ _
  have hs := lost_triple C R hij hki.symm hkj.symm
  constructor <;> linarith only [hs, hb hij, hb hki.symm, hb hkj.symm, kept_nonneg R hij,
    kept_nonneg R hki.symm, kept_nonneg R hkj.symm, total_load hm R hij,
    total_load hm R hki.symm, total_load hm R hkj.symm]

theorem Rows.bars (hd : 3 ≤ d) (hm : 1 ≤ m) (C : Independent m D)
    (R : Rows m D v) : Bars m D v := by
  constructor
  · intro p hp i hw
    obtain ⟨j,hj⟩ := another (by omega : 2 ≤ d) i
    exact load_zero hm R hj.symm (balance hd hm C R hj.symm).1 hp hw
  intro p hp i j hij a b ha hb hq
  exact kept_zero R hij (balance hd hm C R hij).2 hp ha hb hq

theorem Rows.fixed (hd : 3 ≤ d) (hm : 1 ≤ m) (C : Independent m D)
    (R : Rows m D v) : ∀ p ∈ full d m \ D, ∀ i, v p i = 0 :=
  Bars.pin hd C (Rows.bars hd hm C R)

end Jammed.Vacancy
