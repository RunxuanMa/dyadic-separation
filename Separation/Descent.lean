import Separation.Components

/-! # Joining points by bounded-speed descent

Compactness of a product gives a longest partial descent path. It can be
extended along a single short segment unless it already reaches the target.
-/
noncomputable section
namespace Separation.Descent
open Filter Topology Set
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {x y : X} {R t : ℝ} {f : ℝ → X}

def speed (f : ℝ → X) := ∀ a b : ℝ, a ≤ b → dist (f a) (f b) ≤ 3*(b-a)

def progress (x : X) (R t : ℝ) (f : ℝ → X) :=
  ∀ a : ℝ, 0 ≤ a → dist (f a) x ≤ R - min a t

omit [NormedSpace ℝ X] in
lemma longest (hk : IsCompact K) (hy : y ∈ K) (hr : dist y x = R) :
    ∃ t ∈ Icc 0 R, ∃ f : ℝ → X, (∀ a, f a ∈ K) ∧ f 0 = y ∧ speed f ∧ progress x R t f ∧
      ∀ u ∈ Icc 0 R, ∀ g : ℝ → X, (∀ a, g a ∈ K) → g 0 = y → speed g → progress x R u g → u ≤ t := by
  let S := {p : ℝ × (ℝ → X) | p.2 0 = y ∧ speed p.2 ∧ progress x R p.1 p.2}
  have he (a : ℝ) : Continuous (fun p : ℝ × (ℝ → X) => p.2 a) :=
    (continuous_apply a).comp continuous_snd
  have hc : IsClosed S := by
    have hs : IsClosed {p : ℝ × (ℝ → X) | speed p.2} := by
      simp only [speed,Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le ((he a).dist (he b)) continuous_const
    have hp : IsClosed {p : ℝ × (ℝ → X) | progress x R p.1 p.2} := by
      simp only [progress,Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun _ =>
        isClosed_le ((he a).dist continuous_const)
          (continuous_const.sub (continuous_const.min continuous_fst))
    exact (isClosed_eq (he 0) continuous_const).inter (hs.inter hp)
  have hR : 0 ≤ R := hr ▸ dist_nonneg
  have H := (isCompact_Icc (a := 0) (b := R) |>.prod
    (isCompact_pi_infinite (ι := ℝ) (s := fun _ => K) (fun _ => hk))).inter_right hc
  have h : ((Icc 0 R ×ˢ {f : ℝ → X | ∀ a, f a ∈ K}) ∩ S).Nonempty := by
    refine ⟨(0,fun _ => y),⟨left_mem_Icc.mpr hR,fun _ => hy⟩,rfl,?_,?_⟩
    · intro a b hab
      simpa only [dist_self] using mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (sub_nonneg.mpr hab)
    intro a ha
    change dist y x ≤ R-min a 0
    rw [hr,min_eq_right ha,sub_zero]
  obtain ⟨⟨t,f⟩,⟨⟨ht,hf⟩,h0,hs,hp⟩,hm⟩ := H.exists_isMaxOn h continuous_fst.continuousOn
  exact ⟨t,ht,f,hf,h0,hs,hp,fun u hu g hg h0 hs hp => hm (a := (u,g)) ⟨⟨hu,hg⟩,h0,hs,hp⟩⟩

def next (f : ℝ → X) (t d : ℝ) (v : X) (a : ℝ) :=
  f (min a t) + (min a (t+d) - min a t) • v

lemma next_speed (hs : speed f) {v : X} (hv : ‖v‖ ≤ 3) {d : ℝ} (hd : 0 ≤ d) :
    speed (next f t d v) := by
  intro a b hab
  let u (z : ℝ) := min z (t+d) - min z t
  have hu : u a ≤ u b := by
    unfold u
    rcases le_total b t with h|h
    · rw [min_eq_left h,min_eq_left (hab.trans h),min_eq_left (by linarith : a ≤ t+d),
        min_eq_left (by linarith : b ≤ t+d)]
      simp
    rcases le_total a t with ha|ha
    · rw [min_eq_left ha,min_eq_left (by linarith : a ≤ t+d),sub_self]
      exact sub_nonneg.mpr (min_le_min le_rfl (by linarith))
    rw [min_eq_right ha,min_eq_right h]
    exact sub_le_sub (min_le_min hab le_rfl) le_rfl
  have h1 := hs _ _ (min_le_min hab (le_refl t))
  have h2 : dist (u a • v) (u b • v) ≤ (u b-u a)*3 := by
    rw [dist_comm,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hu)
  refine (dist_add_add_le _ _ _ _).trans ((add_le_add h1 h2).trans ?_)
  unfold u
  have h3 : min b (t+d) - min a (t+d) ≤ b-a := by
    rcases le_total a (t+d) with h|h
    · rw [min_eq_left h]
      exact sub_le_sub (min_le_left ..) le_rfl
    rw [min_eq_right h,min_eq_right (h.trans hab)]
    linarith
  linarith


lemma extend (ht : t ∈ Icc 0 R) (hlt : t < R) (hf : ∀ a, f a ∈ K) (h0 : f 0 = y)
    (hs : speed f) (hp : progress x R t f)
    {v : X} (hv : ‖v‖ ≤ 3) {δ : ℝ} (hd : 0 < δ)
    (he : ∀ u ∈ Icc 0 δ, f t + u • v ∈ K ∧ dist (f t + u • v) x ≤ R-t-u) :
    ∃ w ∈ Icc 0 R, ∃ g : ℝ → X, (∀ a, g a ∈ K) ∧ g 0 = y ∧ speed g ∧
      progress x R w g ∧ t < w := by
  let d := min δ (R-t)
  have hd' : 0 < d := lt_min hd (sub_pos.mpr hlt)
  have h1 : d ≤ R-t := min_le_right ..
  have h2 : d ≤ δ := min_le_left ..
  have h3 (a : ℝ) (ha : a ≤ t) : next f t d v a = f a := by
    simp [next,min_eq_left ha,min_eq_left (by linarith : a ≤ t+d)]
  have h4 (a : ℝ) (ha : t ≤ a) :
      next f t d v a ∈ K ∧ dist (next f t d v a) x ≤ R-min a (t+d) := by
    have hu : min a (t+d)-t ∈ Icc 0 δ :=
      ⟨sub_nonneg.mpr (le_min ha (by linarith)),by linarith [min_le_right a (t+d)]⟩
    unfold next
    rw [min_eq_right ha]
    convert he _ hu using 2
    ring
  refine ⟨t+d,⟨by linarith [ht.1],by linarith⟩,next f t d v,?_,(h3 0 ht.1).trans h0,
    next_speed hs hv hd'.le,?_,by linarith⟩
  · intro a
    rcases le_total a t with h|h
    · rw [h3 a h];exact hf _
    exact (h4 a h).1
  intro a ha
  rcases le_total a t with h|h
  · rw [h3 a h,min_eq_left (by linarith : a ≤ t+d)]
    simpa only [min_eq_left h] using hp a ha
  exact (h4 a h).2

theorem timed_join (hk : IsCompact K) (hy : y ∈ K)
    (hd : ∀ z ∈ K, 0 < dist z x → dist z x ≤ dist y x →
      ∃ v : X, ‖v‖ ≤ 3 ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ u ∈ Icc 0 δ, z + u • v ∈ K ∧ dist (z + u • v) x ≤ dist z x-u) :
    ∃ t ∈ Icc 0 (dist y x), ∃ f : ℝ → X,
      (∀ a, f a ∈ K) ∧ f 0 = y ∧ speed f ∧ f t = x := by
  let R := dist y x
  obtain ⟨t,ht,f,hf,h0,hs,hp,hm⟩ := longest hk hy (show dist y x = R from rfl)
  have he : f t = x := by
    by_contra hn
    have h1 := hp t ht.1
    rw [min_self] at h1
    have h2 := dist_pos.mpr hn
    obtain ⟨v,hv,δ,hδ,hd⟩ := hd (f t) (hf _) h2 (h1.trans (sub_le_self _ ht.1))
    obtain ⟨w,hw,g,hg,hg0,hgs,hgp,hw'⟩ := extend ht (by linarith) hf h0 hs hp hv hδ
      (fun u hu => ⟨(hd u hu).1,(hd u hu).2.trans (sub_le_sub h1 le_rfl)⟩)
    exact hw'.not_ge (hm w hw g hg hg0 hgs hgp)
  exact ⟨t,ht,f,hf,h0,hs,he⟩

theorem join (hk : IsCompact K) (hy : y ∈ K)
    (hd : ∀ z ∈ K, 0 < dist z x → dist z x ≤ dist y x →
      ∃ v : X, ‖v‖ ≤ 3 ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ u ∈ Icc 0 δ, z + u • v ∈ K ∧ dist (z + u • v) x ≤ dist z x-u) :
    JoinedIn K y x := by
  obtain ⟨t,_,f,hf,h0,hs,he⟩ := timed_join hk hy hd
  have hc : LipschitzWith 3 f := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    norm_num
    rcases le_total a b with h|h
    · rw [dist_comm a b,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
      exact hs _ _ h
    rw [dist_comm (f a),Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hs _ _ h
  exact ⟨⟨⟨fun u => f (u.val*t),hc.continuous.comp (continuous_subtype_val.mul continuous_const)⟩,
    by simpa using h0,by simpa using he⟩,fun _ => hf _⟩

end Separation.Descent
