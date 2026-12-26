import Order

/-! Pull the strict oblique edge inequalities back to the full phase period. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

variable {j : ℕ} {p : Params j} {y : Config (population j)} {f : ℤ → ℝ}
variable {m n a b : ℤ} {i l : Idx j}

lemma physical_x (hj : 3 ≤ j) (i : Idx j) :
    side j * ref j i 0 = ix i * (V j:ℝ) := by
  rw [← ref_x hj,side]; ring

lemma physical_y (hj : 3 ≤ j) (i : Idx j) :
    side j * ref j i 1 = iy i * (W j:ℝ) := by
  rw [← ref_y hj,side]; ring

lemma Reads.components (h : Reads p y f) (hj : 3 ≤ j) (hi : Chart j m i a b) :
    (a:ℝ)*side j*restore (j := j) y i 0 =
      (a:ℝ)*ix i*(V j:ℝ) + radius j*(f m+f (Y j*m)) ∧
    (b:ℝ)*side j*restore (j := j) y i 1 =
      (b:ℝ)*iy i*(W j:ℝ) + radius j*slope j p.t*(f m-f (Y j*m)) := by
  obtain ⟨hx,hy⟩ := h.decode hj hi
  unfold delta at hx hy
  rw [← mul_div_right_comm,div_eq_iff (side_pos hj).ne'] at hx hy
  have h₁ := congrArg (fun c => (a:ℝ)*c) (physical_x hj i)
  have h₂ := congrArg (fun c => (b:ℝ)*c) (physical_y hj i)
  dsimp at h₁ h₂
  constructor <;> linarith

lemma Reads.length (h : Reads p y f) (hj : 3 ≤ j)
    (hi : Chart j m i a b) (hl : Chart j n l a b) {u v : ℤ}
    (hx : ix l = ix i+a*u) (hy : iy l = iy i+b*v) :
    side j^2 * ‖restore (j := j) y l-restore (j := j) y i‖^2 =
    ((u:ℝ)*V j + radius j * ((f n-f m)+(f (Y j*n)-f (Y j*m))))^2 +
    ((v:ℝ)*W j + radius j * slope j p.t * ((f n-f m)-(f (Y j*n)-f (Y j*m))))^2 := by
  obtain ⟨h₁,h₂⟩ := h.components hj hi
  obtain ⟨h₃,h₄⟩ := h.components hj hl
  have he : (a:ℝ)*ix l = (a:ℝ)*ix i+u := by
    rw [hx]; rcases hi.1.2.2.1 with rfl|rfl <;> push_cast <;> ring
  have he' : (b:ℝ)*iy l = (b:ℝ)*iy i+v := by
    rw [hy]; rcases hi.2.2.2.1 with rfl|rfl <;> push_cast <;> ring
  rw [he] at h₃
  rw [he'] at h₄
  have ha : (a:ℝ)^2 = 1 := by rcases hi.1.2.2.1 with rfl|rfl <;> norm_num
  have hb : (b:ℝ)^2 = 1 := by rcases hi.2.2.2.1 with rfl|rfl <;> norm_num
  rw [Square.norm_eq,mul_add]
  simp only [PiLp.sub_apply]
  congr 1
  · rw [← mul_pow,← one_mul ((side j * _)^2),← ha,← mul_pow]
    congr 1; linarith
  · rw [← mul_pow,← one_mul ((side j * _)^2),← hb,← mul_pow]
    congr 1; linarith

lemma slant_lift (hj : 3 ≤ j) (m : ℤ) : ∃ (i l : Idx j) (a b : ℤ),
    Chart j m i a b ∧ Chart j (m+1) l a b ∧ ix l = ix i+a ∧ iy l = iy i+b ∧ CleanEdge i l := by
  obtain ⟨hw,hv,-⟩ := geom_bounds hj
  obtain ⟨i,a,b,hx,hy,h₁,h₂,h₃,h₄⟩ := lift_site
    (show 0 < W j by omega) (show 0 < V j by omega) m
  have hx' : Lift (W j) (m+1) (ix i+a) a := by
    simpa only [mul_one] using hx.plus (u := 1) (by simp [h₁,h₂])
  have hy' : Lift (V j) (m+1) (iy i+b) b := by
    simpa only [mul_one] using hy.plus (u := 1) (by simp [h₃,h₄])
  obtain ⟨l,hl,hl'⟩ := grid_index ⟨h₁,h₂⟩ ⟨h₃,h₄⟩ (hx'.parity.trans hy'.parity.symm)
  exact ⟨i,l,a,b,⟨hx,hy⟩,by unfold Chart; rw [hl,hl']; exact ⟨hx',hy'⟩,
    hl,hl',by unfold CleanEdge; have := hx.2.2.1; have := hy.2.2.1; omega⟩

theorem Reads.slant (h : Reads p y f) (hj : 3 ≤ j) (hy : Above (spacing j p.u) y)
    (ho : Ordered j y) (m : ℤ) :
    p.u < edge j p.t (inc f m 1) (inc f (Y j*m) (Y j)) := by
  obtain ⟨i,l,a,b,hi,hl,h₁,h₂,hc⟩ := slant_lift hj m
  have hd := strict_clean hj p hy ho hc
  rw [h.length hj hi hl (u := 1) (v := 1) (by rwa [mul_one]) (by rwa [mul_one]),
    Int.cast_one,one_mul,one_mul,mul_add (Y j),mul_one] at hd
  have hp := (sizes hj).2.2
  have he := mul_pos (by linarith : (0:ℝ) < P j) (sub_pos.mpr hd)
  rw [edge_identity hj] at he
  unfold inc; linarith

def CleanRow (j : ℕ) (m : ℤ) := (¬ W j ∣ m+1) ∧ ¬ V j ∣ m

lemma Lift.not_wall {w m x a : ℤ} (h : Lift w m x a) (hd : ¬ w ∣ m) :
    x ≠ 0 ∧ x ≠ w := by
  have hh : w ∣ m-a*x := dvd_trans (dvd_mul_left w 2) h.2.2.2
  have he : ¬ w ∣ x := fun hn => hd (by
    rw [show m = m-a*x+a*x by ring]; exact dvd_add hh (dvd_mul_of_dvd_right hn _))
  exact ⟨fun h' => he (by rw [h']; exact dvd_zero _),fun h' => he (by rw [h'])⟩

lemma Lift.row {x a : ℤ} (h : Lift (W j) m x a) :
    0 ≤ x+2*a → x+2*a ≤ W j → Lift (W j) (m+X j) (x+2*a) a := by
  intro h₁ h₂
  have h₃ : Lift (W j) (m+2) (x+2*a) a := by
    rw [mul_comm]
    exact h.plus (by rw [mul_comm a]; exact ⟨h₁,h₂⟩)
  apply h₃.transfer
  exact ⟨H j,by linarith [hor_step j,transition j]⟩

lemma row_lift (hj : 3 ≤ j) (m : ℤ) (hm : CleanRow j m) : ∃ (i l : Idx j) (a b : ℤ),
    Chart j m i a b ∧ Chart j (m+X j) l a b ∧ ix l = ix i+2*a ∧ iy l = iy i ∧ CleanEdge i l := by
  obtain ⟨hw,hv,-⟩ := geom_bounds hj
  obtain ⟨i,a,b,hx,hy,h₁,h₂,_⟩ := lift_site
    (show 0 < W j by omega) (show 0 < V j by omega) m
  have hx' : Lift (W j) (m+1) (ix i+a) a := by
    simpa only [mul_one] using hx.plus (u := 1) (by simp [h₁,h₂])
  have ha := hx'.not_wall hm.1
  have hb := hx.2.2.1
  have hl := hx.row (by omega) (by omega)
  have hr : Lift (V j) (m+X j) (iy i) b :=
    hy.transfer ⟨L j,by linarith [hor_step j]⟩
  obtain ⟨l,hl',hr'⟩ := grid_index ⟨hl.1,hl.2.1⟩ ⟨hr.1,hr.2.1⟩ (hl.parity.trans hr.parity.symm)
  exact ⟨i,l,a,b,⟨hx,hy⟩,by unfold Chart; rw [hl',hr']; exact ⟨hl,hr⟩,
    hl',hr',by omega,.inr (hy.not_wall hm.2)⟩

def rowEdge (j : ℕ) (t x y : ℝ) := base j (x+y) + C j * (slope j t)^2 * (x-y)^2

lemma row_identity (hj : 3 ≤ j) (t x y u : ℝ) :
    (P j:ℝ) * (((2*(V j:ℝ)+radius j*(x+y))^2 + (radius j*slope j t*(x-y))^2) -
      threshold j u) = (39/2)*(rowEdge j t x y-u) := by
  have hh := congrArg (fun c => c*(slope j t)^2*(x-y)^2) (normalize hj).2
  dsimp at hh
  unfold rowEdge; linarith [base_identity hj (x+y) u]

lemma Cyclic.conjugate {f : ℤ → ℝ} (hf : Cyclic (P j) f) (m : ℤ) :
    f (Y j*(m+X j)) = f (Y j*m+X j) := by
  refine hf _ _ ⟨2*(L j:ℤ)*H j,?_⟩
  rw [← diag_step]
  linarith [involution j]

theorem Reads.row_edge (h : Reads p y f) (hj : 3 ≤ j) (hy : Above (spacing j p.u) y)
    (ho : Ordered j y) (m : ℤ) (hm : CleanRow j m) :
    p.u < rowEdge j p.t (inc f m (X j)) (inc f (Y j*m) (X j)) := by
  obtain ⟨i,l,a,b,hi,hl,h₁,h₂,hc⟩ := row_lift hj m hm
  have hd := strict_clean hj p hy ho hc
  rw [h.length hj hi hl (u := 2) (v := 0) (by rwa [mul_comm a]) (by simpa),
    Int.cast_ofNat,Int.cast_zero,zero_mul,zero_add,(h.periodic hj).conjugate] at hd
  have he := mul_pos (by linarith [(sizes hj).2.2] : (0:ℝ) < P j) (sub_pos.mpr hd)
  rw [row_identity hj] at he
  unfold inc; linarith

end Separation.Square.InfiniteJumps.Grid
