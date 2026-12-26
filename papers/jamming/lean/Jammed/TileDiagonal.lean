import Jammed.TileLinks

/-! # Locking a full cell from the two lower diagonals -/

noncomputable section
namespace Jammed.Plane

set_option maxHeartbeats 1000000 in
theorem Full.transfer {v : Field} (h : Full v) :
    plus (v 0) (v 18) - minus (v 8) (v 10) + minus (v 5) (v 3) - plus (v 3) (v 5)
      = -2 * width v := by
  obtain ⟨b,a,t,u,hf⟩ := full_parameters h
  rw [fit_width hf,hf 0 (by decide),hf 18 (by decide),hf 8 (by decide),hf 10 (by decide),
    hf 3 (by decide),hf 5 (by decide)]
  cases b <;>
    norm_num [plus,minus,fit,form,P,F,mode,xy,point,ev,mirror,flip] <;> ring

theorem Full.diagonal {v : Field} (h : Full v)
    (hw : plus (v 0) (v 18) = 0) (he : minus (v 8) (v 10) = 0)
    (hl : plus (v 3) (v 5) = 0) (hr : minus (v 5) (v 3) = 0) : Frozen v := by
  have hd : width v = 0 := by linarith only [h.transfer,hw,he,hl,hr]
  obtain ⟨a,t,g⟩ := h.spin hd
  rw [g 0 (by decide),g 18 (by decide)] at hw
  rw [g 3 (by decide),g 5 (by decide)] at hl hr
  norm_num [Plane.spin,P,xy,point,ev,plus,minus,W_eq] at hw hl hr
  have hx : a.1 = 0 := by linarith only [hw,hl,hr]
  have hy : a.2 = 0 := by linarith only [hl,hr]
  have ht : H * t = 0 := by unfold H; linarith only [hl,hx,hy]
  exact spin_zero g hx hy ((mul_eq_zero.mp ht).resolve_left H_pos.ne')

/-- Stationary wing pairs of the two supporting diagonal cells give
four link equations through the west, east and south frames. -/
theorem lock_diagonal {v w e s : Field} (h : Full v)
    (bw : Bar bare w) (be : Bar bare e) (bs : Bar bare s)
    (mw : MatchX w v) (me : MatchX v e) (ms : MatchY s v)
    (w3 : w 3 = 0) (w5 : w 5 = 0) (e3 : e 3 = 0) (e5 : e 5 = 0)
    (s0 : s 0 = 0) (s18 : s 18 = 0) (s8 : s 8 = 0) (s10 : s 10 = 0) :
    Frozen v := by
  have w4 := bw.fix 4 w3 w5 (by decide +kernel)
  have w6 := bw.fix 6 w4 w5 (by decide +kernel)
  have e4 := be.fix 4 e3 e5 (by decide +kernel)
  have e2 := be.fix 2 e3 e4 (by decide +kernel)
  have s19 := bs.fix 19 s0 s18 (by decide +kernel)
  have s17 := bs.fix 17 s18 s19 (by decide +kernel)
  have s9 := bs.fix 9 s8 s10 (by decide +kernel)
  have s11 := bs.fix 11 s9 s10 (by decide +kernel)
  apply h.diagonal
  · rw [← mw.1,← mw.2]
    exact link_right bw w6
  · rw [me.1,me.2]
    exact link_left be e2
  · rw [← ms.1,← ms.2]
    exact link_nw bs s17
  · rw [← ms.1,← ms.2]
    exact link_ne bs s11

end Jammed.Plane
