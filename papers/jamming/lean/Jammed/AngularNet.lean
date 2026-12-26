import Jammed.AngularFrame
import Jammed.AngularWheel

/-! # Concrete plane array with arbitrary nonnegative integral stretches

The grid patches, bands and rim corners are the same point whenever
their coordinate formulae coincide. Velocities are sampled from one
function of position. Repeated labels in a zero-width band are harmless.
-/

noncomputable section
namespace Jammed.Plane.Angular

structure Net where
  c : ℤ → ℝ
  s : Gaps
  full : Mask
  phase : ℤ → ℤ → ℕ

namespace Net

def Pitch (d : Net) : Prop := ∀ i, d.c (i+1) = d.c i + H + d.s i
def Phases (d : Net) : Prop := ∀ i j, d.full i j → d.phase i j < 2

def centre (d : Net) (i j : ℤ) : Pt := (d.c i, d.c j)
def rim (d : Net) (i j : ℤ) (k : ℕ) := d.centre i j + rimPoint k
def tip (d : Net) (i j : ℤ) (k : ℕ) := d.centre i j + tipPoint k

def patch (d : Net) (i j : ℤ) (a b : ℕ) : Pt :=
  (d.c i + corner + a, d.c j + corner + b)

def bandX (d : Net) (i j : ℤ) (a b : ℕ) : Pt :=
  (d.c i + halfSide + a, d.c j - 1/2 + b)

def bandY (d : Net) (i j : ℤ) (a b : ℕ) : Pt :=
  (d.c i - 1/2 + a, d.c j + halfSide + b)

def sample (d : Net) (V : Pt → Pt) : Frame where
  rim i j k := V (d.rim i j k)
  patch i j a b := V (d.patch i j a b)
  bandX i j a b := V (d.bandX i j a b)
  bandY i j a b := V (d.bandY i j a b)

/-- Sites of the extended frame and the designated complete wheels. -/
inductive Site (d : Net) : Pt → Prop where
  | rim (i j : ℤ) {k : ℕ} : k < 12 → d.Site (d.rim i j k)
  | patch (i j : ℤ) {a b : ℕ} : a ≤ d.s i+1 → b ≤ d.s j+1 → d.Site (d.patch i j a b)
  | bandX (i j : ℤ) {a b : ℕ} : a ≤ d.s i → b ≤ 1 → d.Site (d.bandX i j a b)
  | bandY (i j : ℤ) {a b : ℕ} : a ≤ 1 → b ≤ d.s j → d.Site (d.bandY i j a b)
  | centre (i j : ℤ) : d.full i j → d.Site (d.centre i j)
  | tip (i j : ℤ) {k : ℕ} : d.full i j → k < 12 → k%2 = d.phase i j → d.Site (d.tip i j k)

/-- This sufficient hypothesis says that every unit contact in the
unbounded array preserves length to first order. -/
def UnitBars (d : Net) (V : Pt → Pt) : Prop :=
  ∀ ⦃x y⦄, d.Site x → d.Site y → dot (y-x) (y-x) = 1 → Bar (V x) (V y) (y-x)

variable {d : Net} {V : Pt → Pt}

theorem Pitch.joined (hp : d.Pitch) (V : Pt → Pt) : (d.sample V).Joined d.s := by
  constructor <;> intro i j <;> apply congrArg V <;> apply Prod.ext <;>
    norm_num [rim, centre, rimPoint, patch, bandX, bandY, halfSide, corner,
      hp i, hp j, H] <;> ring

theorem UnitBars.along (h : d.UnitBars V) {x y u : Pt} (hx : d.Site x) (hy : d.Site y)
    (he : y - x = u) (hu : dot u u = 1) : Bar (V x) (V y) u := by
  subst u
  exact h hx hy hu

theorem UnitBars.wheel (h : d.UnitBars V) (hb : d.Phases) (i j : ℤ) (hi : d.full i j) :
    Wheel ((d.sample V).rim i j) (fun k => V (d.tip i j k)) (V (d.centre i j))
      (d.phase i j) := by
  refine ⟨hb i j hi, ?_, ?_, ?_, ?_⟩
  · intro k hk hf
    apply h.along (.rim i j hk) (.tip i j hi hk hf) _ (near_unit k)
    rw [tip, rim, add_sub_add_left_eq_sub, near_eq hk]
  · intro k hk hf
    apply h.along (.rim i j (next_lt k)) (.tip i j hi hk hf) _ (far_unit k)
    rw [tip, rim, add_sub_add_left_eq_sub, far_eq hk]
  · intro k hk hf
    apply h.along (.tip i j hi hk hf) (.tip i j hi (later_lt k) ((later_parity k).trans hf))
      _ (dir_unit (next_lt k))
    rw [tip, tip, add_sub_add_left_eq_sub, inner_eq hk]
  · intro k hk hf
    apply h.along (.tip i j hi hk hf) (.centre i j hi) _ (hub_unit hk)
    rw [tip, sub_add_cancel_left, toHub]

end Net
end Jammed.Plane.Angular
