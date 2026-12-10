import LambertDigits.Additive.NonlinearReadingField
import LambertDigits.Arithmetic.Model.IntensityLowerValue

/-! # The exact paper parameters for floor(Omega^alpha)

Only the nonlinear margin, word length and candidate offsets change.
The original lambda=log log Y, modulus, window, cap and read thresholds
are used literally.  Both original good-class conditions are retained.
-/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), lambda is
the original real-scale log log parameter, not an active-prime surrogate. -/
def scale (Y : ℝ) : ℝ := PaperParameter.lambda Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the stated
interior margin is exactly ceil((12 lambda)^alpha). -/
def margin (alpha Y : ℝ) : ℕ := ⌈(12*scale Y)^alpha⌉₊

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the stated
word endpoint is exactly floor(lambda^((3+alpha)/2)). -/
def wordLength (alpha Y : ℝ) : ℕ := ⌊(scale Y)^((3+alpha)/2)⌋₊

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
read window retains the original right padding by the full margin. -/
def readLength (alpha Y : ℝ) : ℕ := wordLength alpha Y+margin alpha Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
candidate offset is fixed before sampling the original AP source. -/
def offsets (alpha Y : ℝ) : Finset ℕ :=
  range (PaperParameter.D Y*(readLength alpha Y+1)+1)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
two-frequency exponent cap at the outer scale. -/
def exponentCap (alpha X : ℝ) : ℕ := ⌈(3*alpha+4)*scale X⌉₊

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), restricted
dilations are chosen before forming any source list. -/
def words (η Y : ℝ) : Finset ℕ := dilations (PaperParameter.D Y) η

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the total
number of actual original target cells. -/
def cellCount (alpha η Y : ℝ) : ℕ :=
  (words η Y).card*(wordLength alpha Y-margin alpha Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
unpruned number of original source incidences. -/
def incidenceCount (alpha η Y : ℝ) : ℕ := (words η Y).card*readLength alpha Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the original
small-prime saturation failure is evaluated on the new actual offsets. -/
def saturationFailure (alpha Y : ℝ) (a : ℕ) : Prop :=
  ∃ t ∈ offsets alpha Y, ∃ p ∈ (PaperParameter.P Y).primesLE,
    p^PaperParameter.exponentQ Y p ∣ a+t

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the second
original good-class condition caps the full small-part Omega, uniformly
over the actual candidate offsets. -/
def smallPartCapGood (alpha Y : ℝ) (a : ℕ) : Prop :=
  ∀ t ∈ offsets alpha Y,
    ArithmeticFunction.cardFactors (coloredSmallPart (PaperParameter.Q Y) a t) ≤
      PaperParameter.w Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), both
original good-class tests only delete lists; they never reweight classes. -/
def initialGood (alpha Y : ℝ) (a : Fin (PaperParameter.Q Y)) : Prop :=
  ¬saturationFailure alpha Y a.val ∧ smallPartCapGood alpha Y a.val

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
candidate count includes the right endpoint specified in the paper. -/
theorem offsetsCard (alpha Y : ℝ) :
    (offsets alpha Y).card=PaperParameter.D Y*(readLength alpha Y+1)+1 := by
  simp [offsets]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
genuine source incidence lies in the actual predefined offset set. -/
theorem sourceOffsetMem (alpha η Y : ℝ) {d j : ℕ}
    (hd : d ∈ words η Y) (hj : j ≤ readLength alpha Y) (a : ℕ) :
    sourceShift d a j ∈ offsets alpha Y := by
  apply mem_range.mpr
  exact (source_shift_lt (dilations_pos hd) (dilations_le hd) hj a).trans
    (Nat.lt_succ_self _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
retained original small part has the required count cap before the
nonlinear transformation is applied. -/
theorem smallPartCountLeCap {alpha Y : ℝ} {a : Fin (PaperParameter.Q Y)}
    (ha : initialGood alpha Y a) {t d : ℕ} (ht : t ∈ offsets alpha Y)
    (hd : d ∣ coloredSmallPart (PaperParameter.Q Y) a.val t) :
    omega (coloredSmallPart (PaperParameter.Q Y) a.val t/d) ≤ PaperParameter.w Y := by
  have hA : coloredSmallPart (PaperParameter.Q Y) a.val t ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (PaperParameter.Q_pos Y)).ne'
  exact (omega_div_le_totalFactors hA hd).trans (ha.2 t ht)

end LambertDigits.Additive.Nonlinear
