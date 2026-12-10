import LambertDigits.Profiles.Adaptive.SharpnessDerivativeComparison
import LambertDigits.Profiles.Adaptive.SharpnessStages

/-! # The true root-profile derivative comparison from finite template bounds -/
noncomputable section
open Real Set Filter Finset
open scoped Classical Topology ContDiff BigOperators
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: rem:profile-window-sharpness (Remark F.34), enlarging the
actual cell index cannot decrease its stage index.
-/
theorem sharpnessStageIndexMonotone (starts : ℕ → ℕ) :
    Monotone (sharpnessStageIndex starts) := by
  intro m n hmn
  exact Nat.findGreatest_mono (fun _ hi => hi.trans hmn) hmn

/-- Paper: rem:profile-window-sharpness (Remark F.34), the finite
template prefix controls the actual glued velocity for every stage
assignment, including intervals crossing stage boundaries.
-/
theorem sharpnessStageVelocityLogDifference (starts A : ℕ → ℕ)
    (rad : ℕ → ℝ) (hrad : ∀ n, 0 < rad n)
    (hsmall : ∀ n, rad n < 1 / 2) (hA : ∀ n, 1 / 8 < (A n : ℝ))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (j : ℕ)
    (hstage : ∀ n : ℕ, (n : ℝ) ≤ max u v → sharpnessStageIndex starts n ≤ j) :
    let mass := sharpnessStageValues starts (fun i => (A i : ℝ))
    let radius := sharpnessStageValues starts rad
    let hradius := fun n => hrad (sharpnessStageIndex starts n)
    |log (sharpnessVelocity mass radius hradius v) -
      log (sharpnessVelocity mass radius hradius u)| ≤
      sharpnessLogPrefixBound (fun i => (A i : ℝ)) rad hrad hA j * |v - u| := by
  dsimp only
  apply sharpnessVelocityLogDifference
    (fun n => hrad (sharpnessStageIndex starts n))
    (fun n => hsmall (sharpnessStageIndex starts n))
    (fun n => hA (sharpnessStageIndex starts n)) hu hv
  intro n hn
  exact sharpnessCellLogBoundLePrefix (fun i => (A i : ℝ)) rad hrad hA (hstage n hn)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual last
stage met by the closed interval supplies its finite prefix bound.
-/
theorem sharpnessStageVelocityLogDifferenceActual (starts A : ℕ → ℕ)
    (rad : ℕ → ℝ) (hrad : ∀ n, 0 < rad n)
    (hsmall : ∀ n, rad n < 1 / 2) (hA : ∀ n, 1 / 8 < (A n : ℝ))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let mass := sharpnessStageValues starts (fun i => (A i : ℝ))
    let radius := sharpnessStageValues starts rad
    let hradius := fun n => hrad (sharpnessStageIndex starts n)
    |log (sharpnessVelocity mass radius hradius v) -
      log (sharpnessVelocity mass radius hradius u)| ≤
      sharpnessLogPrefixBound (fun i => (A i : ℝ)) rad hrad hA
        (sharpnessStageIndex starts ⌊max u v⌋₊) * |v - u| := by
  apply sharpnessStageVelocityLogDifference starts A rad hrad hsmall hA hu hv
  intro n hn
  exact sharpnessStageIndexMonotone starts (Nat.le_floor hn)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the logarithm
of the actual root derivative includes the required square-root
Jacobian, not merely the logarithm of the y-coordinate velocity.
-/
theorem sharpnessRootDerivativeLog {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (hA : ∀ n, 1 / 8 < A n)
    {x : ℝ} (hx : 0 < x) :
    log (deriv (sharpnessRootProfile A δ hδ) x) =
      log (sharpnessVelocity A δ hδ (4 * sqrt x)) + log 2 - log (sqrt x) := by
  have hv : 0 < sharpnessVelocity A δ hδ (4 * sqrt x) :=
    sharpnessVelocityPositive hδ hsmall hA (by positivity)
  have hs : 0 < sqrt x := sqrt_pos.2 hx
  rw [(sharpnessRootProfileHasDeriv A δ hδ hsmall hx).deriv]
  have he : sharpnessVelocity A δ hδ (4 * sqrt x) * (4 * (1 / (2 * sqrt x))) =
      (sharpnessVelocity A δ hδ (4 * sqrt x) * 2) / sqrt x := by ring
  rw [he, log_div (mul_ne_zero hv.ne' (by norm_num)) hs.ne',
    log_mul hv.ne' (by norm_num)]

/-- Paper: rem:profile-window-sharpness (Remark F.34), the exact local
logarithmic derivative-ratio estimate on the original x coordinate.
-/
theorem sharpnessRootDerivativeLogDifference {A δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    (hA : ∀ n, 1 / 8 < A n) {x x' L : ℝ} (hx : 0 < x) (hx' : 0 < x')
    (hL : ∀ n : ℕ, (n : ℝ) ≤ max (4 * sqrt x) (4 * sqrt x') →
      sharpnessCellLogBound (A n) (δ n) (hδ n) (hA n) ≤ L) :
    |log (deriv (sharpnessRootProfile A δ hδ) x') -
      log (deriv (sharpnessRootProfile A δ hδ) x)| ≤
      L * |4 * sqrt x' - 4 * sqrt x| + |log (sqrt x') - log (sqrt x)| := by
  rw [sharpnessRootDerivativeLog hδ hsmall hA hx',
    sharpnessRootDerivativeLog hδ hsmall hA hx]
  have he : (log (sharpnessVelocity A δ hδ (4 * sqrt x')) + log 2 - log (sqrt x')) -
      (log (sharpnessVelocity A δ hδ (4 * sqrt x)) + log 2 - log (sqrt x)) =
      (log (sharpnessVelocity A δ hδ (4 * sqrt x')) -
        log (sharpnessVelocity A δ hδ (4 * sqrt x))) -
      (log (sqrt x') - log (sqrt x)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add
    (sharpnessVelocityLogDifference hδ hsmall hA (by positivity) (by positivity) hL) le_rfl)

/-- Paper: rem:profile-window-sharpness (Remark F.34), integration of
the logarithmic derivative gives both requested multiplicative bounds.
-/
theorem sharpnessRootDerivativeRatio {A δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    (hA : ∀ n, 1 / 8 < A n) {x x' L G : ℝ}
    (hx : 0 < x) (hx' : 0 < x') (hG : 0 < G)
    (hL : ∀ n : ℕ, (n : ℝ) ≤ max (4 * sqrt x) (4 * sqrt x') →
      sharpnessCellLogBound (A n) (δ n) (hδ n) (hA n) ≤ L)
    (hcost : L * |4 * sqrt x' - 4 * sqrt x| +
      |log (sqrt x') - log (sqrt x)| ≤ log G) :
    G⁻¹ ≤ deriv (sharpnessRootProfile A δ hδ) x' /
      deriv (sharpnessRootProfile A δ hδ) x ∧
    deriv (sharpnessRootProfile A δ hδ) x' /
      deriv (sharpnessRootProfile A δ hδ) x ≤ G := by
  have hd := sharpnessRootProfileDerivativePositive hδ hsmall hA hx
  have hd' := sharpnessRootProfileDerivativePositive hδ hsmall hA hx'
  have hlog := (sharpnessRootDerivativeLogDifference hδ hsmall hA hx hx' hL).trans hcost
  rw [← log_div hd'.ne' hd.ne'] at hlog
  constructor
  · have h := Real.exp_le_exp.mpr (abs_le.mp hlog).1
    simpa only [Real.exp_neg, Real.exp_log hG, Real.exp_log (div_pos hd' hd)] using h
  · have h := Real.exp_le_exp.mpr (abs_le.mp hlog).2
    simpa only [Real.exp_log hG, Real.exp_log (div_pos hd' hd)] using h

end LambertDigits.Profiles.Adaptive
