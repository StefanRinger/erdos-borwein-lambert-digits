import LambertDigits.Arithmetic.Model.RecoveryMean
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic

/-! # Bounded complex tests on the actual discrete coupling

The general expectation calculus from
`LambertDigits.Collision.TwoShiftExpectation` applies. Every infinite sum
used below is proved summable.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), a general bounded-test step
for the actual joint arithmetic and Poisson source. -/
def complexExpectation {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A) (F : A → ℂ) : ℂ :=
  ∑' a, (p.mass a : ℂ) * F a

/-- Paper: lem:sg-progressions (Lemma C.2), a general bounded-test step
for the actual joint arithmetic and Poisson source. -/
theorem complexExpectationSummable {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A)
    (F : A → ℂ) {M : ℝ} (hF : ∀ a, ‖F a‖ ≤ M) :
    Summable (fun a => (p.mass a : ℂ) * F a) := by
  apply (p.sum.summable.mul_right M).of_norm_bounded
  intro a
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg a)]
  exact mul_le_mul_of_nonneg_left (hF a) (p.nonneg a)

/-- Paper: lem:sg-progressions (Lemma C.2), a general bounded-test step
for the actual joint arithmetic and Poisson source. -/
theorem complexExpectationNormBound {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A)
    (F : A → ℂ) {M : ℝ} (hF : ∀ a, ‖F a‖ ≤ M) :
    ‖complexExpectation p F‖ ≤ M := by
  have hs : HasSum (fun a => p.mass a * M) M := by
    simpa only [one_mul] using p.sum.mul_right M
  apply tsum_of_norm_bounded hs
  intro a
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg a)]
  exact mul_le_mul_of_nonneg_left (hF a) (p.nonneg a)

/-- Paper: lem:sg-progressions (Lemma C.2), a general bounded-test step
for the actual joint arithmetic and Poisson source. -/
theorem complexExpectationSub {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A)
    (F G : A → ℂ) {M : ℝ} (hF : ∀ a, ‖F a‖ ≤ M) (hG : ∀ a, ‖G a‖ ≤ M) :
    complexExpectation p F - complexExpectation p G =
      complexExpectation p (fun a => F a - G a) := by
  unfold complexExpectation
  rw [← (complexExpectationSummable p F hF).tsum_sub (complexExpectationSummable p G hG)]
  apply tsum_congr
  intro a
  ring

/-- Paper: lem:sg-progressions (Lemma C.2), a general bounded-test step
for the actual joint arithmetic and Poisson source. -/
theorem complexExpectationDifferenceEventBound {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A)
    (F G : A → ℂ) (E : A → Prop) {M : ℝ}
    (hF : ∀ a, ‖F a‖ ≤ M) (hG : ∀ a, ‖G a‖ ≤ M)
    (heq : ∀ a, ¬ E a → F a = G a) :
    ‖complexExpectation p F - complexExpectation p G‖ ≤
      (2 * M) * p.eventMass E := by
  rw [complexExpectationSub p F G hF hG]
  have hs : HasSum (fun a => (2 * M) * (if E a then p.mass a else 0))
      ((2 * M) * p.eventMass E) :=
    (p.event_summable E).hasSum.mul_left (2 * M)
  apply tsum_of_norm_bounded hs
  intro a
  by_cases ha : E a
  · rw [if_pos ha, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (p.nonneg a)]
    calc
      p.mass a * ‖F a - G a‖ ≤ p.mass a * (M + M) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hF a) (hG a)))
          (p.nonneg a)
      _ = (2 * M) * p.mass a := by ring
  · simp only [if_neg ha, heq a ha, sub_self, mul_zero, norm_zero, le_refl]

/-- Paper: lem:sg-progressions (Lemma C.2), a general bounded-test step
for the actual joint arithmetic and Poisson source. -/
theorem complexExpectationFirstMarginal {A B : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution (A × B))
    (F : A → ℂ) {M : ℝ} (hF : ∀ a, ‖F a‖ ≤ M) :
    complexExpectation p (fun ab => F ab.1) =
      ∑' a, ((∑' b, p.mass (a, b) : ℝ) : ℂ) * F a := by
  unfold complexExpectation
  rw [(complexExpectationSummable p (fun ab => F ab.1) (fun ab => hF ab.1)).tsum_prod]
  apply tsum_congr
  intro a
  dsimp only
  rw [tsum_mul_right, ← Complex.ofReal_tsum]

/-- Paper: lem:sg-progressions (Lemma C.2), a general bounded-test step
for the actual joint arithmetic and Poisson source. -/
theorem complexExpectationSecondMarginal {A B : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution (A × B))
    (F : B → ℂ) {M : ℝ} (hF : ∀ b, ‖F b‖ ≤ M) :
    complexExpectation p (fun ab => F ab.2) =
      ∑' b, ((∑' a, p.mass (a, b) : ℝ) : ℂ) * F b := by
  have hs := complexExpectationSummable p (fun ab => F ab.2) (fun ab => hF ab.2)
  calc
    _ = ∑' b, ∑' a, (p.mass (a, b) : ℂ) * F b :=
      hs.tsum_prod.trans hs.tsum_comm.symm
    _ = _ := by
      apply tsum_congr
      intro b
      rw [tsum_mul_right, ← Complex.ofReal_tsum]

/-- Paper: lem:sg-progressions (Lemma C.2), a general bounded-test step
for the actual joint arithmetic and Poisson source. -/
theorem complexExpectationUniform {A : Type} (p : LambertDigits.Arithmetic.Model.DiscreteDistribution (ℕ × A))
    (S : Finset ℕ) (hp : ∀ n, (∑' a, p.mass (n, a)) =
      if n ∈ S then (1 : ℝ) / S.card else 0)
    (F : ℕ → ℂ) {M : ℝ} (hF : ∀ n, ‖F n‖ ≤ M) :
    complexExpectation p (fun na => F na.1) = (∑ n ∈ S, F n) / (S.card : ℂ) := by
  rw [complexExpectationFirstMarginal p F hF]
  simp_rw [hp]
  rw [tsum_eq_sum (s := S) (fun n hn => by simp [hn])]
  calc
    _ = ∑ n ∈ S, (1 / (S.card : ℂ)) * F n := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [if_pos hn, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    _ = _ := by rw [← Finset.mul_sum]; ring

end LambertDigits.Pairs.FixedGap
