import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Geometric

/-! # Finite variance estimates for the arithmetic remainder

The analytic estimates in Proposition use the same finite weighted `Sample`
framework as the entropy arguments. This file supplies covariance expansions and
explicit error bounds for approximately independent coordinates. Constants are
numerical and are chosen before the sample, its support, and the observables.
-/

open Finset

namespace LambertDigits.Averages.Sample

variable {ι κ : Type*} (S : LambertDigits.Averages.Sample ι)

/-- Equal observables on the sample support have equal means.
-/
theorem mean_congr {X Y : ι → ℝ} (h : ∀ i ∈ S.s, X i = Y i) :
    S.mean X = S.mean Y :=
  sum_congr rfl fun i hi => congrArg (S.w i * ·) (h i hi)

/-- Expectation preserves subtraction.
-/
theorem mean_sub (X Y : ι → ℝ) :
    S.mean (fun i => X i - Y i) = S.mean X - S.mean Y := by
  simp only [mean, mul_sub, sum_sub_distrib]

/-- Finite sums can be pulled out of expectation.
-/
theorem mean_sum (t : Finset κ) (X : κ → ι → ℝ) :
    S.mean (fun i => ∑ p ∈ t, X p i) = ∑ p ∈ t, S.mean (X p) := by
  simp only [mean, mul_sum]
  exact sum_comm

/-- Expansion of the squared deviation from any center.
-/
theorem mean_sq_sub (X : ι → ℝ) (a : ℝ) :
    S.mean (fun i => (X i - a) ^ 2) =
      S.mean (fun i => X i ^ 2) - 2 * a * S.mean X + a ^ 2 := by
  have h : (fun i => (X i - a) ^ 2) =
      fun i => (X i ^ 2 - (2 * a) * X i) + a ^ 2 := by
    funext i
    ring
  rw [h, S.mean_add, S.mean_sub, S.mean_const_mul, S.mean_const]

/-- Variance equals the second moment minus the squared mean.
-/
theorem variance_eq_mean_sq_sub (X : ι → ℝ) :
    S.variance X = S.mean (fun i => X i ^ 2) - (S.mean X) ^ 2 := by
  rw [variance, S.mean_sq_sub]
  ring

/-- Centering at the mean minimizes the mean squared deviation.
-/
theorem variance_le_mean_sq_sub (X : ι → ℝ) (a : ℝ) :
    S.variance X ≤ S.mean (fun i => (X i - a) ^ 2) := by
  rw [S.variance_eq_mean_sq_sub, S.mean_sq_sub]
  nlinarith [sq_nonneg (S.mean X - a)]

/-- Variance is bounded by the second moment.
-/
theorem variance_le_mean_sq (X : ι → ℝ) :
    S.variance X ≤ S.mean (fun i => X i ^ 2) := by
  rw [S.variance_eq_mean_sq_sub]
  nlinarith [sq_nonneg (S.mean X)]

/-- A deterministic shift leaves variance unchanged (Proposition, Part 3).
-/
theorem variance_add_const (X : ι → ℝ) (a : ℝ) :
    S.variance (fun i => X i + a) = S.variance X := by
  rw [variance, S.mean_add, S.mean_const]
  exact S.mean_congr fun i _ => by congr 1; ring

/-- The variance of a sum is at most twice the sum of variances.
-/
theorem variance_add_le (X Y : ι → ℝ) :
    S.variance (fun i => X i + Y i) ≤ 2 * (S.variance X + S.variance Y) := by
  rw [variance, S.mean_add]
  calc S.mean (fun i => (X i + Y i - (S.mean X + S.mean Y)) ^ 2)
      ≤ S.mean (fun i => 2 * ((X i - S.mean X) ^ 2 + (Y i - S.mean Y) ^ 2)) := by
        apply S.mean_mono
        intro i _
        nlinarith [sq_nonneg ((X i - S.mean X) - (Y i - S.mean Y))]
    _ = 2 * (S.variance X + S.variance Y) := by
        rw [S.mean_const_mul, S.mean_add]
        rfl

/-- The three remainder components cost a factor of three in Proposition.
-/
theorem variance_add_add_le (X Y Z : ι → ℝ) :
    S.variance (fun i => X i + Y i + Z i) ≤
      3 * (S.variance X + S.variance Y + S.variance Z) := by
  rw [variance, S.mean_add, S.mean_add]
  calc S.mean (fun i => (X i + Y i + Z i - (S.mean X + S.mean Y + S.mean Z)) ^ 2)
      ≤ S.mean (fun i => 3 * ((X i - S.mean X) ^ 2 +
          (Y i - S.mean Y) ^ 2 + (Z i - S.mean Z) ^ 2)) := by
        apply S.mean_mono
        intro i _
        nlinarith [sq_nonneg ((X i - S.mean X) - (Y i - S.mean Y)),
          sq_nonneg ((X i - S.mean X) - (Z i - S.mean Z)),
          sq_nonneg ((Y i - S.mean Y) - (Z i - S.mean Z))]
    _ = 3 * (S.variance X + S.variance Y + S.variance Z) := by
        rw [S.mean_const_mul, S.mean_add, S.mean_add]
        rfl

/-- Covariance in the finite sample, used in Parts 1 and 3 of Proposition.
-/
noncomputable def covariance (X Y : ι → ℝ) : ℝ :=
  S.mean (fun i => X i * Y i) - S.mean X * S.mean Y

/-- The diagonal covariance is the variance.
-/
theorem covariance_self (X : ι → ℝ) : S.covariance X X = S.variance X := by
  simp only [covariance, S.variance_eq_mean_sq_sub, pow_two]

/-- Covariance is symmetric.
-/
theorem covariance_comm (X Y : ι → ℝ) : S.covariance X Y = S.covariance Y X := by
  simp only [covariance, mul_comm]

/-- Covariance depends only on observable values on the sample support.
-/
theorem covariance_congr {X X' Y Y' : ι → ℝ}
    (hX : ∀ i ∈ S.s, X i = X' i) (hY : ∀ i ∈ S.s, Y i = Y' i) :
    S.covariance X Y = S.covariance X' Y' := by
  have hprod : S.mean (fun i => X i * Y i) = S.mean (fun i => X' i * Y' i) :=
    S.mean_congr fun i hi => by rw [hX i hi, hY i hi]
  rw [covariance, covariance, hprod, S.mean_congr hX, S.mean_congr hY]

/-- Variance depends only on observable values on the sample support.
-/
theorem variance_congr {X Y : ι → ℝ} (h : ∀ i ∈ S.s, X i = Y i) :
    S.variance X = S.variance Y := by
  rw [← S.covariance_self, ← S.covariance_self]
  exact S.covariance_congr h h

/-- Covariance preserves finite sums in its first argument.
-/
theorem covariance_sum_left (t : Finset κ) (X : κ → ι → ℝ) (Y : ι → ℝ) :
    S.covariance (fun i => ∑ p ∈ t, X p i) Y =
      ∑ p ∈ t, S.covariance (X p) Y := by
  simp only [covariance, sum_mul, S.mean_sum, sum_sub_distrib]

/-- Covariance preserves finite sums in its second argument.
-/
theorem covariance_sum_right (t : Finset κ) (X : ι → ℝ) (Y : κ → ι → ℝ) :
    S.covariance X (fun i => ∑ p ∈ t, Y p i) =
      ∑ p ∈ t, S.covariance X (Y p) := by
  rw [S.covariance_comm, S.covariance_sum_left]
  exact sum_congr rfl fun p _ => S.covariance_comm _ _

/-- Scalars multiply covariance bilinearly.
-/
theorem covariance_const_mul (a b : ℝ) (X Y : ι → ℝ) :
    S.covariance (fun i => a * X i) (fun i => b * Y i) = a * b * S.covariance X Y := by
  have h : (fun i => a * X i * (b * Y i)) = fun i => (a * b) * (X i * Y i) := by
    funext i
    ring
  rw [covariance, h, S.mean_const_mul, S.mean_const_mul, S.mean_const_mul, covariance]
  ring

/-- Exact covariance expansion of a weighted finite sum.
-/
theorem variance_sum_eq_covariance (t : Finset κ) (a : κ → ℝ) (X : κ → ι → ℝ) :
    S.variance (fun i => ∑ p ∈ t, a p * X p i) =
      ∑ p ∈ t, ∑ q ∈ t, a p * a q * S.covariance (X p) (X q) := by
  rw [← S.covariance_self, S.covariance_sum_left]
  apply sum_congr rfl
  intro p _
  rw [S.covariance_sum_right]
  exact sum_congr rfl fun q _ => S.covariance_const_mul _ _ _ _

/-- Explicit propagation of first- and second-moment errors to covariance.
This is the uniform CRT error estimate in Proposition.
-/
theorem abs_covariance_le_of_moment_errors (X Y : ι → ℝ) (μ ν η θ : ℝ)
    (hη : 0 ≤ η) (hμ : |μ| ≤ 1) (hν : |ν| ≤ 1)
    (hX : |S.mean X - μ| ≤ η) (hY : |S.mean Y - ν| ≤ η)
    (hXY : |S.mean (fun i => X i * Y i) - μ * ν| ≤ θ) :
    |S.covariance X Y| ≤ θ + 2 * η + η ^ 2 := by
  have h1 : |μ * (S.mean Y - ν)| ≤ η := by
    rw [abs_mul]
    exact (mul_le_mul hμ hY (abs_nonneg _) (by norm_num)).trans_eq (one_mul η)
  have h2 : |ν * (S.mean X - μ)| ≤ η := by
    rw [abs_mul]
    exact (mul_le_mul hν hX (abs_nonneg _) (by norm_num)).trans_eq (one_mul η)
  have h3 : |(S.mean X - μ) * (S.mean Y - ν)| ≤ η ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hX hY (abs_nonneg _) hη
  rw [abs_le] at h1 h2 h3 hXY ⊢
  unfold covariance
  constructor <;> nlinarith

/-- A uniform bound on an observable bounds its variance (Proposition, Part 1).
-/
theorem variance_le_sq_of_abs_le (X : ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ i ∈ S.s, |X i| ≤ M) : S.variance X ≤ M ^ 2 := by
  refine (S.variance_le_mean_sq X).trans ?_
  calc S.mean (fun i => X i ^ 2) ≤ S.mean (fun _ => M ^ 2) := by
        apply S.mean_mono
        intro i hi
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (X i)) hM).mpr (hX i hi)
    _ = M ^ 2 := S.mean_const _

/-- Absolute first-moment errors add under finite summation.
-/
theorem abs_mean_sum_sub_sum_le (t : Finset κ) (X : κ → ι → ℝ) (μ : κ → ℝ)
    {η : ℝ} (hX : ∀ p ∈ t, |S.mean (X p) - μ p| ≤ η) :
    |S.mean (fun i => ∑ p ∈ t, X p i) - ∑ p ∈ t, μ p| ≤ t.card * η := by
  rw [S.mean_sum, ← sum_sub_distrib]
  calc |∑ p ∈ t, (S.mean (X p) - μ p)|
      ≤ ∑ p ∈ t, |S.mean (X p) - μ p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ t, η := sum_le_sum hX
    _ = t.card * η := by simp

/-- Absolute errors for all pairs add quadratically in the number of coordinates.
No bound on the CRT moduli is needed in this step of Proposition.
-/
theorem abs_mean_sum_mul_sum_sub_le (t : Finset κ) (X Y : κ → ι → ℝ)
    (μ ν : κ → ℝ) {θ : ℝ}
    (hXY : ∀ p ∈ t, ∀ q ∈ t,
      |S.mean (fun i => X p i * Y q i) - μ p * ν q| ≤ θ) :
    |S.mean (fun i => (∑ p ∈ t, X p i) * (∑ q ∈ t, Y q i)) -
      (∑ p ∈ t, μ p) * (∑ q ∈ t, ν q)| ≤ (t.card : ℝ) ^ 2 * θ := by
  have hprod (x y : κ → ℝ) : (∑ p ∈ t, x p) * (∑ q ∈ t, y q) =
      ∑ p ∈ t, ∑ q ∈ t, x p * y q := by
    rw [sum_mul]
    simp only [mul_sum]
  simp_rw [hprod, S.mean_sum]
  rw [← sum_sub_distrib]
  calc |∑ p ∈ t, ((∑ q ∈ t, S.mean (fun i => X p i * Y q i)) -
        ∑ q ∈ t, μ p * ν q)|
      ≤ ∑ p ∈ t, |(∑ q ∈ t, S.mean (fun i => X p i * Y q i)) -
          ∑ q ∈ t, μ p * ν q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ t, (t.card : ℝ) * θ := by
        apply sum_le_sum
        intro p hp
        rw [← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans <|
          (sum_le_sum (hXY p hp)).trans_eq (by simp)
    _ = (t.card : ℝ) ^ 2 * θ := by simp; ring

/-- Summing `A` approximate geometric tails costs at most `4 A² η` in covariance.
The only restriction is `η ≤ 1`, not a restriction on any CRT modulus
(Proposition, Part 3).
-/
theorem abs_covariance_sums_le (t : Finset κ) (X Y : κ → ι → ℝ) (μ ν : κ → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hμ : |∑ p ∈ t, μ p| ≤ 1) (hν : |∑ p ∈ t, ν p| ≤ 1)
    (hX : ∀ p ∈ t, |S.mean (X p) - μ p| ≤ η)
    (hY : ∀ p ∈ t, |S.mean (Y p) - ν p| ≤ η)
    (hXY : ∀ p ∈ t, ∀ q ∈ t,
      |S.mean (fun i => X p i * Y q i) - μ p * ν q| ≤ η) :
    |S.covariance (fun i => ∑ p ∈ t, X p i) (fun i => ∑ p ∈ t, Y p i)| ≤
      4 * (t.card : ℝ) ^ 2 * η := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp [covariance, S.mean_const]
  have hcard : (1 : ℝ) ≤ t.card := by exact_mod_cast ht.card_pos
  have h := S.abs_covariance_le_of_moment_errors _ _ _ _ (t.card * η)
    ((t.card : ℝ) ^ 2 * η) (by positivity) hμ hν
    (S.abs_mean_sum_sub_sum_le t X μ hX) (S.abs_mean_sum_sub_sum_le t Y ν hY)
    (S.abs_mean_sum_mul_sum_sub_le t X Y μ ν hXY)
  have hsq : ((t.card : ℝ) * η) ^ 2 ≤ (t.card : ℝ) ^ 2 * η := by
    have hηsq : η ^ 2 ≤ η := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hηsq (sq_nonneg (t.card : ℝ))
    nlinarith
  have hlin : (t.card : ℝ) * η ≤ (t.card : ℝ) ^ 2 * η :=
    mul_le_mul_of_nonneg_right (by nlinarith) hη
  linarith

/-- Off-diagonal covariance control bounds the variance of a weighted sum.
The explicit coefficient is independent of the support and arithmetic parameters
in Proposition.
-/
theorem variance_weighted_sum_le (t : Finset κ) (a : κ → ℝ) (X : κ → ι → ℝ)
    (v : κ → ℝ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (ha : ∀ p ∈ t, |a p| ≤ M) (hv : ∀ p ∈ t, S.variance (X p) ≤ v p)
    (hc : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → |S.covariance (X p) (X q)| ≤ δ) :
    S.variance (fun i => ∑ p ∈ t, a p * X p i) ≤
      M ^ 2 * ((∑ p ∈ t, v p) + (t.card : ℝ) ^ 2 * δ) := by
  classical
  have hpair : ∀ p ∈ t, ∀ q ∈ t,
      a p * a q * S.covariance (X p) (X q) ≤
        M ^ 2 * ((if p = q then v p else 0) + δ) := by
    intro p hp q hq
    by_cases hpq : p = q
    · subst q
      rw [if_pos rfl, S.covariance_self, ← pow_two]
      have hv0 : 0 ≤ v p := (S.variance_nonneg _).trans (hv p hp)
      have ha2 : (a p) ^ 2 ≤ M ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (a p)) hM).mpr (ha p hp)
      calc (a p) ^ 2 * S.variance (X p) ≤ (a p) ^ 2 * v p :=
            mul_le_mul_of_nonneg_left (hv p hp) (sq_nonneg _)
        _ ≤ M ^ 2 * v p := mul_le_mul_of_nonneg_right ha2 hv0
        _ ≤ M ^ 2 * (v p + δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    · rw [if_neg hpq, zero_add]
      calc a p * a q * S.covariance (X p) (X q)
          ≤ |a p * a q * S.covariance (X p) (X q)| := le_abs_self _
        _ = (|a p| * |a q|) * |S.covariance (X p) (X q)| := by
            rw [abs_mul, abs_mul]
        _ ≤ (M * M) * δ := mul_le_mul
            (mul_le_mul (ha p hp) (ha q hq) (abs_nonneg _) hM)
            (hc p hp q hq hpq) (abs_nonneg _) (mul_self_nonneg M)
        _ = M ^ 2 * δ := by ring
  rw [S.variance_sum_eq_covariance]
  calc (∑ p ∈ t, ∑ q ∈ t, a p * a q * S.covariance (X p) (X q))
      ≤ ∑ p ∈ t, ∑ q ∈ t, M ^ 2 * ((if p = q then v p else 0) + δ) :=
        sum_le_sum fun p hp => sum_le_sum (hpair p hp)
    _ = ∑ p ∈ t, M ^ 2 * (v p + (t.card : ℝ) * δ) := by
        apply sum_congr rfl
        intro p hp
        rw [← mul_sum, sum_add_distrib]
        simp [hp]
    _ = M ^ 2 * ((∑ p ∈ t, v p) + (t.card : ℝ) ^ 2 * δ) := by
        rw [← mul_sum, sum_add_distrib]
        simp only [sum_const, nsmul_eq_mul]
        ring

/-- A zero-one observable has variance at most its mean (Proposition, Part 1).
-/
theorem variance_le_mean_of_zero_one (X : ι → ℝ)
    (hX : ∀ i ∈ S.s, X i = 0 ∨ X i = 1) : S.variance X ≤ S.mean X := by
  refine (S.variance_le_mean_sq X).trans_eq ?_
  apply S.mean_congr
  intro i hi
  rcases hX i hi with h | h <;> rw [h] <;> norm_num

/-- Approximate independent Bernoulli moments give a uniform weighted variance
bound. This is the finite arithmetic input for Part 1 of Proposition.
-/
theorem variance_weighted_zero_one_sum_le (t : Finset κ) (a : κ → ℝ)
    (X : κ → ι → ℝ) (μ : κ → ℝ) {M η : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : ∀ p ∈ t, |a p| ≤ M)
    (hμ : ∀ p ∈ t, |μ p| ≤ 1)
    (hX : ∀ p ∈ t, ∀ i ∈ S.s, X p i = 0 ∨ X p i = 1)
    (hmean : ∀ p ∈ t, |S.mean (X p) - μ p| ≤ η)
    (hpair : ∀ p ∈ t, ∀ q ∈ t, p ≠ q →
      |S.mean (fun i => X p i * X q i) - μ p * μ q| ≤ η) :
    S.variance (fun i => ∑ p ∈ t, a p * X p i) ≤
      M ^ 2 * ((∑ p ∈ t, μ p) +
        ((t.card : ℝ) + 4 * (t.card : ℝ) ^ 2) * η) := by
  have hv : ∀ p ∈ t, S.variance (X p) ≤ μ p + η := by
    intro p hp
    have hmeanp := (abs_le.mp (hmean p hp)).2
    exact (S.variance_le_mean_of_zero_one _ (hX p hp)).trans (by linarith)
  have hc : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → |S.covariance (X p) (X q)| ≤ 4 * η := by
    intro p hp q hq hpq
    have h := S.abs_covariance_le_of_moment_errors (X p) (X q) (μ p) (μ q) η η
      hη (hμ p hp) (hμ q hq) (hmean p hp) (hmean q hq) (hpair p hp q hq hpq)
    have hsq : η ^ 2 ≤ η := by nlinarith
    linarith
  refine (S.variance_weighted_sum_le t a X (fun p => μ p + η) hM
    (by positivity : 0 ≤ 4 * η) ha hv hc).trans_eq ?_
  rw [sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul]
  ring

end LambertDigits.Averages.Sample
