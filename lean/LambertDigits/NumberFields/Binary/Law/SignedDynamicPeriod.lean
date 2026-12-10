import LambertDigits.NumberFields.Binary.Law.DynamicMarkPeriod
import LambertDigits.NumberFields.Binary.SignedMarks

/-! # The actual growing period for the signed Case II mark

The full signed period is exactly the original type modulus at the
fixed doubled character level. Its logarithmic size and coprimality are
proved uniformly over the actual inner source and prime window.
-/
noncomputable section
open Filter Finset LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Binary.Law

/-- The diagonal type modulus has a polynomial logarithmic bound for
any fixed positive level. -/
theorem fixedTypeModulusLogBound {q : ℕ} (hq : 0 < q)
    {X : ℝ} (hlam : 1 ≤ lambda X) :
    Real.log (LambertDigits.Binary.typeModulus q (P X) (2 * P X) : ℝ) ≤
      ((q : ℝ) + 24) * lambda X ^ 36 := by
  have hlam0 : 0 < lambda X := by linarith
  have hpow : (1 : ℝ) ≤ lambda X ^ 12 := one_le_pow₀ hlam
  have hP1 : (1 : ℝ) ≤ P X := hpow.trans (Nat.le_ceil _)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ lambda X ^ 12 by positivity)
  change (P X : ℝ) < lambda X ^ 12 + 1 at hceil
  have hP : (P X : ℝ) ≤ 2 * lambda X ^ 12 := by linarith
  have hlog := typeModulusLogBound hq (P X) (2 * P X)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hlog
  change Real.log (LambertDigits.Binary.typeModulus q (P X) (2 * P X) : ℝ) ≤
    Real.log q + (2 * P X + 1 : ℝ) * (P X : ℝ) ^ 2 at hlog
  have hpoly : (2 * P X + 1 : ℝ) * (P X : ℝ) ^ 2 ≤ 24 * lambda X ^ 36 := by
    calc
      _ ≤ (3 * (P X : ℝ)) * (P X : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 3 * (P X : ℝ) ^ 3 := by ring
      _ ≤ 3 * (2 * lambda X ^ 12) ^ 3 := by gcongr
      _ = _ := by ring
  have hqpow : Real.log (q : ℝ) ≤ (q : ℝ) * lambda X ^ 36 :=
    (Real.log_le_self (Nat.cast_nonneg q)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg q) (one_le_pow₀ hlam))
  calc
    _ ≤ Real.log q + (2 * P X + 1 : ℝ) * (P X : ℝ) ^ 2 := hlog
    _ ≤ (q : ℝ) * lambda X ^ 36 + 24 * lambda X ^ 36 := add_le_add hqpow hpoly
    _ = _ := by ring

/-- Every fixed positive level is admitted at every inner source scale. -/
theorem fixedTypeModulusLeInnerPower {q : ℕ} (hq : 0 < q) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      (LambertDigits.Binary.typeModulus q (P X) (2 * P X) : ℝ) ≤ u ^ a := by
  let C : ℝ := (q : ℝ) + 24
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ),
    ((Real.tendsto_exp_div_pow_atTop 36).comp lambda_tendsto).eventually_ge_atTop
      (2 * C / a)] with X hlam hX hexp
  intro u hu
  have hlam0 : 0 < lambda X := by linarith
  have hX0 : 0 < X := by linarith
  have hsqrt : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hu0 : 0 < u := hsqrt.trans_le hu
  have hpow : (2 * C / a) * lambda X ^ 36 ≤ Real.exp (lambda X) :=
    (le_div_iff₀ (pow_pos hlam0 36)).mp hexp
  rw [show Real.exp (lambda X) = Real.log X from Real.exp_log (Real.log_pos hX)] at hpow
  have hlogscale : 2 * C * lambda X ^ 36 ≤ a * Real.log X := by
    calc
      _ = a * ((2 * C / a) * lambda X ^ 36) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow ha.le
  have hlogu := Real.log_le_log hsqrt hu
  rw [Real.log_sqrt hX0.le] at hlogu
  have hlogQ : Real.log (LambertDigits.Binary.typeModulus q (P X) (2 * P X) : ℝ) ≤ a * Real.log u := by
    calc
      _ ≤ C * lambda X ^ 36 := fixedTypeModulusLogBound hq hlam
      _ ≤ a * (Real.log X / 2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogu ha.le
  have hQpos : (0 : ℝ) < LambertDigits.Binary.typeModulus q (P X) (2 * P X) := by
    exact_mod_cast LambertDigits.Binary.typeModulus_pos hq (P X) (2 * P X)
  rw [Real.rpow_def_of_pos hu0]
  calc
    (LambertDigits.Binary.typeModulus q (P X) (2 * P X) : ℝ) = Real.exp (Real.log (LambertDigits.Binary.typeModulus q (P X) (2 * P X) : ℝ)) :=
      (Real.exp_log hQpos).symm
    _ ≤ Real.exp (a * Real.log u) := Real.exp_le_exp.mpr hlogQ
    _ = _ := by rw [mul_comm a]

/-- Four actual periods fit inside every inner source interval eventually. -/
theorem fixedTypeModulusFourLeInner {q : ℕ} (hq : 0 < q) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      4 * (LambertDigits.Binary.typeModulus q (P X) (2 * P X) : ℝ) ≤ u := by
  filter_upwards [fixedTypeModulusLeInnerPower hq (1 / 2) (by norm_num),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 16] with X hQ hX
  intro u hu
  have hu16 : 16 ≤ u := hX.trans hu
  have hu0 : 0 ≤ u := by linarith
  have hQ' : (LambertDigits.Binary.typeModulus q (P X) (2 * P X) : ℝ) ≤ Real.sqrt u := by
    simpa only [Real.sqrt_eq_rpow] using hQ u hu
  have hs : 4 ≤ Real.sqrt u := by
    have he : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    simpa only [he] using Real.sqrt_le_sqrt hu16
  have hsu : 4 * Real.sqrt u ≤ u := by
    nlinarith [Real.sq_sqrt hu0,
      mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg u)]
  linarith

/-- The true signed period, including the character level and parity. -/
def dynamicSignedPeriod (q : ℕ) (X : ℝ) : ℕ :=
  signedPeriod q (signedLocalModulus (P X) (2 * P X))

/-- The original type modulus is exactly the signed period, with doubled level. -/
theorem dynamicSignedPeriod_eq_typeModulus (q : ℕ) (X : ℝ) :
    dynamicSignedPeriod q X = LambertDigits.Binary.typeModulus (2 * q) (P X) (2 * P X) := rfl

theorem dynamicSignedPeriod_pos {q : ℕ} (hq : 0 < q) (X : ℝ) :
    0 < dynamicSignedPeriod q X :=
  signedPeriod_pos hq (signedLocalModulus_pos _ _)

/-- Case II: the actual signed period satisfies
any fixed positive-power budget throughout the full inner source range.
-/
theorem dynamicSignedPeriodLeInnerPower {q : ℕ} (hq : 0 < q) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      (dynamicSignedPeriod q X : ℝ) ≤ u ^ a := by
  simpa only [dynamicSignedPeriod_eq_typeModulus] using
    fixedTypeModulusLeInnerPower (show 0 < 2 * q by omega) a ha

/-- The period budget used by the original two-offset coupling. -/
theorem dynamicSignedPeriodLeEighthPower {q : ℕ} (hq : 0 < q) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      (dynamicSignedPeriod q X : ℝ) ≤ u ^ (1 / 8 : ℝ) :=
  dynamicSignedPeriodLeInnerPower hq (1 / 8) (by norm_num)

/-- All signed residue classes are nonempty in the actual inner source. -/
theorem dynamicSignedPeriodFourLeInner {q : ℕ} (hq : 0 < q) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      4 * (dynamicSignedPeriod q X : ℝ) ≤ u := by
  simpa only [dynamicSignedPeriod_eq_typeModulus] using
    fixedTypeModulusFourLeInner (show 0 < 2 * q by omega)

/-- Every actual middle prime is coprime to the true signed period. -/
theorem dynamicSignedPeriodCoprimePrimes {q : ℕ} (hq : 0 < q) :
    ∀ᶠ X : ℝ in atTop, ∀ p : ℕ, p.Prime → P X < p →
      p.Coprime (dynamicSignedPeriod q X) := by
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto.eventually_ge_atTop (2 * q)] with X hX
  intro p hp hPp
  rw [dynamicSignedPeriod_eq_typeModulus]
  exact primeCoprimeTypeModulus (show 0 < 2 * q by omega) hp hX hPp

/-- Coprimality holds on the literal two-offset prime window. -/
theorem dynamicSignedPeriodCoprimeWindow {q : ℕ} (hq : 0 < q) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, ∀ p : ℕ, p ∈ twoShiftPrimeWindow X u →
      p.Coprime (dynamicSignedPeriod q X) := by
  filter_upwards [dynamicSignedPeriodCoprimePrimes hq] with X hcop
  intro u p hp
  obtain ⟨hpTop, hpLow⟩ := Finset.mem_filter.mp hp
  exact hcop p (Nat.prime_of_mem_primesLE hpTop) hpLow

end LambertDigits.NumberFields.Binary.Law
