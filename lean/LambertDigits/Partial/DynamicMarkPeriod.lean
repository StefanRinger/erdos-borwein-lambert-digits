import LambertDigits.NumberFields.Galois.ResonanceMarksApproximation
import LambertDigits.Collision.MarksModel

/-! # A dynamic exact mark-and-phase period

The existing periodic label is used with the diagonal cap `(P,2P)`.
Its exceptional density is at most `2/P`. Its actual modulus has
polynomial logarithm in `lambda`, so it is admitted by the original
active two-offset coupling at every inner real source scale.

The growth comparison adapts LambertDigits.Collision.MarksModel to the actual
LambertDigits.Binary.typeModulus, including the fixed phase period.
-/
noncomputable section
open Filter Finset LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.Partial

/-- Paper: prop:res-collision-upper (Proposition 3.4), the exact finite
period used in the common proof of thm:res-partial (Theorem 3.19(ii)).
-/
def dynamicMarkPeriod {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (r : ℕ) (X : ℝ) : ℕ := d.markPeriod r (P X) (2 * P X)

/-- Paper: prop:res-collision-upper (Proposition 3.4), the original
joint mark/phase label is periodic with its actual dynamic modulus. -/
theorem dynamicMarkLabelPeriodic {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (r : ℕ) (X : ℝ) :
    Function.Periodic (d.periodicMarkLabel r (P X) (2 * P X))
      (dynamicMarkPeriod d r X) :=
  d.periodicMarkLabel_periodic r (P X) (2 * P X)

/-- Paper: prop:res-collision-upper (Proposition 3.4), the elementary
logarithmic bound retains both the original phase period and every local cap. -/
theorem typeModulusLogBound {q : ℕ} (hq : 0 < q) (P k : ℕ) :
    Real.log (LambertDigits.Binary.typeModulus q P k : ℝ) ≤
      Real.log (q : ℝ) + (k + 1 : ℝ) * (P : ℝ) ^ 2 := by
  have hcard : P.primesLE.card ≤ P := by
    rw [Nat.primesLE_eq_filter_Ioc_zero]
    simpa using Finset.card_filter_le (Ioc 0 P) Nat.Prime
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hprod : (∏ p ∈ P.primesLE, (p : ℝ) ^ (k + 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero)
  have he : Real.log (LambertDigits.Binary.typeModulus q P k : ℝ) =
      Real.log q + ∑ p ∈ P.primesLE, (k + 1 : ℝ) * Real.log (p : ℝ) := by
    simp only [LambertDigits.Binary.typeModulus, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
    rw [Real.log_mul hqR hprod, Real.log_prod]
    · simp only [Real.log_pow, Nat.cast_add, Nat.cast_one]
    · intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero)
  rw [he]
  apply add_le_add le_rfl
  calc
    (∑ p ∈ P.primesLE, (k + 1 : ℝ) * Real.log (p : ℝ)) ≤
        ∑ _p ∈ P.primesLE, (k + 1 : ℝ) * (P : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.log_le_self (Nat.cast_nonneg p)).trans
        (by exact_mod_cast Nat.le_of_mem_primesLE hp)
    _ = (P.primesLE.card : ℝ) * ((k + 1 : ℝ) * (P : ℝ)) := by simp
    _ ≤ (P : ℝ) * ((k + 1 : ℝ) * (P : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

/-- Paper: prop:res-collision-upper (Proposition 3.4), the dynamic
period has logarithm bounded by a fixed polynomial of lambda. -/
theorem dynamicMarkPeriodLogBound {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (r : ℕ) {X : ℝ} (hlam : 1 ≤ lambda X) :
    Real.log (dynamicMarkPeriod d r X : ℝ) ≤
      ((LambertDigits.Binary.phasePeriod r t : ℝ) + 24) * lambda X ^ 36 := by
  let q := LambertDigits.Binary.phasePeriod r t
  have hq : 0 < q := d.markPhasePeriod_pos r
  have hlam0 : 0 < lambda X := by linarith
  have hpow : (1 : ℝ) ≤ lambda X ^ 12 := one_le_pow₀ hlam
  have hP1 : (1 : ℝ) ≤ P X := hpow.trans (Nat.le_ceil _)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ lambda X ^ 12 by positivity)
  change (P X : ℝ) < lambda X ^ 12 + 1 at hceil
  have hP : (P X : ℝ) ≤ 2 * lambda X ^ 12 := by linarith
  have hlog := typeModulusLogBound hq (P X) (2 * P X)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hlog
  change Real.log (dynamicMarkPeriod d r X : ℝ) ≤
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

/-- Paper: prop:res-collision-upper (Proposition 3.4), the actual
joint-label modulus is admitted at every inner real scale, for any
fixed positive power. In particular use a=1/8 for Lemma.
-/
theorem dynamicMarkPeriodLeInnerPower {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (r : ℕ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      (dynamicMarkPeriod d r X : ℝ) ≤ u ^ a := by
  let C : ℝ := (LambertDigits.Binary.phasePeriod r t : ℝ) + 24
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
  have hlogQ : Real.log (dynamicMarkPeriod d r X : ℝ) ≤ a * Real.log u := by
    calc
      _ ≤ C * lambda X ^ 36 := dynamicMarkPeriodLogBound d r hlam
      _ ≤ a * (Real.log X / 2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogu ha.le
  have hQpos : (0 : ℝ) < dynamicMarkPeriod d r X := by
    exact_mod_cast d.markPeriod_pos r (P X) (2 * P X)
  rw [Real.rpow_def_of_pos hu0]
  calc
    (dynamicMarkPeriod d r X : ℝ) = Real.exp (Real.log (dynamicMarkPeriod d r X : ℝ)) :=
      (Real.exp_log hQpos).symm
    _ ≤ Real.exp (a * Real.log u) := Real.exp_le_exp.mpr hlogQ
    _ = _ := by rw [mul_comm a]

/-- Paper: prop:res-collision-upper (Proposition 3.4), the actual
periodic source classes are nonempty throughout the inner scale range. -/
theorem dynamicMarkPeriodFourLeInner {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (r : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      4 * (dynamicMarkPeriod d r X : ℝ) ≤ u := by
  filter_upwards [dynamicMarkPeriodLeInnerPower d r (1 / 2) (by norm_num),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 16] with X hQ hX
  intro u hu
  have hu16 : 16 ≤ u := hX.trans hu
  have hu0 : 0 ≤ u := by linarith
  have hQ' : (dynamicMarkPeriod d r X : ℝ) ≤ Real.sqrt u := by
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

/-- Paper: prop:res-collision-upper (Proposition 3.4), each selected
middle prime is coprime to the original joint-label period. -/
theorem primeCoprimeTypeModulus {q P k p : ℕ} (hq : 0 < q)
    (hp : p.Prime) (hqP : q ≤ P) (hPp : P < p) :
    p.Coprime (LambertDigits.Binary.typeModulus q P k) := by
  unfold LambertDigits.Binary.typeModulus
  apply Nat.Coprime.mul_right
  · apply hp.coprime_iff_not_dvd.mpr
    intro hdiv
    have hpq := Nat.le_of_dvd hq hdiv
    omega
  · apply Nat.coprime_prod_right_iff.mpr
    intro v hv
    apply Nat.Coprime.pow_right
    apply (Nat.coprime_primes hp (Nat.prime_of_mem_primesLE hv)).mpr
    intro heq
    have hvP := Nat.le_of_mem_primesLE hv
    omega

/-- Paper: prop:res-collision-upper (Proposition 3.4), the coprimality
is uniform over all primes in the actual active middle window. -/
theorem dynamicMarkPeriodCoprimePrimes {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (r : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ p : ℕ, p.Prime → P X < p →
      p.Coprime (dynamicMarkPeriod d r X) := by
  have hP : Tendsto P atTop atTop := by
    exact tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp
      lambda_tendsto)
  filter_upwards [hP.eventually_ge_atTop (LambertDigits.Binary.phasePeriod r t)] with X hX
  intro p hp hPp
  exact primeCoprimeTypeModulus (d.markPhasePeriod_pos r) hp hX hPp

/-- Paper: prop:res-collision-upper (Proposition 3.4), the actual
prime-window definition retains the strict natural cutoff P. Reading this
stronger fact avoids weakening it to the real inequality lambda^12 < p. -/
theorem dynamicMarkPeriodCoprimeWindow {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (r : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, ∀ p : ℕ, p ∈ twoShiftPrimeWindow X u →
      p.Coprime (dynamicMarkPeriod d r X) := by
  filter_upwards [dynamicMarkPeriodCoprimePrimes d r] with X hcop
  intro u p hp
  obtain ⟨hpTop, hpLow⟩ := Finset.mem_filter.mp hp
  exact hcop p (Nat.prime_of_mem_primesLE hpTop) hpLow

/-- Paper: prop:res-collision-upper (Proposition 3.4), the actual
mark cutoff eventually contains every fixed exceptional prime. -/
theorem dynamicMarkExceptionalPrimesBound {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) :
    ∀ᶠ X : ℝ in atTop, ∀ p ∈ d.factors.S₀, p ≤ P X := by
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.P_tendsto.eventually_ge_atTop
    (d.factors.S₀.sup id)] with X hP
  intro p hp
  exact (Finset.le_sup (f := id) hp).trans hP

/-- Paper: prop:res-collision-upper (Proposition 3.4), the diagonal
joint mark/phase approximation is already strong enough for all short gaps. -/
theorem dynamicMarkErrorLe {X : ℝ} (hlam : 1 ≤ lambda X) :
    LambertDigits.Binary.badTypeError (P X) (2 * P X) ≤ 2 / lambda X ^ 12 := by
  have hlam0 : 0 < lambda X := by linarith
  have hP : lambda X ^ 12 ≤ (P X : ℝ) := Nat.le_ceil _
  have hP0 : (0 : ℝ) < P X := (pow_pos hlam0 _).trans_le hP
  exact (LambertDigits.Binary.badTypeError_diagonal_le (by exact_mod_cast hP0)).trans
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos hlam0 _) hP)

/-- Paper: prop:res-collision-upper (Proposition 3.4), the dynamic
approximation error remains negligible even before the absolute kernel
weights are summed. The source gap count and kernel width are explicit. -/
theorem dynamicMarkErrorGapRate :
    Tendsto (fun X => (H X : ℝ) * LambertDigits.Binary.badTypeError (P X) (2 * P X) / L₀ X)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun X => 4 / lambda X ^ (10 : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (10 : ℕ) ≠ 0)).comp lambda_tendsto)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with X hlam
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (LambertDigits.Binary.badTypeError_nonneg _ _)) (Real.rpow_nonneg hlam _)
  · filter_upwards [eventually_H_le_two_sq, lambda_tendsto.eventually_ge_atTop 1]
      with X hH hlam
    have hlam0 : 0 < lambda X := by linarith
    have hL : 1 ≤ L₀ X := Real.one_le_rpow hlam (by norm_num : (0 : ℝ) ≤ 1 / 4)
    calc
      _ ≤ (H X : ℝ) * LambertDigits.Binary.badTypeError (P X) (2 * P X) :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _)
          (LambertDigits.Binary.badTypeError_nonneg _ _)) hL
      _ ≤ (2 * lambda X ^ (2 : ℕ)) * (2 / lambda X ^ (12 : ℕ)) :=
        mul_le_mul hH (dynamicMarkErrorLe hlam)
          (LambertDigits.Binary.badTypeError_nonneg _ _) (by positivity)
      _ = 4 / lambda X ^ (10 : ℕ) := by field_simp; ring

end LambertDigits.Partial
#print axioms LambertDigits.Partial.dynamicMarkLabelPeriodic
#print axioms LambertDigits.Partial.typeModulusLogBound
#print axioms LambertDigits.Partial.dynamicMarkPeriodLogBound
#print axioms LambertDigits.Partial.dynamicMarkPeriodLeInnerPower
#print axioms LambertDigits.Partial.dynamicMarkPeriodFourLeInner
#print axioms LambertDigits.Partial.primeCoprimeTypeModulus
#print axioms LambertDigits.Partial.dynamicMarkPeriodCoprimePrimes
#print axioms LambertDigits.Partial.dynamicMarkPeriodCoprimeWindow
#print axioms LambertDigits.Partial.dynamicMarkExceptionalPrimesBound
#print axioms LambertDigits.Partial.dynamicMarkErrorLe
#print axioms LambertDigits.Partial.dynamicMarkErrorGapRate
