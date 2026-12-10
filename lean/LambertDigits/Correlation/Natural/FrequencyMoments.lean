import LambertDigits.Arithmetic.Model.Moment
import LambertDigits.Arithmetic.Model.Mertens
import LambertDigits.Arithmetic.Model.Exceptions
import LambertDigits.Collision.Foundations

/-!
# Coarse moments for finite frequency extrapolation

The exponential-moment parameter is chosen as `exp (1 / λ_Z)`.
Thus any fixed moment costs only `λ_Z^k`. Neither a correlation assumption
nor a moment of a difference of two additive functions is assumed.
-/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.Correlation.Natural

private theorem moment_lambda_tendsto :
    Tendsto LambertDigits.Collision.lambda atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private theorem omega_moment_majorant (n : ℕ) :
    LambertDigits.Arithmetic.Model.omega n ≤ LambertDigits.Arithmetic.Model.OmegaIn Set.univ n := by
  rw [LambertDigits.Arithmetic.Model.OmegaIn_univ_eq_cardFactors, LambertDigits.Arithmetic.Model.omega,
    ArithmeticFunction.cardDistinctFactors_apply, ArithmeticFunction.cardFactors_apply]
  exact (List.dedup_sublist _).length_le

/-- The already established Mertens form gives a common coarse bound
for all reciprocal-prime sums below `3 Z`. -/
theorem eventually_primeReciprocal_three_le :
    ∀ᶠ Z : ℝ in atTop,
      LambertDigits.Arithmetic.Model.primeReciprocal (3 * Z) ≤ 2 * LambertDigits.Collision.lambda Z := by
  obtain ⟨B, hB⟩ := LambertDigits.Arithmetic.Model.mertens_threshold
  obtain ⟨Z₀, _hZ₀, hM⟩ := hB 1 zero_lt_one
  filter_upwards [eventually_ge_atTop (max 3 Z₀),
    moment_lambda_tendsto.eventually_ge_atTop (Real.log 2 + B + 1)] with Z hZ hL
  have hZ3 : (3 : ℝ) ≤ Z := (le_max_left _ _).trans hZ
  have hZZ₀ : Z₀ ≤ Z := (le_max_right _ _).trans hZ
  have hZpos : 0 < Z := by linarith
  have hlogZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hMZ := (abs_le.mp (hM (3 * Z) (by linarith))).2
  have hlog3 : Real.log 3 ≤ Real.log Z := Real.log_le_log (by norm_num) hZ3
  have hlogmul : Real.log (3 * Z) ≤ 2 * Real.log Z := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hZpos.ne']
    linarith
  have hloglog : Real.log (Real.log (3 * Z)) ≤
      Real.log 2 + LambertDigits.Collision.lambda Z := by
    have hh := Real.log_le_log (Real.log_pos (by linarith : (1 : ℝ) < 3 * Z)) hlogmul
    simpa only [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlogZ.ne',
      LambertDigits.Collision.lambda] using hh
  linarith

/-- Explicit control of the varying exponential-moment parameter. -/
theorem frequency_moment_parameter {L : ℝ} (hL : 4 ≤ L) :
    1 ≤ Real.exp (1 / L) ∧ Real.exp (1 / L) ≤ 3 / 2 ∧
      Real.exp (1 / L) - 1 ≤ 2 / L ∧
      LambertDigits.Arithmetic.Model.momentError (Real.exp (1 / L)) ≤ 3 := by
  have hLpos : 0 < L := by linarith
  have hinv0 : 0 ≤ 1 / L := by positivity
  have hinv : |1 / L| ≤ 1 := by
    rw [abs_of_nonneg hinv0, div_le_iff₀ hLpos]
    linarith
  have hexp1 : 1 ≤ Real.exp (1 / L) := Real.one_le_exp hinv0
  have hsub : Real.exp (1 / L) - 1 ≤ 2 / L := by
    have hh := (le_abs_self (Real.exp (1 / L) - 1)).trans
      (Real.abs_exp_sub_one_le hinv)
    rw [abs_of_nonneg hinv0] at hh
    calc
      _ ≤ 2 * (1 / L) := hh
      _ = 2 / L := by ring
  have htwo : 2 / L ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hLpos).mpr
    linarith
  have hexphalf : Real.exp (1 / L) ≤ 3 / 2 := by linarith
  refine ⟨hexp1, hexphalf, hsub, ?_⟩
  unfold LambertDigits.Arithmetic.Model.momentError
  apply (div_le_iff₀ (by linarith : 0 < 1 - Real.exp (1 / L) / 2)).mpr
  have hp := mul_nonneg (sub_nonneg.mpr hexphalf)
    (by linarith : 0 ≤ Real.exp (1 / L) + 2)
  nlinarith

/-- The average exponential majorant stays below an absolute constant,
uniformly over all lower scales. -/
theorem exp_omega_prefix_le {Z u : ℝ}
    (hL : 4 ≤ LambertDigits.Collision.lambda Z) (hu : 0 ≤ u) (huZ : u ≤ Z)
    (hP : LambertDigits.Arithmetic.Model.primeReciprocal (3 * Z) ≤ 2 * LambertDigits.Collision.lambda Z) :
    (∑ n ∈ Icc 1 ⌊3 * u⌋₊,
      Real.exp ((LambertDigits.Arithmetic.Model.OmegaIn Set.univ n : ℝ) / LambertDigits.Collision.lambda Z)) ≤
        3 * u * Real.exp 7 := by
  let L := LambertDigits.Collision.lambda Z
  let z := Real.exp (1 / L)
  have hLpos : 0 < L := by dsimp [L]; linarith
  obtain ⟨hz1, hzhalf, hzsub, hzerr⟩ := frequency_moment_parameter hL
  change 1 ≤ z at hz1
  change z ≤ 3 / 2 at hzhalf
  change z - 1 ≤ 2 / L at hzsub
  change LambertDigits.Arithmetic.Model.momentError z ≤ 3 at hzerr
  have hz2 : z < 2 := by linarith
  have hprimes : (∑ p ∈ (⌊3 * u⌋₊).primesLE, (p : ℝ)⁻¹) ≤ 2 * L := by
    calc
      _ ≤ ∑ p ∈ (⌊3 * Z⌋₊).primesLE, (p : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg
          (Nat.primesLE_mono (Nat.floor_mono (by linarith)))
          (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
      _ ≤ _ := hP
  have hprimes0 : 0 ≤ ∑ p ∈ (⌊3 * u⌋₊).primesLE, (p : ℝ)⁻¹ := by
    exact sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  have hexponent : (z - 1) * (∑ p ∈ (⌊3 * u⌋₊).primesLE, (p : ℝ)⁻¹) +
      LambertDigits.Arithmetic.Model.momentError z ≤ 7 := by
    have hh := mul_le_mul hzsub hprimes hprimes0 (by positivity : 0 ≤ 2 / L)
    have heq : (2 / L) * (2 * L) = (4 : ℝ) := by field_simp [hLpos.ne']; ring
    rw [heq] at hh
    linarith
  have hm := LambertDigits.Arithmetic.Model.moment_prefix_nat_le Set.univ hz1 hz2 ⌊3 * u⌋₊
  simp only [Set.mem_univ, filter_true] at hm
  have hexpeq (n : ℕ) :
      Real.exp ((LambertDigits.Arithmetic.Model.OmegaIn Set.univ n : ℝ) / L) = z ^ LambertDigits.Arithmetic.Model.OmegaIn Set.univ n := by
    dsimp [z]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    _ = ∑ n ∈ Icc 1 ⌊3 * u⌋₊, z ^ LambertDigits.Arithmetic.Model.OmegaIn Set.univ n :=
      sum_congr rfl (fun n _ => hexpeq n)
    _ ≤ (⌊3 * u⌋₊ : ℝ) * Real.exp ((z - 1) *
        (∑ p ∈ (⌊3 * u⌋₊).primesLE, (p : ℝ)⁻¹) + LambertDigits.Arithmetic.Model.momentError z) := hm
    _ ≤ (3 * u) * Real.exp 7 :=
      mul_le_mul (Nat.floor_le (by positivity)) (Real.exp_le_exp.mpr hexponent)
        (Real.exp_pos _).le (by positivity)

/-- The coarse prefix moment of every fixed degree, with an explicit constant. -/
theorem omega_prefix_moment_le (k : ℕ) {Z u : ℝ}
    (hL : 4 ≤ LambertDigits.Collision.lambda Z) (hu : 0 ≤ u) (huZ : u ≤ Z)
    (hP : LambertDigits.Arithmetic.Model.primeReciprocal (3 * Z) ≤ 2 * LambertDigits.Collision.lambda Z) :
    (∑ n ∈ Icc 1 ⌊3 * u⌋₊, (LambertDigits.Arithmetic.Model.omega n : ℝ) ^ k) ≤
      (3 * (k.factorial : ℝ) * Real.exp 7) * u * (LambertDigits.Collision.lambda Z) ^ k := by
  let L := LambertDigits.Collision.lambda Z
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hfact : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hpoint (n : ℕ) : (LambertDigits.Arithmetic.Model.omega n : ℝ) ^ k ≤
      ((k.factorial : ℝ) * L ^ k) *
        Real.exp ((LambertDigits.Arithmetic.Model.OmegaIn Set.univ n : ℝ) / L) := by
    have h := Real.pow_div_factorial_le_exp
      ((LambertDigits.Arithmetic.Model.OmegaIn Set.univ n : ℝ) / L)
      (by positivity : 0 ≤ (LambertDigits.Arithmetic.Model.OmegaIn Set.univ n : ℝ) / L) k
    have h' := (div_le_iff₀ hfact).mp h
    rw [div_pow] at h'
    have h'' := (div_le_iff₀ (pow_pos hLpos k)).mp h'
    have hpow : (LambertDigits.Arithmetic.Model.omega n : ℝ) ^ k ≤ (LambertDigits.Arithmetic.Model.OmegaIn Set.univ n : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast omega_moment_majorant n) k
    calc
      _ ≤ (LambertDigits.Arithmetic.Model.OmegaIn Set.univ n : ℝ) ^ k := hpow
      _ ≤ (Real.exp ((LambertDigits.Arithmetic.Model.OmegaIn Set.univ n : ℝ) / L) *
          (k.factorial : ℝ)) * L ^ k := h''
      _ = _ := by ring
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊3 * u⌋₊, ((k.factorial : ℝ) * L ^ k) *
        Real.exp ((LambertDigits.Arithmetic.Model.OmegaIn Set.univ n : ℝ) / L) :=
      sum_le_sum (fun n _ => hpoint n)
    _ = ((k.factorial : ℝ) * L ^ k) *
        ∑ n ∈ Icc 1 ⌊3 * u⌋₊,
          Real.exp ((LambertDigits.Arithmetic.Model.OmegaIn Set.univ n : ℝ) / L) := (mul_sum _ _ _).symm
    _ ≤ ((k.factorial : ℝ) * L ^ k) * (3 * u * Real.exp 7) :=
      mul_le_mul_of_nonneg_left (exp_omega_prefix_le hL hu huZ hP) (by positivity)
    _ = _ := by dsimp [L]; ring

/-- The shifted dyadic summation range used in the frequency remainder.
The shift embeds injectively into the prefix up to `3 u`. -/
theorem omega_shift_moment_le (k : ℕ) {Z u : ℝ} {h : ℕ}
    (hL : 4 ≤ LambertDigits.Collision.lambda Z) (hu : 0 ≤ u) (huZ : u ≤ Z) (hh : (h : ℝ) ≤ u)
    (hP : LambertDigits.Arithmetic.Model.primeReciprocal (3 * Z) ≤ 2 * LambertDigits.Collision.lambda Z) :
    (∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, (LambertDigits.Arithmetic.Model.omega (n + h) : ℝ) ^ k) ≤
      (3 * (k.factorial : ℝ) * Real.exp 7) * u * (LambertDigits.Collision.lambda Z) ^ k := by
  have hprefix :
      (∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, (LambertDigits.Arithmetic.Model.omega (n + h) : ℝ) ^ k) ≤
        ∑ m ∈ Icc 1 ⌊3 * u⌋₊, (LambertDigits.Arithmetic.Model.omega m : ℝ) ^ k := by
    apply LambertDigits.Arithmetic.Model.sum_shifted_le_prefix (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) h ⌊3 * u⌋₊
      (fun n => (LambertDigits.Arithmetic.Model.omega n : ℝ) ^ k)
    · intro n hn
      obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hn
      have hnreal : (n : ℝ) ≤ 2 * u :=
        (Nat.cast_le.mpr hnhi).trans (Nat.floor_le (by positivity))
      refine ⟨by omega, ?_⟩
      apply (Nat.le_floor_iff (by positivity : 0 ≤ 3 * u)).mpr
      push_cast
      linarith
    · intro n
      positivity
  exact hprefix.trans (omega_prefix_moment_le k hL hu huZ hP)

/-- One common eventual scale set supports every fixed degree;
the degree appears only in the explicit constant. -/
theorem eventually_omega_shift_moment_le :
    ∀ᶠ Z : ℝ in atTop, ∀ (k : ℕ) (u : ℝ), 0 ≤ u → u ≤ Z →
      ∀ h : ℕ, (h : ℝ) ≤ u →
        (∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, (LambertDigits.Arithmetic.Model.omega (n + h) : ℝ) ^ k) ≤
          (3 * (k.factorial : ℝ) * Real.exp 7) * u * (LambertDigits.Collision.lambda Z) ^ k := by
  filter_upwards [moment_lambda_tendsto.eventually_ge_atTop 4,
    eventually_primeReciprocal_three_le] with Z hL hP
  intro k u hu huZ h hh
  exact omega_shift_moment_le k hL hu huZ hh hP

#check @omega_shift_moment_le
#check @eventually_omega_shift_moment_le
#print axioms eventually_primeReciprocal_three_le
#print axioms exp_omega_prefix_le
#print axioms omega_prefix_moment_le
#print axioms omega_shift_moment_le
#print axioms eventually_omega_shift_moment_le

end LambertDigits.Correlation.Natural
