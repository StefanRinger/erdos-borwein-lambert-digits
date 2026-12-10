import LambertDigits.Arithmetic.Model.ModelErrorUniform
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary side conditions for the model sieve application

The theorems here concern the finite
choice k₀=8⌈ξ³⌉, the distance between the real window endpoints and
the stated exponential sieve error majorant. They contain neither
the sieve lemma itself nor an assertion that a prime exists between
the window endpoints.

The fixed threshold ξ≥65 suffices for 8k₀+16≤ξ⁴. The N threshold
for the window gap is uniform over all 2≤ξ≤2 log log N.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Arithmetic.Model

/-- The even sieve order in the appendix to Lemma.
-/
def modelSieveK0 (ξ : ℝ) : ℕ := 8 * ⌈ξ ^ 3⌉₊

/-- The explicitly specified finite sieve error majorant. -/
def modelSieveEpsilon (R k : ℕ) : ℝ :=
  4 * Real.exp (2 * (R : ℝ)) * ((Real.exp 1 * R / k) ^ k)

theorem model_sieve_k0_even (ξ : ℝ) : Even (modelSieveK0 ξ) := by
  refine ⟨4 * ⌈ξ ^ 3⌉₊, ?_⟩
  unfold modelSieveK0
  ring

theorem model_sieve_k0_lower (ξ : ℝ) : 8 * ξ ^ 3 ≤ (modelSieveK0 ξ : ℝ) := by
  unfold modelSieveK0
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)

theorem model_sieve_k0_ge_eight_mul {ξ : ℝ} {R : ℕ}
    (hR : (R : ℝ) ≤ ξ ^ 3) : 8 * R ≤ modelSieveK0 ξ := by
  have h : (R : ℝ) ≤ (⌈ξ ^ 3⌉₊ : ℝ) := hR.trans (Nat.le_ceil _)
  have h' : R ≤ ⌈ξ ^ 3⌉₊ := by exact_mod_cast h
  exact Nat.mul_le_mul_left 8 h'

theorem model_sieve_k0_upper {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (modelSieveK0 ξ : ℝ) ≤ 8 * ξ ^ 3 + 8 := by
  have hceil := Nat.ceil_lt_add_one (pow_nonneg hξ 3)
  unfold modelSieveK0
  push_cast
  linarith

theorem model_sieve_k0_positive {ξ : ℝ} (hξ : 0 < ξ) :
    0 < modelSieveK0 ξ := by
  have h := model_sieve_k0_lower ξ
  have hp : 0 < ξ ^ 3 := pow_pos hξ 3
  have hk : (0 : ℝ) < modelSieveK0 ξ := by linarith
  exact_mod_cast hk

/-- A numeric, N-independent threshold for the displayed sieve side condition. -/
theorem model_sieve_k0_order_le {ξ : ℝ} (hξ : 65 ≤ ξ) :
    ((8 * modelSieveK0 ξ + 16 : ℕ) : ℝ) ≤ ξ ^ 4 := by
  have hξ0 : 0 ≤ ξ := by linarith
  have hk := model_sieve_k0_upper hξ0
  have hbig := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 65) hξ 3
  norm_num at hbig
  have hmul := mul_le_mul_of_nonneg_right hξ (pow_nonneg hξ0 3)
  push_cast
  nlinarith

theorem model_sieve_prime_lower {ξ : ℝ} {R : ℕ} (hξ : 2 ≤ ξ)
    (hR : (R : ℝ) ≤ ξ ^ 3) : 2 * (R : ℝ) < ξ ^ 12 := by
  have hξ0 : 0 < ξ := by linarith
  have hbig := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hξ 9
  norm_num at hbig
  have hm := mul_lt_mul_of_pos_right (show (2 : ℝ) < ξ ^ 9 by linarith)
    (pow_pos hξ0 3)
  have heq : ξ ^ 9 * ξ ^ 3 = ξ ^ 12 := by ring
  rw [heq] at hm
  linarith

/-- The sole analytic rate needed to separate the real window endpoints. -/
theorem model_sieve_log_fifth_tendsto :
    Tendsto (fun u : ℝ => Real.log u ^ 5 / u) atTop (𝓝 0) := by
  simpa only [one_mul, add_zero] using
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero

theorem model_sieve_window_finite {N ξ : ℝ} (hN : 0 < N)
    (_hu : 0 < Real.log N) (hξ : 2 ≤ ξ)
    (hober : ξ ≤ 2 * Real.log (Real.log N))
    (hdom : 384 * Real.log (Real.log N) ^ 5 < Real.log N) :
    ξ ^ 12 < N ^ ((ξ ^ 4)⁻¹) := by
  have hξ0 : 0 < ξ := by linarith
  have hlog := Real.log_le_self hξ0.le
  have hpow := pow_le_pow_left₀ hξ0.le hober 5
  have hm := mul_le_mul_of_nonneg_right hlog
    (by positivity : 0 ≤ 12 * ξ ^ 4)
  have hexp : 12 * Real.log ξ < Real.log N * (ξ ^ 4)⁻¹ := by
    apply (lt_div_iff₀ (pow_pos hξ0 4)).mpr
    nlinarith
  rw [← Real.exp_log (pow_pos hξ0 12), Real.log_pow,
    Real.rpow_def_of_pos hN]
  exact Real.exp_lt_exp.mpr (by simpa using hexp)

/-- Uniform in the permitted, N-dependent parameter ξ. This is an endpoint
    inequality, not an assertion that the interval contains a prime. -/
theorem model_sieve_window_uniform :
    ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ ξ : ℝ,
      2 ≤ ξ → ξ ≤ 2 * Real.log (Real.log N) →
        ξ ^ 12 < N ^ ((ξ ^ 4)⁻¹) := by
  have hsmall := (model_sieve_log_fifth_tendsto.comp Real.tendsto_log_atTop).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 768))
  have hready : ∀ᶠ N : ℝ in atTop, ∀ ξ : ℝ,
      2 ≤ ξ → ξ ≤ 2 * Real.log (Real.log N) →
        ξ ^ 12 < N ^ ((ξ ^ 4)⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      Real.tendsto_log_atTop.eventually_gt_atTop 0, hsmall]
      with N hN hu hsmallN
    dsimp only [Function.comp_def] at hsmallN
    intro ξ hξ hober
    have hmul := (div_le_iff₀ hu).mp hsmallN
    apply model_sieve_window_finite hN hu hξ hober
    nlinarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hready
  exact ⟨max 2 N₁, le_max_left _ _, fun N hN => hN₁ N ((le_max_right _ _).trans hN)⟩

/-- The numerical inequality used verbatim in the Appendix. -/
theorem model_sieve_exp_two_lt_eight : Real.exp 2 < 8 := by
  have he : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 := Real.exp_pos (1 : ℝ)
  have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [heq]
  nlinarith

/-- A direct finite comparison of the sieve base with exp(-1). -/
theorem model_sieve_basis_le {R k : ℕ} (hk : 0 < k) (hR : 8 * R ≤ k) :
    Real.exp 1 * R / k ≤ Real.exp (-1) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hRk : 8 * (R : ℝ) ≤ k := by exact_mod_cast hR
  have he2 := model_sieve_exp_two_lt_eight
  have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [heq] at he2
  rw [Real.exp_neg, ← one_div]
  apply (div_le_div_iff₀ hkR (Real.exp_pos 1)).mpr
  have hm := mul_le_mul_of_nonneg_right he2.le (Nat.cast_nonneg R)
  nlinarith

/-- The exact exponential error estimate displayed after the sieve application. -/
theorem model_sieve_epsilon_le {ξ : ℝ} {R : ℕ} (hξ : 2 ≤ ξ)
    (hR : (R : ℝ) ≤ ξ ^ 3) :
    modelSieveEpsilon R (modelSieveK0 ξ) ≤ Real.exp (-(ξ ^ 3)) := by
  have hξ0 : 0 < ξ := by linarith
  have hk0 := model_sieve_k0_positive hξ0
  have hbase := model_sieve_basis_le hk0 (model_sieve_k0_ge_eight_mul hR)
  have hpow := pow_le_pow_left₀ (by positivity :
    0 ≤ Real.exp 1 * R / modelSieveK0 ξ) hbase (modelSieveK0 ξ)
  have hpower : (Real.exp (-1)) ^ modelSieveK0 ξ =
      Real.exp (-(modelSieveK0 ξ : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpower] at hpow
  have hks := model_sieve_k0_lower ξ
  have hbig := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hξ 3
  norm_num at hbig
  have hexp : 4 ≤ Real.exp (5 * ξ ^ 3) := by
    have h := Real.add_one_le_exp (5 * ξ ^ 3)
    linarith
  unfold modelSieveEpsilon
  calc
    _ ≤ 4 * Real.exp (2 * R) * Real.exp (-(modelSieveK0 ξ : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 4 * Real.exp (2 * R - (modelSieveK0 ξ : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
    _ ≤ 4 * Real.exp (-(6 * ξ ^ 3)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      linarith
    _ ≤ Real.exp (5 * ξ ^ 3) * Real.exp (-(6 * ξ ^ 3)) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

theorem model_sieve_epsilon_le_one {ξ : ℝ} {R : ℕ} (hξ : 2 ≤ ξ)
    (hR : (R : ℝ) ≤ ξ ^ 3) : modelSieveEpsilon R (modelSieveK0 ξ) ≤ 1 := by
  apply (model_sieve_epsilon_le hξ hR).trans
  rw [Real.exp_le_one_iff]
  have hξ0 : 0 ≤ ξ := by linarith
  exact neg_nonpos.mpr (pow_nonneg hξ0 3)

/-- The order condition gives exactly the upper z-bound of the sieve lemma. -/
theorem model_sieve_z_upper {N ξ : ℝ} (hN : 1 ≤ N) (hξ : 65 ≤ ξ) :
    N ^ ((ξ ^ 4)⁻¹) ≤
      N ^ (((8 * modelSieveK0 ξ + 16 : ℕ) : ℝ)⁻¹) := by
  apply Real.rpow_le_rpow_of_exponent_le hN
  exact inv_anti₀ (by positivity) (model_sieve_k0_order_le hξ)

/-- The lower z-bound follows from the already established real endpoint gap. -/
theorem model_sieve_z_lower {N ξ : ℝ} (hξ : 2 ≤ ξ)
    (hWindowRange : ξ ^ 12 < N ^ ((ξ ^ 4)⁻¹)) : 2 ≤ N ^ ((ξ ^ 4)⁻¹) := by
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hξ 12
  norm_num at hp
  linarith

/-- An arbitrary fixed sieve threshold is absorbed by an explicit ξ-threshold. -/
theorem model_sieve_fixed_threshold {ξ w₁ : ℝ}
    (hξ : max 65 (w₁ + 1) ≤ ξ) : w₁ < ξ ^ 12 := by
  have hξ65 : 65 ≤ ξ := (le_max_left _ _).trans hξ
  have hw : w₁ + 1 ≤ ξ := (le_max_right _ _).trans hξ
  have hpow : ξ ≤ ξ ^ 12 := by
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1 : ℝ) ≤ ξ by linarith) (by norm_num : (1 : ℕ) ≤ 12)
  linarith

/-- Every prime above the lower endpoint exceeds both forbidden finite bounds.
    Primality itself is immaterial for this elementary comparison. -/
theorem model_sieve_prime_gt_bounds {ξ p w₁ : ℝ} {R : ℕ}
    (hξ : max 65 (w₁ + 1) ≤ ξ) (hR : (R : ℝ) ≤ ξ ^ 3)
    (hp : ξ ^ 12 < p) : max (2 * (R : ℝ)) w₁ < p := by
  have hξ2 : 2 ≤ ξ := by
    have h := (le_max_left 65 (w₁ + 1)).trans hξ
    linarith
  exact max_lt_iff.mpr ⟨(model_sieve_prime_lower hξ2 hR).trans hp,
    (model_sieve_fixed_threshold hξ).trans hp⟩

/-- A single threshold packages the elementary conditions used before the
    Appendix's sieve call. The fixed threshold of that sieve lemma itself
    remains separate, since its value is not part of this elementary module. -/
theorem model_sieve_assumptions_uniform :
    ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ ξ : ℝ,
      65 ≤ ξ → ξ ≤ 2 * Real.log (Real.log N) → ∀ R : ℕ,
      (R : ℝ) ≤ ξ ^ 3 →
        Even (modelSieveK0 ξ) ∧ 8 * R ≤ modelSieveK0 ξ ∧
        ((8 * modelSieveK0 ξ + 16 : ℕ) : ℝ) ≤ ξ ^ 4 ∧
        2 * (R : ℝ) < ξ ^ 12 ∧ ξ ^ 12 < N ^ ((ξ ^ 4)⁻¹) ∧
        modelSieveEpsilon R (modelSieveK0 ξ) ≤ Real.exp (-(ξ ^ 3)) := by
  obtain ⟨N₀, hN₀, hWindowRange⟩ := model_sieve_window_uniform
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN ξ hξ hober R hR
  have hξ2 : 2 ≤ ξ := by linarith
  exact ⟨model_sieve_k0_even ξ, model_sieve_k0_ge_eight_mul hR,
    model_sieve_k0_order_le hξ, model_sieve_prime_lower hξ2 hR,
    hWindowRange N hN ξ hξ2 hober, model_sieve_epsilon_le hξ2 hR⟩

#print axioms model_sieve_k0_order_le
#print axioms model_sieve_window_uniform
#print axioms model_sieve_epsilon_le
#print axioms model_sieve_assumptions_uniform
#print axioms model_sieve_prime_gt_bounds
#print axioms model_sieve_z_upper

end LambertDigits.Arithmetic.Model
