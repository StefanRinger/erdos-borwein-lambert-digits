import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.PhaseCoefficients
import Mathlib.Topology.Algebra.Polynomial

/-! # A divisor polynomial with a nonzero linear term

To prove the nonvanishing assertion in Lemma, restrict the far shifts to
`r+s=d₀k`, where `k` is coprime to the progression modulus. Only divisors of
`d₀` remain. The resulting polynomial has the nonzero linear coefficient `C_d₀`.
Factoring out its argument gives a polynomial whose value at zero is `C_d₀`.
-/

open Finset Filter Topology

namespace LambertDigits.Averages

/-- A proper positive divisor has quotient at least two.
-/
theorem two_le_div_of_dvd_ne {d n : ℕ} (hn : 0 < n) (hdiv : d ∣ n) (hne : d ≠ n) :
    2 ≤ n / d := by
  have hmul := Nat.div_mul_cancel hdiv
  by_contra h
  have hsmall : n / d ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsmall with hz | ho
  · rw [hz, zero_mul] at hmul
    omega
  · rw [ho, one_mul] at hmul
    exact hne hmul

/-- The divisor polynomial on the selected arithmetic sequence.
-/
noncomputable def divisorPhaseValue {D : ℕ} (C : Fin D → ℝ) (d₀ : Fin D) (x : ℝ) : ℝ :=
  ∑ d : Fin D, if d.val + 1 ∣ d₀.val + 1 then C d * x ^ ((d₀.val + 1) / (d.val + 1))
    else 0

/-- The divisor polynomial after removing its common factor `x`.
-/
noncomputable def divisorPhaseNormalizer {D : ℕ} (C : Fin D → ℝ) (d₀ : Fin D)
    (x : ℝ) : ℝ :=
  ∑ d : Fin D, if d.val + 1 ∣ d₀.val + 1 then
    C d * x ^ ((d₀.val + 1) / (d.val + 1) - 1) else 0

/-- The divisor polynomial has an exact factor `x`.
-/
theorem divisorPhaseValue_eq_mul {D : ℕ} (C : Fin D → ℝ) (d₀ : Fin D) (x : ℝ) :
    divisorPhaseValue C d₀ x = x * divisorPhaseNormalizer C d₀ x := by
  unfold divisorPhaseValue divisorPhaseNormalizer
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.val + 1 ∣ d₀.val + 1
  · simp only [hd, if_true]
    have hpos : 0 < (d₀.val + 1) / (d.val + 1) :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hd) (Nat.succ_pos _)
    have heq : (d₀.val + 1) / (d.val + 1) - 1 + 1 = (d₀.val + 1) / (d.val + 1) :=
      Nat.sub_add_cancel hpos
    calc
      C d * x ^ ((d₀.val + 1) / (d.val + 1)) =
          C d * (x ^ ((d₀.val + 1) / (d.val + 1) - 1) * x) := by
        rw [← pow_succ, heq]
      _ = _ := by ring
  · simp [hd]

/-- The normalized polynomial has value `C_d₀` at zero.
-/
theorem divisorPhaseNormalizer_zero {D : ℕ} (C : Fin D → ℝ) (d₀ : Fin D) :
    divisorPhaseNormalizer C d₀ 0 = C d₀ := by
  classical
  unfold divisorPhaseNormalizer
  rw [sum_eq_single d₀]
  · simp
  · intro d _ hne
    by_cases hd : d.val + 1 ∣ d₀.val + 1
    · have hneq : d.val + 1 ≠ d₀.val + 1 := by
        intro h
        exact hne (Fin.ext (Nat.succ.inj h))
      have htwo := two_le_div_of_dvd_ne (Nat.succ_pos d₀.val) hd hneq
      simp only [Nat.succ_eq_add_one] at htwo
      have hpow : (d₀.val + 1) / (d.val + 1) - 1 ≠ 0 := by omega
      simp [hd, hpow]
    · simp [hd]
  · simp

/-- The normalized finite divisor polynomial is continuous.
-/
theorem continuous_divisorPhaseNormalizer {D : ℕ} (C : Fin D → ℝ) (d₀ : Fin D) :
    Continuous (divisorPhaseNormalizer C d₀) := by
  unfold divisorPhaseNormalizer
  apply continuous_finsetSum
  intro d _
  by_cases hd : d.val + 1 ∣ d₀.val + 1
  · simp only [hd, if_true]
    fun_prop
  · simp only [hd, if_false]
    exact continuous_const

/-- A sequence of nonzero arguments tending to zero gives eventually nonzero
divisor-polynomial values tending to zero whenever the linear coefficient is
nonzero.
-/
theorem divisorPhaseValue_eventually_ne_zero_and_tendsto {D : ℕ}
    (C : Fin D → ℝ) (d₀ : Fin D) (hC : C d₀ ≠ 0) (x : ℕ → ℝ)
    (hx : Tendsto x atTop (𝓝 0)) (hxne : ∀ n, x n ≠ 0) :
    (∀ᶠ n in atTop, divisorPhaseValue C d₀ (x n) ≠ 0) ∧
      Tendsto (fun n => divisorPhaseValue C d₀ (x n)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n => divisorPhaseNormalizer C d₀ (x n)) atTop (𝓝 (C d₀)) := by
    simpa only [Function.comp_def, divisorPhaseNormalizer_zero] using
      ((continuous_divisorPhaseNormalizer C d₀).tendsto 0).comp hx
  constructor
  · filter_upwards [hnorm.eventually_ne hC] with n hn
    rw [divisorPhaseValue_eq_mul]
    exact mul_ne_zero (hxne n) hn
  · simpa only [← divisorPhaseValue_eq_mul, zero_mul] using hx.mul hnorm

end LambertDigits.Averages
