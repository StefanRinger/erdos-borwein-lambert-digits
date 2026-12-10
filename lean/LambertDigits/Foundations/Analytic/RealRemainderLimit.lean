import LambertDigits.Foundations.Analytic.RealJointRemainder

/-! the generic o(M ell) consequence of the actual real-source
remainder estimate. The capacity and offset sets may vary arbitrarily;
only the paper's stated positive-capacity, O(capacity) cardinality, and
divisor-density rates are required. No independence is assumed.
-/
noncomputable section
open Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), the literal mean joint remainder
is o(capacity) whenever the paper's two scalar rates and cardinality bound hold. -/
theorem realJointRemainderRatioTendstoZero {α : Type*} {l : Filter α} {a : ℕ}
    (d : MStarDataDiv a) (N : α → ℝ) (D : α → ℕ) (P : α → Finset ℕ)
    (nu : α → ℝ) (T : α → Finset ℤ) (capacity : α → ℝ)
    {C4 Ccap : ℝ} (hC4 : 0 ≤ C4) (hCcap : 0 ≤ Ccap)
    (hBound : ∀ᶠ x in l, ∃ hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (D x) : ℝ) ≤ N x,
      RealRemainderEntropyAt d (N x) (D x) (P x) hN (nu x) C4 Ccap)
    (hOffsets : ∀ᶠ x in l, ∀ t ∈ T x, |(t : ℝ)| ≤ sqrt (N x))
    (hCapacity : ∀ᶠ x in l, 0 < capacity x)
    (hCard : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in l, ((T x).card : ℝ) ≤ K * capacity x)
    (hNu : ∀ᶠ x in l, 1 ≤ nu x)
    (hDensity : Tendsto (fun x => octaveDivisorDensity (D x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x)) *
      log (nu x)) l (𝓝 0))
    (hD : Tendsto D l atTop) :
    Tendsto (fun x => realJointRemainderEntropyBits d (N x) (D x) (P x) (T x) /
      capacity x) l (𝓝 0) := by
  obtain ⟨K, hK, hCard⟩ := hCard
  have hDreal : Tendsto (fun x => (D x : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hD
  have hInv := (tendsto_log_atTop.comp hDreal).inv_tendsto_atTop
  have hRate : Tendsto (fun x =>
      C4 * log (nu x) * octaveDivisorDensity (D x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x)) +
        Ccap / log (D x : ℝ)) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, Function.comp_def,
      mul_zero, zero_add, mul_comm, mul_left_comm, mul_assoc] using
      (hDensity.const_mul C4).add (hInv.const_mul Ccap)
  have hUpper := hRate.const_mul K
  simp only [mul_zero] at hUpper
  apply squeeze_zero' ?_ ?_ hUpper
  · filter_upwards [hCapacity] with x hx
    exact div_nonneg (realJointRemainderEntropyBitsNonneg d _ _ _ _) hx.le
  · filter_upwards [hBound, hOffsets, hCapacity, hCard, hNu,
      hD.eventually_ge_atTop 2] with x hBx hTx hCx hCardx hNux hDx
    obtain ⟨hN, hBx⟩ := hBx
    have hb := realJointRemainderEntropyBitsLe d (P x) hN hBx (T x) hTx
    have hRho : 0 ≤ octaveDivisorDensity (D x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x)) := by
      unfold octaveDivisorDensity
      positivity
    have hlogD : 0 < log (D x : ℝ) :=
      log_pos (by exact_mod_cast (show 1 < D x by omega))
    have hlogNu : 0 ≤ log (nu x) := log_nonneg hNux
    have hBudget : 0 ≤ C4 * log (nu x) *
        octaveDivisorDensity (D x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x)) + Ccap / log (D x : ℝ) := by
      positivity
    have hMul := mul_le_mul_of_nonneg_right hCardx hBudget
    calc
      _ ≤ (((T x).card : ℝ) * (C4 * log (nu x) *
          octaveDivisorDensity (D x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x)) + Ccap / log (D x : ℝ))) /
          capacity x := div_le_div_of_nonneg_right hb hCx.le
      _ ≤ (K * capacity x * (C4 * log (nu x) *
          octaveDivisorDensity (D x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x)) + Ccap / log (D x : ℝ))) /
          capacity x := div_le_div_of_nonneg_right hMul hCx.le
      _ = _ := by field_simp

end LambertDigits.Foundations.Analytic
