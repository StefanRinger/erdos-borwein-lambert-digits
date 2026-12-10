import LambertDigits.Rates.Effective.MultiValueRemainder
import LambertDigits.Foundations.Analytic.RealReadDensity

/-! # The literal multi-value joint remainder is little-o of the paper capacity -/

noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Foundations.Analytic LambertDigits.Normality.Divergence
open scoped Classical Topology BigOperators

namespace LambertDigits.Rates.Effective.MultiValueReal

/-- `lem:Frest` (the corresponding statement), the actual averaged joint remainder
entropy in bits; zero extension is used only outside the admissible source domain.
-/
def realJointRemainderEntropyBits {rank : ℕ} {a : Fin rank → ℕ} (d : LambertDigits.MultiValue.Model.MultiValueData a) (N : ℝ)
    (D : ℕ) (P : Fin rank → Finset ℕ) (T : Finset ℤ) : ℝ :=
  if hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N then
    (∑ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D),
      (realAPSample N (LambertDigits.Foundations.Entropy.frameworkModulus D) s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).H
        (signedPaperRemainderField d D P (LambertDigits.Foundations.Entropy.frameworkModulus D) T s.val) / log 2) /
      (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ)
  else 0

/-- `lem:Frest` (the corresponding statement), the real-scale entropy function equals the original source entropy on every admissible scale.
-/
theorem realJointRemainderEntropyBitsEq {rank : ℕ} {a : Fin rank → ℕ} (d : LambertDigits.MultiValue.Model.MultiValueData a)
    (N : ℝ) (D : ℕ) (P : Fin rank → Finset ℕ) (T : Finset ℤ)
    (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N) :
    realJointRemainderEntropyBits d N D P T =
      (∑ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D),
        (realAPSample N (LambertDigits.Foundations.Entropy.frameworkModulus D) s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).H
          (signedPaperRemainderField d D P (LambertDigits.Foundations.Entropy.frameworkModulus D) T s.val) / log 2) /
        (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) := by
  rw [realJointRemainderEntropyBits, dif_pos hN]

/-- `lem:Frest` (the corresponding statement), the actual averaged joint entropy is nonnegative.
-/
theorem realJointRemainderEntropyBitsNonneg {rank : ℕ} {a : Fin rank → ℕ} (d : LambertDigits.MultiValue.Model.MultiValueData a)
    (N : ℝ) (D : ℕ) (P : Fin rank → Finset ℕ) (T : Finset ℤ) :
    0 ≤ realJointRemainderEntropyBits d N D P T := by
  unfold realJointRemainderEntropyBits
  split_ifs with hN
  · apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro s _
    exact div_nonneg (Sample.H_nonneg _ _) (log_pos (by norm_num : (1 : ℝ) < 2)).le
  · exact le_rfl

/-- `lem:Frest` (the corresponding statement), the exact displayed finite conclusion also bounds the genuine joint entropy function.
-/
theorem realJointRemainderEntropyBitsLe {rank D : ℕ} {a : Fin rank → ℕ} {N nu C4 Ccap : ℝ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (P : Fin rank → Finset ℕ)
    (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N)
    (h : RealRemainderEntropyAt d N D P hN nu C4 Ccap)
    (T : Finset ℤ) (hT : ∀ t ∈ T, |(t : ℝ)| ≤ sqrt N) :
    realJointRemainderEntropyBits d N D P T ≤
      (T.card : ℝ) * (C4 * log nu * octaveDivisorDensity D (LambertDigits.Foundations.Entropy.frameworkModulus D) +
        Ccap / log (D : ℝ)) := by
  rw [realJointRemainderEntropyBitsEq d N D P T hN]
  exact (h T hT).2.trans_eq (by ring)

/-- `lem:Frest` (the corresponding statement), the literal mean joint remainder
is o(capacity) whenever the paper's two scalar rates and cardinality bound hold.
-/
theorem realJointRemainderRatioTendstoZero {α : Type*} {l : Filter α} {rank : ℕ} {a : Fin rank → ℕ}
    (d : LambertDigits.MultiValue.Model.MultiValueData a) (N : α → ℝ) (D : α → ℕ) (P : α → Fin rank → Finset ℕ)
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

/-- `lem:Frest` (the corresponding statement), the actual multiplicative joint
remainder has vanishing entropy divided by every admissible paper capacity.
-/
theorem realActiveJointRemainderLittleO {rank : ℕ} {a : Fin rank → ℕ} (d : LambertDigits.MultiValue.Model.MultiValueData a)
    (T : ℝ → Finset ℤ) (capacity : ℝ → ℝ)
    (hOffsets : ∀ᶠ Y : ℝ in atTop, ∀ t ∈ T Y, |(t : ℝ)| ≤ sqrt (d.activeSampleSize Y))
    (hCapacity : ∀ᶠ Y : ℝ in atTop, 0 < capacity Y)
    (hCard : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Y : ℝ in atTop, ((T Y).card : ℝ) ≤ K * capacity Y) :
    Tendsto (fun Y : ℝ => realJointRemainderEntropyBits d (d.activeSampleSize Y)
      (d.activeDilation Y) (d.classWindowPrimes Y) (T Y) / capacity Y) atTop (𝓝 0) := by
  obtain ⟨C4, Ccap, hC4, hCcap, hBound⟩ := realActiveRemainderEntropy d
  exact realJointRemainderRatioTendstoZero d d.activeSampleSize d.activeDilation
    d.classWindowPrimes d.activeNu T capacity hC4.le hCcap.le hBound hOffsets hCapacity hCard
    (d.majorantModel.activeNu_tendsto.eventually_ge_atTop 1) (realActiveReadDensityLogNuTendsto d.majorantModel)
    d.majorantModel.activeDilation_tendsto

#print axioms realJointRemainderEntropyBitsEq
#print axioms realJointRemainderEntropyBitsNonneg
#print axioms realJointRemainderEntropyBitsLe
#print axioms realJointRemainderRatioTendstoZero
#print axioms realActiveJointRemainderLittleO

end LambertDigits.Rates.Effective.MultiValueReal
