import LambertDigits.Foundations.Analytic.RealTailKernelIdentity
import LambertDigits.Foundations.Analytic.RealAdditiveTailMoments

/-! The exact deterministic signed conclusion on the complement of
the literal absolute-tail event, for both complete coefficient classes. -/
noncomputable section
open LambertDigits.Normality.Divergence LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Profiles.Adaptive
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:tail (Lemma F.5), a good literal absolute the corresponding statement tail
implies the strict bound for the untouched signed series remainder.
Only the genuine fractional pointwise growth input is required.
-/
theorem realSignedTailGoodOfMoment {B : ℕ} (hB : 2 ≤ B)
    {g : ℕ → ℤ} {η C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hbound : ∀ n : ℕ, 0 < n → |(g n : ℝ)| ^ η ≤ C * (n : ℝ))
    (m ell H : ℕ)
    (hgood : forwardGeometricTail (fun n => (g n : ℝ)) (B : ℝ)
      m ((ell + H : ℕ) : ℝ) 0 < (B : ℝ) ^ H) :
    |signedSeriesFarTail g B m (ell + H)| < 1 / (B : ℝ) ^ ell := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hscaled : scaledForwardTail g (B : ℝ) m (ell + H) 0 < (B : ℝ) ^ H := by
    rw [← forwardGeometricTailEqScaled g (B : ℝ) m (ell + H) 0]
    simpa only [Nat.cast_zero] using hgood
  have hh := signedForwardTail_lt_wordScale hBr hη hη1 g hbound m ell H hscaled
  rw [natTail_signed_eq_far hB (realSignedSeriesSummableOfMoment hB hη hη1 hbound)] at hh
  simpa only [one_div] using hh

/-- Paper: lem:tail (Lemma F.5), every bad signed remainder lies
in the very same absolute-tail event, with its strict original cutoff. -/
theorem realSignedTailBadImpliesAbsolute {B : ℕ} (hB : 2 ≤ B)
    {g : ℕ → ℤ} {η C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hbound : ∀ n : ℕ, 0 < n → |(g n : ℝ)| ^ η ≤ C * (n : ℝ))
    (m ell H : ℕ)
    (hbad : 1 / (B : ℝ) ^ ell ≤ |signedSeriesFarTail g B m (ell + H)|) :
    (B : ℝ) ^ H ≤ forwardGeometricTail (fun n => (g n : ℝ)) (B : ℝ)
      m ((ell + H : ℕ) : ℝ) 0 := by
  by_contra hn
  exact (not_lt_of_ge hbad)
    (realSignedTailGoodOfMoment hB hη hη1 hbound m ell H (lt_of_not_ge hn))

/-- Paper: lem:tail (Lemma F.5), the original active multiplicative
class discharges the fractional pointwise growth input. -/
theorem realActiveSignedTailGood {a B : ℕ} (d : MStarDataDiv a) (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (m ell H : ℕ)
    (hgood : forwardGeometricTail (fun n => (g n : ℝ)) (B : ℝ)
      m ((ell + H : ℕ) : ℝ) 0 < (B : ℝ) ^ H) :
    |signedSeriesFarTail g B m (ell + H)| < 1 / (B : ℝ) ^ ell := by
  obtain ⟨C, _, hbound⟩ := activeMomentPointwiseBound d hg
  exact realSignedTailGoodOfMoment hB d.tailExponent_pos d.tailExponent_le_one
    hbound m ell H hgood

/-- Paper: lem:tail (Lemma F.5), the entire additive class has
the same deterministic signed conclusion with eta_0 exactly one. -/
theorem realAdditiveSignedTailGood {B : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ : ℕ → ℤ} {C : ℝ}
    (hC : 0 ≤ C) (hψ : ∀ k : ℕ, |(ψ k : ℝ)| ≤ C * (2 : ℝ) ^ k)
    (m ell H : ℕ)
    (hgood : forwardGeometricTail (fun n => (ψ (f n) : ℝ)) (B : ℝ)
      m ((ell + H : ℕ) : ℝ) 0 < (B : ℝ) ^ H) :
    |signedSeriesFarTail (fun n => ψ (f n)) B m (ell + H)| <
      1 / (B : ℝ) ^ ell := by
  apply realSignedTailGoodOfMoment hB (η := 1) (C := C)
    (by norm_num) (by norm_num) _ m ell H hgood
  intro n hn
  simpa only [Real.rpow_one] using profileCoefficientLinearBound hf hC hψ hn.ne'

end LambertDigits.Foundations.Analytic
