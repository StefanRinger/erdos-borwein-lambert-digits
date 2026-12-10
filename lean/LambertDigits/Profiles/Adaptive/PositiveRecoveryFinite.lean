import LambertDigits.Profiles.Adaptive.PositiveRecoveryEntropy
import LambertDigits.Foundations.Canonical.Foundations_Entropy.TruncationWithException

noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveRecovery
open LambertDigits.Foundations.Entropy LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false
/-- Paper: prop:positive (Proposition F.32), the exact integer-prefix orbit identity.
-/
theorem profileSeriesFractOrbit {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) {B : ℕ} (hB : 2 ≤ B) (m : ℕ) :
    Int.fract ((B : ℝ) ^ m * profileSeries B f ψ) =
      Int.fract (profileOrbit B f ψ m) :=
  fract_pow_mul_additiveSeries_eq (B := B) (f := fun n => ψ (f n))
    (by omega) (profileSeriesSummable hf hK hB) m

/-- Paper: prop:positive (Proposition F.32), actual digit recovery.
-/
theorem profileOrbitDigitName {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) {B : ℕ} (hB : 2 ≤ B) (r m : ℕ) :
    modelDigitsName B r (profileOrbit B f ψ m) =
      name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (profileSeries B f ψ)) r m := by
  calc
    _ = modelDigitsName B r ((B : ℝ) ^ m * profileSeries B f ψ) := by
      apply (model_digits_name_eq_iff_code (by omega : 0 < B) r _ _).mpr
      unfold modelWordCode
      rw [profileSeriesFractOrbit hf hK hB]
    _ = _ := by
      funext j
      change ⌊(B : ℝ) * Int.fract
        ((B : ℝ) ^ j.val * ((B : ℝ) ^ m * profileSeries B f ψ))⌋₊ =
          ⌊(B : ℝ) * Int.fract ((B : ℝ) ^ (m + j.val) * profileSeries B f ψ)⌋₊
      congr 2
      rw [pow_add]
      ring

/-- Paper: prop:positive (Proposition F.32), actual digit recovery.
-/
theorem finiteRecovery {ι : Type*} (S : LambertDigits.Averages.Sample ι)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) {B : ℕ} (hB : 2 ≤ B)
    {T r L : ℕ} (start : ι → Fin T → ℕ) (Bad : ι → Prop)
    (hklein : ∀ i ∈ S.s, ¬Bad i → ∀ j,
      (B : ℝ) ^ r * |Window.profileTail B f ψ (start i j) L| < 1)
    {ε : ℝ} (hbad : (∑ i ∈ S.s with Bad i, S.w i) ≤ ε) :
    conditionalEntropyBit (samplesMass S)
      (fun i j => modelDigitsName B r (profileTruncation B f ψ (start i j) L))
      (fun i j => name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (profileSeries B f ψ)) r (start i j)) ≤
        1 + 2 * T + ε * T * r * logb 2 B := by
  let U : ι → Fin T → ℝ := fun i j => profileTruncation B f ψ (start i j) L
  let V : ι → Fin T → ℝ := fun i j => profileOrbit B f ψ (start i j)
  let Δ : ι → Fin T → ℝ := fun i j => -Window.profileTail B f ψ (start i j) L
  have hcodes := truncation_with_exception_word S (by omega : 0 < B) V Δ Bad
    (by
      intro i hi hgood j
      simpa only [Δ, abs_neg] using hklein i hi hgood j) hbad
  have hsum (i : ι) (j : Fin T) : V i j + Δ i j = U i j := by
    dsimp only [U, V, Δ]
    linarith [profileOrbitSplit hf hK hB (start i j) L]
  simp_rw [hsum] at hcodes
  have hgrid (X : ι → Fin T → ℝ) :
      (fun i => LambertDigits.Averages.gridCode (B ^ r) (X i)) =
        (fun i j => modelWordCode B r (X i j)) := by
    funext i j
    simp only [LambertDigits.Averages.gridCode, LambertDigits.Averages.digit,
      modelWordCode, Nat.cast_pow]
  rw [hgrid U, hgrid V] at hcodes
  have htrue :
      (fun i j => name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (profileSeries B f ψ)) r (start i j)) =
        (fun i j => modelDigitsName B r (V i j)) := by
    funext i j
    exact (profileOrbitDigitName hf hK hB r (start i j)).symm
  rw [htrue]
  change conditionalEntropyBit (samplesMass S)
    (fun i j => modelDigitsName B r (U i j))
    (fun i j => modelDigitsName B r (V i j)) ≤ _
  simp only [conditionalEntropyBit, discrete_entropy_bit_sample]
  rw [model_digits_sample_conditional_entropy (by omega : 0 < B) r S U V]
  simpa only [conditionalEntropyBit, discrete_entropy_bit_sample] using hcodes

/-- Paper: prop:positive (Proposition F.32), actual digit recovery.
-/
theorem finiteRecoveryRows {ι D : Type*} [Fintype D]
    (S : LambertDigits.Averages.Sample ι) {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) {B : ℕ} (hB : 2 ≤ B)
    {r L : ℕ} (start : ι → D → ℕ) (Bad : ι → Prop)
    (hklein : ∀ i ∈ S.s, ¬Bad i → ∀ d,
      (B : ℝ)^r * |Window.profileTail B f ψ (start i d) L| < 1)
    {ε : ℝ} (hbad : (∑ i ∈ S.s with Bad i, S.w i) ≤ ε) :
    conditionalEntropyBit (samplesMass S)
      (fun i d => modelDigitsName B r (profileTruncation B f ψ (start i d) L))
      (fun i d => name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (profileSeries B f ψ)) r (start i d)) ≤
        1 + 2 * Fintype.card D + ε * Fintype.card D * r * logb 2 B := by
  let e := Fintype.equivFin D
  have h := finiteRecovery S hf hK hB
    (fun i j => start i (e.symm j)) Bad
    (fun i hi hgood j => hklein i hi hgood (e.symm j)) hbad
  let eW := rowEquivalence (C := Fin r → ℕ) e
  have he := conditionalEntropyUnderEquivalence (samplesMass S)
    (fun i d => modelDigitsName B r (profileTruncation B f ψ (start i d) L))
    (fun i d => name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (profileSeries B f ψ)) r (start i d))
    eW eW
  rw [← he]
  exact h

end LambertDigits.Profiles.Adaptive.PositiveRecovery
#print axioms LambertDigits.Profiles.Adaptive.PositiveRecovery.profileSeriesFractOrbit
#print axioms LambertDigits.Profiles.Adaptive.PositiveRecovery.profileOrbitDigitName
#print axioms LambertDigits.Profiles.Adaptive.PositiveRecovery.finiteRecovery
#print axioms LambertDigits.Profiles.Adaptive.PositiveRecovery.finiteRecoveryRows
