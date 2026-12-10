import LambertDigits.NumberFields.Galois.GaloisData
import LambertDigits.NumberFields.Galois.ResonanceLowerBounds
import LambertDigits.Partial.OriginalWordPositivity

/-! # The actual original binary Galois model and its positive word masses

All statements are independent of correlation or AS. The common full
support theorem is used on the unchanged original local distribution.
-/
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical NumberField BigOperators Topology NNReal ENNReal
universe u
namespace LambertDigits.Partial
variable (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Paper: cor:galois-binary (Corollary G.4), the actual ideal
Lambert series is nonnegative in every real base greater than one.
Source: LambertDigits.NumberFields.Galois.galois_idealLambert_nonneg.
-/
theorem galoisIdealLambertNonnegative {β : ℝ} (hβ : 1 < β) :
    0 ≤ LambertDigits.Applications.Classical.idealLambertValue K β := by
  apply tsum_nonneg
  intro I
  exact div_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ hβ.le))

/-- Paper: cor:galois-binary (Corollary G.4), the exact cylinder
mass of the actual original Galois model in the base 2^r.
-/
def galoisBinaryWordMass (s : ℕ) (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) (r ψ L v : ℕ) : ℝ :=
  (((LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).circleLaw r ψ
    (LambertDigits.Digits.Laws.circleCylinder ((v : ℝ) / ((2 ^ r : ℕ) : ℝ) ^ L)
      (((v : ℝ) + 1) / ((2 ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)

/-- Paper: cor:galois-binary (Corollary G.4), the actual
completely split prime density is strictly below one half.
-/
theorem galoisBinaryActivityLtHalf (s : ℕ) (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) :
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).factors.κ₀ < (1 / 2 : ℝ) := by
  rw [LambertDigits.NumberFields.Galois.galois_data_active_density]
  exact LambertDigits.NumberFields.Galois.galois_active_density_lt_half K
    (LambertDigits.NumberFields.Galois.galois_degree_ge_three K hs hdegree)

/-- Paper: cor:galois-binary (Corollary G.4), the natural word mass
is the unreflected original probability because the ideal series is nonnegative.
-/
theorem galoisBinaryNaturalMass (s : ℕ) (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) (r : ℕ) (hr : 1 ≤ r)
    (ψ L v : ℕ) :
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).naturalWordMass r ψ L v =
      galoisBinaryWordMass K s hs hdegree r ψ L v := by
  have hB : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
  have hBR : (1 : ℝ) < (2 ^ r : ℕ) := by exact_mod_cast (by omega : 1 < 2 ^ r)
  have heq := LambertDigits.NumberFields.Galois.galois_data_series K s (by omega) hdegree (2 ^ r) hB
  have hnonneg := galoisIdealLambertNonnegative K hBR
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.naturalWordMass, heq,
    LambertDigits.Digits.Laws.signedCircleLaw, if_pos hnonneg, galoisBinaryWordMass]

/-- Paper: cor:galois-binary (Corollary G.4), every word has positive
mass in every original phase, using the common full-support theorem.
-/
theorem galoisBinaryWordMassPositive (s : ℕ) (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) (r : ℕ) (hr : 1 ≤ r)
    (ψ L v : ℕ) (hv : v < (2 ^ r) ^ L) :
    0 < galoisBinaryWordMass K s hs hdegree r ψ L v :=
  originalCircleWordMassPositive _ hr ψ L v hv

/-- Paper: cor:galois-binary (Corollary G.4), every actual model phase
is atomless and has nonzero first Fourier coefficient, without AS.
-/
theorem galoisBinaryModelProperties (s : ℕ) (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) (r : ℕ) (hr : 1 ≤ r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r s) :
    IsProbabilityMeasure ((LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).circleMeasure r ψ) ∧
    NullSingletonClass ((LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).circleMeasure r ψ) ∧
    LambertDigits.Digits.Laws.circleFourier
      ((LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).circleMeasure r ψ) 1 ≠ 0 :=
  (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).circleModelProperties hr ψ hψ

/-- Paper: cor:galois-binary (Corollary G.4), the exact Poisson mean
in column j+1 of the original binary model, for every allowed nonzero odd mark.
-/
theorem galoisBinaryPoissonRate (s : ℕ) (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) (ψ j : ℕ) (z : ℤ)
    (hz : z ≠ 0) (hodd : Nat.Coprime z.natAbs 2) :
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).rate 1 ψ (j, 0, z) =
      Real.toNNReal ((s : ℝ) *
        (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).markDensity 1 z
          (-((ψ : ℤ) + j + 1))) := by
  rw [LambertDigits.NumberFields.Galois.PartiallyActiveData.rate, if_pos ⟨hz, hodd⟩]
  simp only [Nat.cast_one, div_one, Fin.val_zero, Int.natCast_zero, one_mul, zero_sub]

/-- Paper: cor:galois-binary (Corollary G.4), the actual Galois
coefficient support has density one.
-/
theorem galoisBinarySupportDensity (s : ℕ) (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) :
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).supportDensity = 1 := by
  change LambertDigits.Resonance.ZeroBlocks.supportDensity (LambertDigits.NumberFields.Galois.galoisFactors K s hdegree).coeff = 1
  rw [LambertDigits.Resonance.ZeroBlocks.supportDensity_congr
    (fun n hn => LambertDigits.NumberFields.Galois.galois_factors_coeff K s hdegree hn)]
  exact LambertDigits.NumberFields.Galois.galois_support_density K

/-- Paper: cor:galois-binary (Corollary G.4), the literal integers
missed by n-v₂(g_K(n)); all positive original sources are retained.
-/
def galoisBinaryEmptyHeight (m : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℤ) -
    ((LambertDigits.Applications.Classical.idealDivisorCount K n).factorization 2 : ℕ) ≠ (m : ℤ)

/-- Paper: cor:galois-binary (Corollary G.4), the abstract original
height set is exactly the stated Galois height set, without a support exception.
-/
theorem galoisBinaryEmptyHeightEq (s : ℕ) (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) :
    (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).EmptyHeight 1 =
      galoisBinaryEmptyHeight K := by
  funext m
  apply propext
  constructor
  · intro hm n hn
    have hnpos : 0 < n := by omega
    have hu : (LambertDigits.NumberFields.Galois.galoisData K s (by omega) hdegree).unitMark n ≠ 0 := by
      rw [LambertDigits.NumberFields.Galois.galois_data_unit_mark K s (by omega) hdegree hnpos]
      exact_mod_cast (Nat.ordCompl_pos 2
        (LambertDigits.Applications.Classical.idealDivisorCount_pos K hnpos).ne').ne'
    have hh := hm n hn hu
    simpa only [LambertDigits.NumberFields.Galois.PartiallyActiveData.height, Nat.div_one,
      LambertDigits.NumberFields.Galois.galois_data_exponent K s (by omega) hdegree hnpos] using hh
  · intro hm n hn _hu
    have hnpos : 0 < n := by omega
    simpa only [LambertDigits.NumberFields.Galois.PartiallyActiveData.height, Nat.div_one,
      LambertDigits.NumberFields.Galois.galois_data_exponent K s (by omega) hdegree hnpos] using hm n hn

end LambertDigits.Partial
#print axioms LambertDigits.Partial.galoisIdealLambertNonnegative
#print axioms LambertDigits.Partial.galoisBinaryActivityLtHalf
#print axioms LambertDigits.Partial.galoisBinaryNaturalMass
#print axioms LambertDigits.Partial.galoisBinaryWordMassPositive
#print axioms LambertDigits.Partial.galoisBinaryModelProperties
#print axioms LambertDigits.Partial.galoisBinaryPoissonRate
#print axioms LambertDigits.Partial.galoisBinarySupportDensity
#print axioms LambertDigits.Partial.galoisBinaryEmptyHeightEq
