import LambertDigits.Partial.GaloisPrimeData
import LambertDigits.Partial.GaloisModel

/-! # Exact original data for a pure Galois factorization

The factor record is the actual ideal-divisor record. A general c-pure
factorization is supplied by the existing partially active pure-data type;
no primality of c is imposed in the general adapter. For prime c, the
already constructed GaloisPrimeData is a concrete witness with this record.
-/

noncomputable section
open Filter
open scoped Classical NumberField Topology NNReal
universe u
namespace LambertDigits.Partial
variable (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the actual
active density is different from one half in every degree other than two,
including degree one.
-/
theorem galoisDegreeActivityNeHalf (hdegree : Module.finrank ℚ K ≠ 2) :
    1 / (Module.finrank ℚ K : ℝ) ≠ (1 / 2 : ℝ) := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  intro heq
  have hh := (div_eq_div_iff hd.ne' (by norm_num : (2 : ℝ) ≠ 0)).mp heq
  have hcast : (Module.finrank ℚ K : ℝ) = 2 := by linarith
  exact hdegree (by exact_mod_cast hcast)

/-- Paper: cor:galois-pure-resonance (Corollary G.7), any pure
factorization of the actual ideal record retains the reciprocal-degree
activity; no comparison arithmetic series is introduced.
-/
theorem galoisPureDataActivity {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree) :
    d.factors.κ₀ = 1 / (Module.finrank ℚ K : ℝ) := by
  rw [hactual]
  rfl

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the pure
factorization of the original ideal coefficients gives precisely E_K(B)
in every integer base B>=2.
-/
theorem galoisPureDataSeries {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B d.factors.coeff =
      LambertDigits.Applications.Classical.idealLambertValue K (B : ℝ) := by
  rw [hactual, LambertDigits.Applications.Classical.idealLambertValue_eq_seriesValue K hB]
  apply LambertDigits.Resonance.ZeroBlocks.seriesValue_congr
  intro n hn
  exact galoisPrimeFactorsCoeff K c t hdegree hn

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the actual
Galois series is nonnegative, so the natural word mass is the unreflected
original model cylinder probability for every allowed pure base.
-/
theorem galoisPureNaturalMass {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (r : ℕ) (hr : 0 < r) (ψ L v : ℕ) :
    d.naturalWordMass r ψ L v =
      (((d.circleLaw r ψ
        (LambertDigits.Digits.Laws.circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
          (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L))) : ℝ≥0) : ℝ) := by
  have hB : 2 ≤ c ^ r := d.two_le_c.trans (Nat.le_self_pow hr.ne' c)
  have heq := galoisPureDataSeries K d hdegree hactual (c ^ r) hB
  have hnonneg := galoisIdealLambertNonnegative K
    (show (1 : ℝ) < (c ^ r : ℕ) by exact_mod_cast (by omega : 1 < c ^ r))
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.naturalWordMass, heq,
    LambertDigits.Digits.Laws.signedCircleLaw, if_pos hnonneg]

end LambertDigits.Partial
