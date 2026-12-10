import LambertDigits.Applications.Natural.BaileyOrdinary
import LambertDigits.Applications.Natural.DivisorClassification
import LambertDigits.Distribution.FullyActive
import LambertDigits.Applications.Natural.LambertClassification
import LambertDigits.Applications.Natural.Cothin
import LambertDigits.Applications.Natural.Erdos257
import LambertDigits.Applications.Natural.MainMultiplicative

noncomputable section
open scoped Classical BigOperators Topology
namespace LambertDigits.Distribution

/-- Paper: cor:EB (Corollary 9.1), all five classifications in one head.
-/
theorem ordinaryLambertClassification :
    ∀ (B : ℕ),
  (2 : ℕ) ≤ B →
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B) ↔ ¬∃ (r : ℕ), (1 : ℕ) ≤ r ∧ B = (2 : ℕ) ^ r) ∧
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (∑' (n : ℕ+), (2 : ℝ) ^ LambertDigits.Digits.Laws.omega (↑n : ℕ) / (↑B : ℝ) ^ (↑n : ℕ)) ↔
          ¬∃ (r : ℕ), (1 : ℕ) ≤ r ∧ B = (2 : ℕ) ^ r) ∧
        (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
              (∑' (n : ℕ+), (2 : ℝ) ^ (ArithmeticFunction.cardFactors : ℕ → ℕ) (↑n : ℕ) / (↑B : ℝ) ^ (↑n : ℕ)) ↔
            ¬∃ (r : ℕ), (1 : ℕ) ≤ r ∧ B = (2 : ℕ) ^ r) ∧
          (∀ (k : ℕ),
              (2 : ℕ) ≤ k →
                (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
                    (∑' (n : ℕ+), (↑(LambertDigits.Applications.Classical.orderedDivisorCount k (↑n : ℕ)) : ℝ) / (↑B : ℝ) ^ (↑n : ℕ)) ↔
                  LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent k B)) ∧
            (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
                (∑' (n : ℕ+), (↑(LambertDigits.Digits.Foundation.BinaryObstruction.tau ((↑n : ℕ) ^ (2 : ℕ))) : ℝ) / (↑B : ℝ) ^ (↑n : ℕ)) ↔
              ¬∃ (r : ℕ), (1 : ℕ) ≤ r ∧ B = (3 : ℕ) ^ r) :=
  @LambertDigits.Applications.Natural.ordinaryLambertClassification LambertDigits.Distribution.theoremAS_fullyActive

/-- Paper: cor:qlog-dichotomy (Corollary 9.2), both literal normalizations.
-/
theorem signedQLogClassification :
    ∀ (B : ℕ),
  (2 : ℕ) ≤ B →
    ∀ (q : ℝ),
      q = (↑B : ℝ) ∨ q = -(↑B : ℝ) →
        (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.qLogTwo q) ↔ ¬∃ (r : ℕ), (1 : ℕ) ≤ r ∧ B = (2 : ℕ) ^ r) ∧
          (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Applications.Classical.plusLambertValueAt q) ↔
            ¬∃ (r : ℕ), (1 : ℕ) ≤ r ∧ B = (2 : ℕ) ^ r) :=
  @LambertDigits.Applications.Natural.signedQLogClassification LambertDigits.Distribution.theoremAS_fullyActive

/-- Paper: cor:cothin (Corollary 9.8), all three conclusions.
-/
theorem thinComplements :
    (∀ (c : ℕ → ℤ),
    LambertDigits.Applications.Classical.IsThin c →
      Irrational (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (2 : ℕ) + LambertDigits.Applications.Classical.lambertSeries (2 : ℕ) c) ∧
        Irrational (LambertDigits.Digits.Laws.qTwo + LambertDigits.Applications.Classical.lambertSeries (2 : ℕ) c)) ∧
  ∀ (C : Set ℕ),
    (Summable fun (a : ℕ) => if a ∈ C then (1 : ℝ) / (↑a : ℝ) else (0 : ℝ)) →
      Irrational (LambertDigits.Applications.Classical.erdos257Series Cᶜ) :=
  @LambertDigits.Applications.Natural.thinComplements LambertDigits.Distribution.theoremAS_fullyActive

/-- Paper: cor:cothin (Corollary 9.8), the E(2) branch.
-/
theorem erdosBorweinAddThinIrrational :
    ∀ (c : ℕ → ℤ),
  LambertDigits.Applications.Classical.IsThin c → Irrational (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein (2 : ℕ) + LambertDigits.Applications.Classical.lambertSeries (2 : ℕ) c) :=
  @LambertDigits.Applications.Natural.erdosBorweinAddThinIrrational LambertDigits.Distribution.theoremAS_fullyActive

/-- Paper: cor:cothin (Corollary 9.8), the Q₂ branch.
-/
theorem qTwoAddThinIrrational :
    ∀ (c : ℕ → ℤ), LambertDigits.Applications.Classical.IsThin c → Irrational (LambertDigits.Digits.Laws.qTwo + LambertDigits.Applications.Classical.lambertSeries (2 : ℕ) c) :=
  @LambertDigits.Applications.Natural.qTwoAddThinIrrational LambertDigits.Distribution.theoremAS_fullyActive

/-- Paper: cor:cothin (Corollary 9.8), thin complements.
-/
theorem thinComplementIrrational :
    ∀ (C : Set ℕ),
  (Summable fun (a : ℕ) => if a ∈ C then (1 : ℝ) / (↑a : ℝ) else (0 : ℝ)) → Irrational (LambertDigits.Applications.Classical.erdos257Series Cᶜ) :=
  @LambertDigits.Applications.Natural.thinComplementIrrational LambertDigits.Distribution.theoremAS_fullyActive

/-- Paper: eq:erdos257-both (Equation 9.4), both halves for the actual binary Lambert series.
-/
theorem erdos257BothHalves :
    ∀ (A : Set ℕ),
  A.Infinite →
    (∃ (r : ℚ), LambertDigits.Applications.Classical.erdos257Series A = (↑r : ℝ)) →
      Filter.Tendsto (fun (N : ℕ) => ∑ a ∈ Finset.range N, if a ∈ A then (1 : ℝ) / (↑a : ℝ) else (0 : ℝ)) Filter.atTop
          Filter.atTop ∧
        Filter.Tendsto (fun (N : ℕ) => ∑ a ∈ Finset.range N, if a ∈ Aᶜ then (1 : ℝ) / (↑a : ℝ) else (0 : ℝ))
          Filter.atTop Filter.atTop :=
  @LambertDigits.Applications.Natural.erdos257BothHalves LambertDigits.Distribution.theoremAS_fullyActive

/-- Paper: rem:erdos257 (Remark 9.10), first half of (9.3) in every base, with no correlation input.
-/
theorem erdos257FirstHalf :
    ∀ {B : ℕ},
  (2 : ℕ) ≤ B →
    ∀ (A : Set ℕ),
      A.Infinite →
        (∃ (r : ℚ), LambertDigits.Applications.Classical.lambertSeries B (LambertDigits.Applications.Classical.setCoefficients A) = (↑r : ℝ)) →
          Filter.Tendsto (fun (N : ℕ) => ∑ a ∈ Finset.range N, if a ∈ A then (1 : ℝ) / (↑a : ℝ) else (0 : ℝ))
            Filter.atTop Filter.atTop :=
  @LambertDigits.Applications.Natural.erdos257FirstHalf

/-- Paper: rem:erdos257 (Remark 9.10), the first half works in every integer base.
-/
theorem infiniteThinSetIrrational :
    ∀ {B : ℕ},
  (2 : ℕ) ≤ B →
    ∀ (A : Set ℕ),
      A.Infinite →
        (Summable fun (a : ℕ) => if a ∈ A then (1 : ℝ) / (↑a : ℝ) else (0 : ℝ)) →
          Irrational (LambertDigits.Applications.Classical.lambertSeries B (LambertDigits.Applications.Classical.setCoefficients A)) :=
  @LambertDigits.Applications.Natural.infiniteThinSetIrrational

/-- Paper: cor:bailey-crandall (Corollary 3.18), ordinary empirical measures.
-/
theorem baileyNaturalCircleLimit :
    Filter.Tendsto (LambertDigits.Applications.Natural.sequenceNaturalCircleEmpiricalReal LambertDigits.Digits.Laws.baileyCrandall) Filter.atTop
  (nhds LambertDigits.Certificates.baileyCrandallCircleLaw) :=
  @LambertDigits.Applications.Natural.baileyNaturalCircleLimit LambertDigits.Distribution.theoremAS_fullyActive

/-- Paper: cor:bailey-crandall (Corollary 3.18), ordinary interval frequency.
-/
theorem baileyNaturalIntervalLimit :
    Filter.Tendsto LambertDigits.Applications.Natural.baileyNaturalIntervalFrequency Filter.atTop (nhds LambertDigits.Certificates.pZeroErdosBorwein) :=
  @LambertDigits.Applications.Natural.baileyNaturalIntervalLimit LambertDigits.Distribution.theoremAS_fullyActive

/-- Paper: thm:main-multiplicative (Main Theorem), all assertions. GeneralNaturalConclusion is the existing complete phase-conditioned and
unrestricted cylinder law, not merely existence of unspecified frequencies.
-/
theorem mainMultiplicative :
    ∀ {a B : ℕ},
  (2 : ℕ) ≤ B →
    ∀ {g : ℕ → ℤ},
      LambertDigits.Resonance.ZeroBlocks.IsM a g →
        (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) ↔
            LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B) ∧
          Filter.Tendsto (LambertDigits.Resonance.ZeroBlocks.supportProportion g) Filter.atTop (nhds (LambertDigits.Resonance.ZeroBlocks.supportDensity g)) ∧
            (0 : ℝ) < LambertDigits.Resonance.ZeroBlocks.supportDensity g ∧
              LambertDigits.Resonance.ZeroBlocks.supportDensity g ≤ (1 : ℝ) ∧
                (¬LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B →
                  (∀ (ε : ℝ),
                      (0 : ℝ) < ε →
                        ∃ (Lε : ℕ),
                          ∀ (L : ℕ),
                            Lε ≤ L →
                              Real.exp (-(LambertDigits.Resonance.ZeroBlocks.supportDensity g + ε) * (↑L : ℝ)) ≤
                                LambertDigits.Resonance.ZeroBlocks.lowerFrequency
                                  (LambertDigits.Resonance.ZeroBlocks.oneSidedEvent B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) L)) ∧
                    (LambertDigits.Resonance.ZeroBlocks.supportDensity g < Real.log (↑B : ℝ) →
                        ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g)) ∧
                      ((3 : ℕ) ≤ B → ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g)) ∧
                        ∃ (c : ℕ) (r : ℕ) (t : ℕ),
                          (2 : ℕ) ≤ c ∧
                            (1 : ℕ) ≤ r ∧
                              (1 : ℕ) ≤ t ∧
                                a = c ^ t ∧
                                  B = c ^ r ∧
                                    ∃ (d : LambertDigits.Binary.GeneralLocalData (c ^ t)),
                                      (∀ (n : ℕ), (0 : ℕ) < n → g n = d.coeff n) ∧ LambertDigits.Certificates.GeneralNaturalConclusion (r := r) d) :=
  @LambertDigits.Applications.Natural.mainMultiplicative LambertDigits.Distribution.theoremAS_fullyActive

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.ordinaryLambertClassification
#print axioms LambertDigits.Distribution.signedQLogClassification
#print axioms LambertDigits.Distribution.thinComplements
#print axioms LambertDigits.Distribution.erdosBorweinAddThinIrrational
#print axioms LambertDigits.Distribution.qTwoAddThinIrrational
#print axioms LambertDigits.Distribution.thinComplementIrrational
#print axioms LambertDigits.Distribution.erdos257BothHalves
#print axioms LambertDigits.Distribution.erdos257FirstHalf
#print axioms LambertDigits.Distribution.infiniteThinSetIrrational
#print axioms LambertDigits.Distribution.baileyNaturalCircleLimit
#print axioms LambertDigits.Distribution.baileyNaturalIntervalLimit
#print axioms LambertDigits.Distribution.mainMultiplicative
