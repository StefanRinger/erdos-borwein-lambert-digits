import LambertDigits.Partial.GaloisPureNatural
import LambertDigits.Distribution.PartiallyActive

/-! # Closed pure Galois natural laws outside degree two

The additive-shift input is discharged.
The literal degree-two case remains a separate arithmetic-character connection.
-/
noncomputable section
open Filter Finset LambertDigits.Partial
open scoped Classical NumberField BigOperators Topology
universe u
namespace LambertDigits.Distribution
variable (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in degree one or at least three, with the AS
provider discharged.
-/
theorem galoisPureNaturalLaws 
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r) :
    OriginalNaturalLaws d r :=
  LambertDigits.Partial.galoisPureNaturalLaws K theoremASPartialUniform d hdegree hactual hnotTwo r hr

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in degree one or at least three, with the AS
provider discharged.
-/
theorem galoisPureCirclePhase 
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ))) atTop
      (𝓝 (d.circleLaw r ψ)) :=
  LambertDigits.Partial.galoisPureCirclePhase K theoremASPartialUniform d hdegree hactual hnotTwo r hr ψ hψ

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in degree one or at least three, with the AS
provider discharged.
-/
theorem galoisPurePhaseWordNatural 
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < d.naturalWordMass r ψ L v ∧
      Tendsto (LambertDigits.Binary.phaseWordNaturalFrequency (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 (d.naturalWordMass r ψ L v)) :=
  LambertDigits.Partial.galoisPurePhaseWordNatural K theoremASPartialUniform d hdegree hactual hnotTwo r hr ψ hψ L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in degree one or at least three, with the AS
provider discharged.
-/
theorem galoisPureWordNatural 
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t), d.naturalWordMass r ψ.val L v) /
      (LambertDigits.Binary.phasePeriod r t : ℝ) ∧
      Tendsto (LambertDigits.Binary.wordNaturalFrequency (c ^ r)
        (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 ((∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t), d.naturalWordMass r ψ.val L v) /
          (LambertDigits.Binary.phasePeriod r t : ℝ))) :=
  LambertDigits.Partial.galoisPureWordNatural K theoremASPartialUniform d hdegree hactual hnotTwo r hr L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in degree one or at least three, with the AS
provider discharged.
-/
theorem galoisPureNotNormal 
    {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hactual : d.factors = galoisPrimeFactors K c t hdegree)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) :=
  LambertDigits.Partial.galoisPureNotNormal K theoremASPartialUniform d hdegree hactual hnotTwo r hr

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in degree one or at least three, with the AS
provider discharged.
-/
theorem galoisPrimeNaturalLaws 
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r) :
    OriginalNaturalLaws (galoisPrimeData K c t hc ht hdegree) r :=
  LambertDigits.Partial.galoisPrimeNaturalLaws K theoremASPartialUniform c t hc ht hdegree hnotTwo r hr

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in degree one or at least three, with the AS
provider discharged.
-/
theorem galoisPrimeCirclePhase 
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ))) atTop
      (𝓝 ((galoisPrimeData K c t hc ht hdegree).circleLaw r ψ)) :=
  LambertDigits.Partial.galoisPrimeCirclePhase K theoremASPartialUniform c t hc ht hdegree hnotTwo r hr ψ hψ

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in degree one or at least three, with the AS
provider discharged.
-/
theorem galoisPrimePhaseWordNatural 
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r)
    (ψ : ℕ) (hψ : ψ < LambertDigits.Binary.phasePeriod r t)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ L v ∧
      Tendsto (LambertDigits.Binary.phaseWordNaturalFrequency (c ^ r) (LambertDigits.Binary.phasePeriod r t) ψ
        (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 ((galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ L v)) :=
  LambertDigits.Partial.galoisPrimePhaseWordNatural K theoremASPartialUniform c t hc ht hdegree hnotTwo r hr ψ hψ L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in degree one or at least three, with the AS
provider discharged.
-/
theorem galoisPrimeWordNatural 
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t),
      (galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ.val L v) /
        (LambertDigits.Binary.phasePeriod r t : ℝ) ∧
      Tendsto (LambertDigits.Binary.wordNaturalFrequency (c ^ r)
        (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 ((∑ ψ : Fin (LambertDigits.Binary.phasePeriod r t),
          (galoisPrimeData K c t hc ht hdegree).naturalWordMass r ψ.val L v) /
            (LambertDigits.Binary.phasePeriod r t : ℝ))) :=
  LambertDigits.Partial.galoisPrimeWordNatural K theoremASPartialUniform c t hc ht hdegree hnotTwo r hr L v hv

/-- Paper: cor:galois-pure-resonance (Corollary G.7), the original
pure Galois conclusion in degree one or at least three, with the AS
provider discharged.
-/
theorem galoisPrimeNotNormal 
    (c t : ℕ) (hc : c.Prime) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t)
    (hnotTwo : Module.finrank ℚ K ≠ 2) (r : ℕ) (hr : 0 < r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Applications.Classical.idealLambertValue K ((c ^ r : ℕ) : ℝ)) :=
  LambertDigits.Partial.galoisPrimeNotNormal K theoremASPartialUniform c t hc ht hdegree hnotTwo r hr

end LambertDigits.Distribution
