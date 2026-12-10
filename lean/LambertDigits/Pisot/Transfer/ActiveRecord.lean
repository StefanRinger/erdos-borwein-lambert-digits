import LambertDigits.Pisot.Transfer.ActiveSource
import LambertDigits.Pisot.Transfer.ActiveCandidatesRates
import LambertDigits.Pisot.Transfer.ColorRevelation

/-!
# The actual colored revelation record in the natural frame code

All non-pivot colors are revealed in eta. The finite arithmetic remainder
is a separate datum W and is never added to this reference product law.
-/

noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

def activeRecordCoordinates (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (c β Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) : Finset ↥(activeShifts f c Y) :=
  (activeCandidates f C hC β Y s).image (activeCandidatesOffset f c Y s)

abbrev ActiveColorRecord (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (c Y : ℝ) :=
  (auxiliaryColorCoordinate ↥(activeShifts f c Y) ↥(primeValueAlphabet C)
    (activePivotColor f C hC Y) → ℕ) × (↥(activeShifts f c Y) → Option ℕ)

def activeRecordCode (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (c Y : ℝ) :
    SourcesCode (ActiveColorRecord f C hC c Y) := natSourcesCode _

def activeColorRecord (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (c β Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (z : activeColorField f C c Y) :
    ActiveColorRecord f C hC c Y :=
  colorCoarseRecord (activeModelMass f C hC Y) (activePoissonNu f C hC Y)
    (activePivotColor f C hC Y) (activeRecordCoordinates f C hC c β Y s) z

def activeEtaNat (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (c β Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (_w z : ℕ) : ℕ :=
  (activeRecordCode f C hC c Y).code
    (activeColorRecord f C hC c β Y s ((activeFieldCode f C c Y).decode z))

def activeGainNat (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (c Y : ℝ)
    (_s : Fin (frameworkModulus (activeD f Y))) (_w e : ℕ) : ℝ :=
  poissonRecordGain (activeModelMass f C hC Y)
    ((activeRecordCode f C hC c Y).decode e).2

theorem active_reference_eq_product_law (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ) :
    activeReference f C c hbound Y = DiscreteDistribution.productLaw
      (fun tb : activeColorCoordinate f C c Y =>
        poissonDistribution (colorMean (activeModelPrimes f Y)
          (activePrimeColor f C hbound Y) tb.2) (color_mean_nonneg _ _ _)) := by
  apply DiscreteDistribution.ext_mass
  intro z
  rfl

theorem active_model_coordinate (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y)))
    (hK : Nonempty (activeCoupling f C c hbound Y s))
    (i : activeColorCoordinate f C c Y) (n : ℕ) :
    LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward (activeMassNat f C c hbound Y s)
      (fun ω => ((activeSourcesCode f C c Y).decode ω).2 i) n =
      LambertDigits.Digits.Foundation.PoissonCells.poissonWeight
        (colorMean (activeModelPrimes f Y) (activePrimeColor f C hbound Y) i.2) n := by
  rw [← image_mass_eq_weighted_pushforward]
  have hcomp := congrFun (image_mass_composition
    (active_mass_nat_has_sum f C c hbound Y s).summable
    (fun ω => ((activeSourcesCode f C c Y).decode ω).2) (fun z => z i)) n
  rw [active_source_nat_model_marginal f C c hbound Y s hK] at hcomp
  rw [← hcomp]
  change ((activeReference f C c hbound Y).image (fun z => z i)).mass n = _
  rw [active_reference_eq_product_law,
    DiscreteDistribution.product_law_image_coordinate]
  rfl

theorem active_gain_nat_at_source (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C)
    (c β Y : ℝ) (s : Fin (frameworkModulus (activeD f Y))) (w ω : ℕ) :
    activeGainNat f C hC c Y s w
      (activeEtaNat f C hC c β Y s w (activeZStarNat f C c Y s ω)) =
      poissonRecordGain (activeModelMass f C hC Y)
        (poissonCoarseRecord (activeModelMass f C hC Y) (activePoissonNu f C hC Y)
          (activeRecordCoordinates f C hC c β Y s)
          (fun t => ((activeSourcesCode f C c Y).decode ω).2
            (t, activePivotColor f C hC Y))) := by
  simp only [activeGainNat, activeEtaNat, activeZStarNat,
    LambertDigits.Examples.Poisson.sources_code_decode_code, activeColorRecord, colorCoarseRecord, colorFieldSplit]
  rfl

theorem eventually_active_gain_nat_nonneg {f : ℕ → ℤ} {C c : ℝ}
    (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ s w e, 0 ≤ activeGainNat f C hC c Y s w e := by
  filter_upwards [(active_model_mass_tendsto hC hbound hdiv).eventually_ge_atTop 36]
    with Y hμ s w e
  exact poisson_record_gain_nonneg hμ _

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.active_model_coordinate
#print axioms LambertDigits.Pisot.Transfer.active_gain_nat_at_source
