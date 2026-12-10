import LambertDigits.Pisot.Transfer.ActiveModelExistence
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.ModelConnection

/-!
# The actual colored coupling in the natural codes of the entropy frame

The original integer and the entire colored Poisson field are coded
together. No product law is substituted for this coupling. The reference
law appears only as its unconditional model marginal. Existing source
coding and entropy-coding adapters are reused.
-/

noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Sieve.PrimeClasses
open scoped Classical Topology BigOperators

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

abbrev activeColorCoordinate (f : ℕ → ℤ) (C c Y : ℝ) :=
  ↥(activeShifts f c Y) × ↥(primeValueAlphabet C)

abbrev activeColorField (f : ℕ → ℤ) (C c Y : ℝ) := activeColorCoordinate f C c Y → ℕ

abbrev activeJointSource (f : ℕ → ℤ) (C c Y : ℝ) := ℕ × activeColorField f C c Y

def activeFieldCode (f : ℕ → ℤ) (C c Y : ℝ) : SourcesCode (activeColorField f C c Y) :=
  natSourcesCode _

def activeSourcesCode (f : ℕ → ℤ) (C c Y : ℝ) :
    SourcesCode (activeJointSource f C c Y) := natSourcesCode _

def activeActualCount (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ) (n : ℕ) :
    activeColorField f C c Y :=
  fullColorCount (activeShifts f c Y) (activeModelPrimes f Y)
    (activePrimeColor f C hbound Y) n

def activeReference (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ) :
    DiscreteDistribution (activeColorField f C c Y) :=
  natProductLaw (fun tb : activeColorCoordinate f C c Y =>
    poissonDistribution (colorMean (activeModelPrimes f Y) (activePrimeColor f C hbound Y) tb.2)
      (color_mean_nonneg _ _ _))

abbrev activeCoupling (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) :=
  IntegerColorModelCoupling (activeN f Y) (activeMass f Y)
    (frameworkModulus (activeD f Y)) (activeShifts f c Y) (activeModelPrimes f Y)
      (activePrimeColor f C hbound Y) s

/-- Total on small scales; on all sufficiently large scales this is the
actual coupling whose existence was proved in `ActiveModelExistence`. -/
def activeSourceLaw (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) :
    DiscreteDistribution (activeJointSource f C c Y) :=
  if h : Nonempty (activeCoupling f C c hbound Y s) then (Classical.choice h).law
  else (natDiracLaw 0).image (fun _ => (0, fun _ => 0))

def activeMassNat (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) : ℕ → ℝ :=
  ((activeSourcesCode f C c Y).lawNat (activeSourceLaw f C c hbound Y s)).mass

def activeSourceNat (f : ℕ → ℤ) (C c Y : ℝ)
    (_s : Fin (frameworkModulus (activeD f Y))) (ω : ℕ) : ℕ :=
  ((activeSourcesCode f C c Y).decode ω).1

def activeZNat (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (ω : ℕ) : ℕ :=
  (activeFieldCode f C c Y).code
    (activeActualCount f C c hbound Y (activeSourceNat f C c Y s ω))

def activeZStarNat (f : ℕ → ℤ) (C c Y : ℝ)
    (_s : Fin (frameworkModulus (activeD f Y))) (ω : ℕ) : ℕ :=
  (activeFieldCode f C c Y).code ((activeSourcesCode f C c Y).decode ω).2

theorem active_mass_nat_nonneg (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) : ∀ ω, 0 ≤ activeMassNat f C c hbound Y s ω :=
  ((activeSourcesCode f C c Y).lawNat (activeSourceLaw f C c hbound Y s)).nonneg

theorem active_mass_nat_has_sum (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) : HasSum (activeMassNat f C c hbound Y s) 1 :=
  ((activeSourcesCode f C c Y).lawNat (activeSourceLaw f C c hbound Y s)).sum

theorem active_source_nat_uniform (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y)))
    (hK : Nonempty (activeCoupling f C c hbound Y s)) :
    imageMass (activeMassNat f C c hbound Y s) (activeSourceNat f C c Y s) =
      uniformMass (residueClassesSample (activeN f Y) (frameworkModulus (activeD f Y)) s) := by
  change imageMass ((activeSourcesCode f C c Y).lawNat
    (activeSourceLaw f C c hbound Y s)).mass
      (fun ω => Prod.fst ((activeSourcesCode f C c Y).decode ω)) = _
  rw [SourcesCode.law_nat_image_mass]
  funext n
  change ((activeSourceLaw f C c hbound Y s).image Prod.fst).mass n = _
  rw [DiscreteDistribution.image_fst_mass]
  simpa only [activeSourceLaw, dif_pos hK, LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample,
    uniformMass, one_div] using (Classical.choice hK).arith_marginal n

theorem active_source_nat_model_marginal (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y)))
    (hK : Nonempty (activeCoupling f C c hbound Y s)) :
    imageMass (activeMassNat f C c hbound Y s)
      (fun ω => ((activeSourcesCode f C c Y).decode ω).2) =
      (activeReference f C c hbound Y).mass := by
  change imageMass ((activeSourcesCode f C c Y).lawNat
    (activeSourceLaw f C c hbound Y s)).mass
      (fun ω => Prod.snd ((activeSourcesCode f C c Y).decode ω)) = _
  rw [SourcesCode.law_nat_image_mass]
  funext z
  change ((activeSourceLaw f C c hbound Y s).image Prod.snd).mass z = _
  rw [DiscreteDistribution.image_snd_mass]
  simpa only [activeSourceLaw, dif_pos hK, activeReference, natProductLaw,
    poissonDistribution] using (Classical.choice hK).poisson_marginal z

theorem active_reference_entropy_summable (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ) :
    Summable (fun z => -(activeReference f C c hbound Y).mass z *
      Real.log ((activeReference f C c hbound Y).mass z)) := by
  change Summable (fun z => Real.negMulLog ((activeReference f C c hbound Y).mass z))
  apply nat_product_entropy_summable
  intro tb
  exact poisson_negMulLog_summable (color_mean_nonneg _ _ _)

theorem active_z_star_nat_finite_entropy (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y)))
    (hK : Nonempty (activeCoupling f C c hbound Y s)) :
    finiteEntropy (activeMassNat f C c hbound Y s) (activeZStarNat f C c Y s) := by
  have hcode : imageMass (activeMassNat f C c hbound Y s) (activeZStarNat f C c Y s) =
      imageMass (activeReference f C c hbound Y).mass (activeFieldCode f C c Y).code := by
    rw [← active_source_nat_model_marginal f C c hbound Y s hK]
    exact (image_mass_composition (active_mass_nat_has_sum f C c hbound Y s).summable
      (fun ω => ((activeSourcesCode f C c Y).decode ω).2) (activeFieldCode f C c Y).code).symm
  unfold finiteEntropy
  rw [hcode]
  exact LambertDigits.Examples.Poisson.entropy_summable_code _ _ (active_reference_entropy_summable f C c hbound Y)

theorem active_coupling_error_nat (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y)))
    (hK : Nonempty (activeCoupling f C c hbound Y s)) :
    (∑' ω, if activeZNat f C c hbound Y s ω ≠ activeZStarNat f C c Y s ω
      then activeMassNat f C c hbound Y s ω else 0) ≤ 4 / activeMass f Y ^ (4 : ℕ) := by
  have hh := congrFun ((activeSourcesCode f C c Y).law_nat_image_mass
    (activeSourceLaw f C c hbound Y s)
    (fun nz => decide (activeActualCount f C c hbound Y nz.1 ≠ nz.2))) true
  have he : (∑' ω, if activeActualCount f C c hbound Y
        ((activeSourcesCode f C c Y).decode ω).1 ≠ ((activeSourcesCode f C c Y).decode ω).2
        then activeMassNat f C c hbound Y s ω else 0) =
      ∑' nz, if activeActualCount f C c hbound Y nz.1 ≠ nz.2
        then (activeSourceLaw f C c hbound Y s).mass nz else 0 := by
    simpa only [imageMass, decide_eq_true_eq, activeMassNat] using hh
  have hinj := (activeFieldCode f C c Y).leftInverse.injective
  calc
    _ = ∑' ω, if activeActualCount f C c hbound Y
        ((activeSourcesCode f C c Y).decode ω).1 ≠ ((activeSourcesCode f C c Y).decode ω).2
        then activeMassNat f C c hbound Y s ω else 0 := by
      apply tsum_congr
      intro ω
      simp only [activeZNat, activeZStarNat, activeSourceNat, hinj.ne_iff]
    _ = _ := he
    _ ≤ _ := by
      have hevent : (∑' nz, if activeActualCount f C c hbound Y nz.1 ≠ nz.2
          then (activeSourceLaw f C c hbound Y s).mass nz else 0) =
          (Classical.choice hK).law.eventMass (fun nz =>
            fullColorCount (activeShifts f c Y) (activeModelPrimes f Y)
              (activePrimeColor f C hbound Y) nz.1 ≠ nz.2) := by
        simp only [activeSourceLaw, dif_pos hK, DiscreteDistribution.eventMass,
          activeActualCount]
        apply tsum_congr
        intro nz
        split_ifs <;> rfl
      exact hevent.trans_le (Classical.choice hK).error

theorem eventually_active_source_fields {f : ℕ → ℤ} {C c : ℝ}
    (hc : 0 < c) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (frameworkModulus (activeD f Y)),
      (∀ ω, 0 ≤ activeMassNat f C c hbound Y s ω) ∧
      HasSum (activeMassNat f C c hbound Y s) 1 ∧
      imageMass (activeMassNat f C c hbound Y s) (activeSourceNat f C c Y s) =
        uniformMass (residueClassesSample (activeN f Y) (frameworkModulus (activeD f Y)) s) ∧
      finiteEntropy (activeMassNat f C c hbound Y s) (activeZStarNat f C c Y s) ∧
      (∑' ω, if activeZNat f C c hbound Y s ω ≠ activeZStarNat f C c Y s ω
        then activeMassNat f C c hbound Y s ω else 0) ≤ 4 / activeMass f Y ^ (4 : ℕ) := by
  filter_upwards [eventually_active_model hc hbound hdiv] with Y hY s
  exact ⟨active_mass_nat_nonneg f C c hbound Y s, active_mass_nat_has_sum f C c hbound Y s,
    active_source_nat_uniform f C c hbound Y s (hY s),
    active_z_star_nat_finite_entropy f C c hbound Y s (hY s),
    active_coupling_error_nat f C c hbound Y s (hY s)⟩

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.active_source_nat_uniform
#print axioms LambertDigits.Pisot.Transfer.active_source_nat_model_marginal
#print axioms LambertDigits.Pisot.Transfer.active_z_star_nat_finite_entropy
#print axioms LambertDigits.Pisot.Transfer.active_coupling_error_nat
#print axioms LambertDigits.Pisot.Transfer.eventually_active_source_fields
