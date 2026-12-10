import LambertDigits.Rates.Pisot.Arithmetic.Model

/-! The original natural-number coding of the genuine full signed
coupling; no projected coupling is substituted for this source. -/
noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence
open scoped Classical BigOperators Topology

namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)

set_option backward.isDefEq.respectTransparency false

/-- The actual full signed coupled source and its exact marginals. -/
abbrev multiplicativeField (Y : ℕ) :=
  ↥(multiplicativeShifts d padding Y) → ℕ

/-- The actual full signed coupled source and its exact marginals. -/
abbrev multiplicativeJointSource (Y : ℕ) :=
  ℕ × multiplicativeField d padding Y

/-- The actual full signed coupled source and its exact marginals. -/
def multiplicativeFieldCode (Y : ℕ) :
    SourcesCode (multiplicativeField d padding Y) := natSourcesCode _

/-- The actual full signed coupled source and its exact marginals. -/
def multiplicativeSourcesCode (Y : ℕ) :
    SourcesCode (multiplicativeJointSource d padding Y) := natSourcesCode _

/-- The actual full signed coupled source and its exact marginals. -/
def multiplicativeActualCount {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y n : ℕ) :
    multiplicativeField d padding Y :=
  fullCount (multiplicativeShifts d padding Y) (multiplicativePrimes d padding Y) n

/-- The actual full signed coupled source and its exact marginals. -/
def multiplicativeReference {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) :
    DiscreteDistribution (multiplicativeField d padding Y) :=
  natProductLaw (fun _ : ↥(multiplicativeShifts d padding Y) =>
    poissonDistribution (multiplicativeModelMass d padding Y) (multiplicative_model_mass_nonneg d padding Y))

/-- The actual full signed coupled source and its exact marginals. -/
def multiplicativeSourceLaw {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) :
    DiscreteDistribution (multiplicativeJointSource d padding Y) :=
  if h : Nonempty (multiplicativeCoupling d padding Y s) then (Classical.choice h).law
  else (natDiracLaw 0).image (fun _ => (0, fun _ => 0))

/-- The actual full signed coupled source and its exact marginals. -/
def multiplicativeMassNat {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) : ℕ → ℝ :=
  ((multiplicativeSourcesCode d padding Y).lawNat (multiplicativeSourceLaw d padding Y s)).mass

/-- The actual full signed coupled source and its exact marginals. -/
def multiplicativeSourceNat (Y : ℕ)
    (_s : Fin (frameworkModulus (multiplicativeD d padding Y))) (ω : ℕ) : ℕ :=
  ((multiplicativeSourcesCode d padding Y).decode ω).1

/-- The actual full signed coupled source and its exact marginals. -/
def multiplicativeZNat {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) (ω : ℕ) : ℕ :=
  (multiplicativeFieldCode d padding Y).code
    (multiplicativeActualCount d padding Y (multiplicativeSourceNat d padding Y s ω))

/-- The actual full signed coupled source and its exact marginals. -/
def multiplicativeZStarNat (Y : ℕ)
    (_s : Fin (frameworkModulus (multiplicativeD d padding Y))) (ω : ℕ) : ℕ :=
  (multiplicativeFieldCode d padding Y).code ((multiplicativeSourcesCode d padding Y).decode ω).2

/-- The actual full signed coupled source and its exact marginals. -/
theorem multiplicative_mass_nat_nonneg {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) : ∀ ω, 0 ≤ multiplicativeMassNat d padding Y s ω :=
  ((multiplicativeSourcesCode d padding Y).lawNat (multiplicativeSourceLaw d padding Y s)).nonneg

/-- The actual full signed coupled source and its exact marginals. -/
theorem multiplicative_mass_nat_has_sum {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) : HasSum (multiplicativeMassNat d padding Y s) 1 :=
  ((multiplicativeSourcesCode d padding Y).lawNat (multiplicativeSourceLaw d padding Y s)).sum

/-- The actual full signed coupled source and its exact marginals. -/
theorem multiplicative_source_nat_uniform {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y)))
    (hK : Nonempty (multiplicativeCoupling d padding Y s)) :
    imageMass (multiplicativeMassNat d padding Y s) (multiplicativeSourceNat d padding Y s) =
      uniformMass (residueClassesSample (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s) := by
  change imageMass ((multiplicativeSourcesCode d padding Y).lawNat
    (multiplicativeSourceLaw d padding Y s)).mass
      (fun ω => Prod.fst ((multiplicativeSourcesCode d padding Y).decode ω)) = _
  rw [SourcesCode.law_nat_image_mass]
  funext n
  change ((multiplicativeSourceLaw d padding Y s).image Prod.fst).mass n = _
  rw [DiscreteDistribution.image_fst_mass]
  simpa only [multiplicativeSourceLaw, dif_pos hK, LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample,
    uniformMass, one_div] using (Classical.choice hK).arith_marginal n

/-- The actual full signed coupled source and its exact marginals. -/
theorem multiplicative_source_nat_model_marginal {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d padding Y)))
    (hK : Nonempty (multiplicativeCoupling d padding Y s)) :
    imageMass (multiplicativeMassNat d padding Y s)
      (fun ω => ((multiplicativeSourcesCode d padding Y).decode ω).2) =
      (multiplicativeReference d padding Y).mass := by
  change imageMass ((multiplicativeSourcesCode d padding Y).lawNat
    (multiplicativeSourceLaw d padding Y s)).mass
      (fun ω => Prod.snd ((multiplicativeSourcesCode d padding Y).decode ω)) = _
  rw [SourcesCode.law_nat_image_mass]
  funext z
  change ((multiplicativeSourceLaw d padding Y s).image Prod.snd).mass z = _
  rw [DiscreteDistribution.image_snd_mass]
  simpa only [multiplicativeSourceLaw, dif_pos hK, multiplicativeReference,
    natProductLaw, poissonDistribution, mean, multiplicative_model_mass_eq_sum, one_div] using
    (Classical.choice hK).poisson_marginal z

/-- The actual full signed coupled source and its exact marginals. -/
theorem multiplicative_reference_entropy_summable {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (Y : ℕ) :
    Summable (fun z => -(multiplicativeReference d padding Y).mass z *
      Real.log ((multiplicativeReference d padding Y).mass z)) := by
  change Summable (fun z => Real.negMulLog ((multiplicativeReference d padding Y).mass z))
  apply nat_product_entropy_summable
  intro t
  exact poisson_negMulLog_summable (multiplicative_model_mass_nonneg d padding Y)

/-- The actual full signed coupled source and its exact marginals. -/
theorem multiplicative_z_star_nat_finite_entropy {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d padding Y)))
    (hK : Nonempty (multiplicativeCoupling d padding Y s)) :
    finiteEntropy (multiplicativeMassNat d padding Y s) (multiplicativeZStarNat d padding Y s) := by
  have hcode : imageMass (multiplicativeMassNat d padding Y s) (multiplicativeZStarNat d padding Y s) =
      imageMass (multiplicativeReference d padding Y).mass (multiplicativeFieldCode d padding Y).code := by
    rw [← multiplicative_source_nat_model_marginal d padding Y s hK]
    exact (image_mass_composition (multiplicative_mass_nat_has_sum d padding Y s).summable
      (fun ω => ((multiplicativeSourcesCode d padding Y).decode ω).2)
      (multiplicativeFieldCode d padding Y).code).symm
  unfold finiteEntropy
  rw [hcode]
  exact LambertDigits.Examples.Poisson.entropy_summable_code _ _ (multiplicative_reference_entropy_summable d padding Y)

/-- The actual full signed coupled source and its exact marginals. -/
theorem multiplicative_coupling_error_nat {a : ℕ} (d : MStarDataDiv a) (padding : ℝ)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d padding Y)))
    (hK : Nonempty (multiplicativeCoupling d padding Y s)) :
    (∑' ω, if multiplicativeZNat d padding Y s ω ≠ multiplicativeZStarNat d padding Y s ω
      then multiplicativeMassNat d padding Y s ω else 0) ≤
        4 / multiplicativeLambda d padding Y ^ (4 : ℕ) := by
  have hh := congrFun ((multiplicativeSourcesCode d padding Y).law_nat_image_mass
    (multiplicativeSourceLaw d padding Y s)
    (fun nz => decide (multiplicativeActualCount d padding Y nz.1 ≠ nz.2))) true
  have he : (∑' ω, if multiplicativeActualCount d padding Y
        ((multiplicativeSourcesCode d padding Y).decode ω).1 ≠
          ((multiplicativeSourcesCode d padding Y).decode ω).2
        then multiplicativeMassNat d padding Y s ω else 0) =
      ∑' nz, if multiplicativeActualCount d padding Y nz.1 ≠ nz.2
        then (multiplicativeSourceLaw d padding Y s).mass nz else 0 := by
    simpa only [imageMass, decide_eq_true_eq, multiplicativeMassNat] using hh
  have hinj := (multiplicativeFieldCode d padding Y).leftInverse.injective
  calc
    _ = ∑' ω, if multiplicativeActualCount d padding Y
        ((multiplicativeSourcesCode d padding Y).decode ω).1 ≠
          ((multiplicativeSourcesCode d padding Y).decode ω).2
        then multiplicativeMassNat d padding Y s ω else 0 := by
      apply tsum_congr
      intro ω
      simp only [multiplicativeZNat, multiplicativeZStarNat, multiplicativeSourceNat, hinj.ne_iff]
    _ = _ := he
    _ ≤ _ := by
      have hevent : (∑' nz, if multiplicativeActualCount d padding Y nz.1 ≠ nz.2
          then (multiplicativeSourceLaw d padding Y s).mass nz else 0) =
          (Classical.choice hK).law.eventMass (fun nz =>
            fullCount (multiplicativeShifts d padding Y) (multiplicativePrimes d padding Y) nz.1 ≠ nz.2) := by
        simp only [multiplicativeSourceLaw, dif_pos hK, DiscreteDistribution.eventMass,
          multiplicativeActualCount]
        apply tsum_congr
        intro nz
        split_ifs <;> rfl
      exact hevent.trans_le (Classical.choice hK).error

#print axioms multiplicative_source_nat_uniform
#print axioms multiplicative_source_nat_model_marginal
#print axioms multiplicative_coupling_error_nat
end LambertDigits.Rates.Pisot.Arithmetic
