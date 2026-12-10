import LambertDigits.MultiValue.Model.Pisot.Model

/-! The original natural-number coding of the genuine full signed
coupling; no projected coupling is substituted for this source. -/
noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

set_option backward.isDefEq.respectTransparency false

/-- The actual full signed coupled source and its exact marginals.
-/
abbrev multiplicativeField (Y : ℕ) :=
  (↥(multiplicativeShifts d Y) × Fin rank) → ℕ

/-- The actual full signed coupled source and its exact marginals.
-/
abbrev multiplicativeJointSource (Y : ℕ) :=
  ℕ × multiplicativeField d Y

/-- The actual full signed coupled source and its exact marginals.
-/
def multiplicativeFieldCode (Y : ℕ) :
    SourcesCode (multiplicativeField d Y) := natSourcesCode _

/-- The actual full signed coupled source and its exact marginals.
-/
def multiplicativeSourcesCode (Y : ℕ) :
    SourcesCode (multiplicativeJointSource d Y) := natSourcesCode _

/-- The actual full signed coupled source and its exact marginals.
-/
def multiplicativeActualCount {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y n : ℕ) :
    multiplicativeField d Y :=
  LambertDigits.Sieve.PrimeClasses.fullColorCount (multiplicativeShifts d Y)
    (multiplicativePrimes d Y) (multiplicativePrimeColor d Y) n

/-- The actual full signed coupled source and its exact marginals.
-/
def multiplicativeReference {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ) :
    DiscreteDistribution (multiplicativeField d Y) :=
  natProductLaw (fun tb : ↥(multiplicativeShifts d Y) × Fin rank =>
    poissonDistribution (multiplicativeModelMass d Y tb.2) (multiplicative_model_mass_nonneg d Y tb.2))

/-- The actual full signed coupled source and its exact marginals.
-/
def multiplicativeSourceLaw {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) :
    DiscreteDistribution (multiplicativeJointSource d Y) :=
  if h : Nonempty (multiplicativeCoupling d Y s) then (Classical.choice h).law
  else (natDiracLaw 0).image (fun _ => (0, fun _ => 0))

/-- The actual full signed coupled source and its exact marginals.
-/
def multiplicativeMassNat {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) : ℕ → ℝ :=
  ((multiplicativeSourcesCode d Y).lawNat (multiplicativeSourceLaw d Y s)).mass

/-- The actual full signed coupled source and its exact marginals.
-/
def multiplicativeSourceNat (Y : ℕ)
    (_s : Fin (frameworkModulus (multiplicativeD d Y))) (ω : ℕ) : ℕ :=
  ((multiplicativeSourcesCode d Y).decode ω).1

/-- The actual full signed coupled source and its exact marginals.
-/
def multiplicativeZNat {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) (ω : ℕ) : ℕ :=
  (multiplicativeFieldCode d Y).code
    (multiplicativeActualCount d Y (multiplicativeSourceNat d Y s ω))

/-- The actual full signed coupled source and its exact marginals.
-/
def multiplicativeZStarNat (Y : ℕ)
    (_s : Fin (frameworkModulus (multiplicativeD d Y))) (ω : ℕ) : ℕ :=
  (multiplicativeFieldCode d Y).code ((multiplicativeSourcesCode d Y).decode ω).2

/-- The actual full signed coupled source and its exact marginals.
-/
theorem multiplicative_mass_nat_nonneg {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) : ∀ ω, 0 ≤ multiplicativeMassNat d Y s ω :=
  ((multiplicativeSourcesCode d Y).lawNat (multiplicativeSourceLaw d Y s)).nonneg

/-- The actual full signed coupled source and its exact marginals.
-/
theorem multiplicative_mass_nat_has_sum {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y))) : HasSum (multiplicativeMassNat d Y s) 1 :=
  ((multiplicativeSourcesCode d Y).lawNat (multiplicativeSourceLaw d Y s)).sum

/-- The actual full signed coupled source and its exact marginals.
-/
theorem multiplicative_source_nat_uniform {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD d Y)))
    (hK : Nonempty (multiplicativeCoupling d Y s)) :
    imageMass (multiplicativeMassNat d Y s) (multiplicativeSourceNat d Y s) =
      uniformMass (residueClassesSample (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s) := by
  change imageMass ((multiplicativeSourcesCode d Y).lawNat
    (multiplicativeSourceLaw d Y s)).mass
      (fun ω => Prod.fst ((multiplicativeSourcesCode d Y).decode ω)) = _
  rw [SourcesCode.law_nat_image_mass]
  funext n
  change ((multiplicativeSourceLaw d Y s).image Prod.fst).mass n = _
  rw [DiscreteDistribution.image_fst_mass]
  simpa only [multiplicativeSourceLaw, dif_pos hK, LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample,
    uniformMass, one_div] using (Classical.choice hK).arith_marginal n

/-- The actual full signed coupled source and its exact marginals.
-/
theorem multiplicative_source_nat_model_marginal {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d Y)))
    (hK : Nonempty (multiplicativeCoupling d Y s)) :
    imageMass (multiplicativeMassNat d Y s)
      (fun ω => ((multiplicativeSourcesCode d Y).decode ω).2) =
      (multiplicativeReference d Y).mass := by
  change imageMass ((multiplicativeSourcesCode d Y).lawNat
    (multiplicativeSourceLaw d Y s)).mass
      (fun ω => Prod.snd ((multiplicativeSourcesCode d Y).decode ω)) = _
  rw [SourcesCode.law_nat_image_mass]
  funext z
  change ((multiplicativeSourceLaw d Y s).image Prod.snd).mass z = _
  rw [DiscreteDistribution.image_snd_mass]
  simpa only [multiplicativeSourceLaw, dif_pos hK, multiplicativeReference,
    natProductLaw, poissonDistribution, multiplicative_color_mean_eq, one_div] using
    (Classical.choice hK).poisson_marginal z

/-- The actual full signed coupled source and its exact marginals.
-/
theorem multiplicative_reference_entropy_summable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (Y : ℕ) :
    Summable (fun z => -(multiplicativeReference d Y).mass z *
      Real.log ((multiplicativeReference d Y).mass z)) := by
  change Summable (fun z => Real.negMulLog ((multiplicativeReference d Y).mass z))
  apply nat_product_entropy_summable
  intro t
  exact poisson_negMulLog_summable (multiplicative_model_mass_nonneg d Y t.2)

/-- The actual full signed coupled source and its exact marginals.
-/
theorem multiplicative_z_star_nat_finite_entropy {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d Y)))
    (hK : Nonempty (multiplicativeCoupling d Y s)) :
    finiteEntropy (multiplicativeMassNat d Y s) (multiplicativeZStarNat d Y s) := by
  have hcode : imageMass (multiplicativeMassNat d Y s) (multiplicativeZStarNat d Y s) =
      imageMass (multiplicativeReference d Y).mass (multiplicativeFieldCode d Y).code := by
    rw [← multiplicative_source_nat_model_marginal d Y s hK]
    exact (image_mass_composition (multiplicative_mass_nat_has_sum d Y s).summable
      (fun ω => ((multiplicativeSourcesCode d Y).decode ω).2)
      (multiplicativeFieldCode d Y).code).symm
  unfold finiteEntropy
  rw [hcode]
  exact LambertDigits.Examples.Poisson.entropy_summable_code _ _ (multiplicative_reference_entropy_summable d Y)

/-- The actual full signed coupled source and its exact marginals.
-/
theorem multiplicative_coupling_error_nat {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD d Y)))
    (hK : Nonempty (multiplicativeCoupling d Y s)) :
    (∑' ω, if multiplicativeZNat d Y s ω ≠ multiplicativeZStarNat d Y s ω
      then multiplicativeMassNat d Y s ω else 0) ≤
        4 / multiplicativeLambda d Y ^ (4 : ℕ) := by
  have hh := congrFun ((multiplicativeSourcesCode d Y).law_nat_image_mass
    (multiplicativeSourceLaw d Y s)
    (fun nz => decide (multiplicativeActualCount d Y nz.1 ≠ nz.2))) true
  have he : (∑' ω, if multiplicativeActualCount d Y
        ((multiplicativeSourcesCode d Y).decode ω).1 ≠
          ((multiplicativeSourcesCode d Y).decode ω).2
        then multiplicativeMassNat d Y s ω else 0) =
      ∑' nz, if multiplicativeActualCount d Y nz.1 ≠ nz.2
        then (multiplicativeSourceLaw d Y s).mass nz else 0 := by
    simpa only [imageMass, decide_eq_true_eq, multiplicativeMassNat] using hh
  have hinj := (multiplicativeFieldCode d Y).leftInverse.injective
  calc
    _ = ∑' ω, if multiplicativeActualCount d Y
        ((multiplicativeSourcesCode d Y).decode ω).1 ≠
          ((multiplicativeSourcesCode d Y).decode ω).2
        then multiplicativeMassNat d Y s ω else 0 := by
      apply tsum_congr
      intro ω
      simp only [multiplicativeZNat, multiplicativeZStarNat, multiplicativeSourceNat, hinj.ne_iff]
    _ = _ := he
    _ ≤ _ := by
      have hevent : (∑' nz, if multiplicativeActualCount d Y nz.1 ≠ nz.2
          then (multiplicativeSourceLaw d Y s).mass nz else 0) =
          (Classical.choice hK).law.eventMass (fun nz =>
            LambertDigits.Sieve.PrimeClasses.fullColorCount (multiplicativeShifts d Y)
    (multiplicativePrimes d Y) (multiplicativePrimeColor d Y) nz.1 ≠ nz.2) := by
        simp only [multiplicativeSourceLaw, dif_pos hK, DiscreteDistribution.eventMass,
          multiplicativeActualCount]
        apply tsum_congr
        intro nz
        split_ifs <;> rfl
      exact hevent.trans_le (Classical.choice hK).error

#print axioms multiplicative_source_nat_uniform
#print axioms multiplicative_source_nat_model_marginal
#print axioms multiplicative_coupling_error_nat
end LambertDigits.MultiValue.Model.Pisot
