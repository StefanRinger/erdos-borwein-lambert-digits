import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticModel

/-! # The complete signed coupled source in the natural coding of the entropy frame -/

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

abbrev multiplicativeField (eta c : ℝ) (Y : ℕ) :=
  ↥(multiplicativeShifts eta c Y) → ℕ

abbrev multiplicativeJointSource (eta c : ℝ) (Y : ℕ) :=
  ℕ × multiplicativeField eta c Y

def multiplicativeFieldCode (eta c : ℝ) (Y : ℕ) :
    SourcesCode (multiplicativeField eta c Y) := natSourcesCode _

def multiplicativeSourcesCode (eta c : ℝ) (Y : ℕ) :
    SourcesCode (multiplicativeJointSource eta c Y) := natSourcesCode _

def multiplicativeActualCount {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y n : ℕ) :
    multiplicativeField eta c Y :=
  fullCount (multiplicativeShifts eta c Y) (multiplicativePrimes d Y) n

def multiplicativeReference {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ) :
    DiscreteDistribution (multiplicativeField eta c Y) :=
  natProductLaw (fun _ : ↥(multiplicativeShifts eta c Y) =>
    poissonDistribution (multiplicativeModelMass d Y) (multiplicative_model_mass_nonneg d Y))

def multiplicativeSourceLaw {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) :
    DiscreteDistribution (multiplicativeJointSource eta c Y) :=
  if h : Nonempty (multiplicativeCoupling d eta c Y s) then (Classical.choice h).law
  else (natDiracLaw 0).image (fun _ => (0, fun _ => 0))

def multiplicativeMassNat {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) : ℕ → ℝ :=
  ((multiplicativeSourcesCode eta c Y).lawNat (multiplicativeSourceLaw d eta c Y s)).mass

def multiplicativeSourceNat (eta c : ℝ) (Y : ℕ)
    (_s : Fin (frameworkModulus (multiplicativeD Y))) (ω : ℕ) : ℕ :=
  ((multiplicativeSourcesCode eta c Y).decode ω).1

def multiplicativeZNat {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) (ω : ℕ) : ℕ :=
  (multiplicativeFieldCode eta c Y).code
    (multiplicativeActualCount d eta c Y (multiplicativeSourceNat eta c Y s ω))

def multiplicativeZStarNat (eta c : ℝ) (Y : ℕ)
    (_s : Fin (frameworkModulus (multiplicativeD Y))) (ω : ℕ) : ℕ :=
  (multiplicativeFieldCode eta c Y).code ((multiplicativeSourcesCode eta c Y).decode ω).2

theorem multiplicative_mass_nat_nonneg {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) : ∀ ω, 0 ≤ multiplicativeMassNat d eta c Y s ω :=
  ((multiplicativeSourcesCode eta c Y).lawNat (multiplicativeSourceLaw d eta c Y s)).nonneg

theorem multiplicative_mass_nat_has_sum {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) : HasSum (multiplicativeMassNat d eta c Y s) 1 :=
  ((multiplicativeSourcesCode eta c Y).lawNat (multiplicativeSourceLaw d eta c Y s)).sum

theorem multiplicative_source_nat_uniform {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y)))
    (hK : Nonempty (multiplicativeCoupling d eta c Y s)) :
    imageMass (multiplicativeMassNat d eta c Y s) (multiplicativeSourceNat eta c Y s) =
      uniformMass (residueClassesSample (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) s) := by
  change imageMass ((multiplicativeSourcesCode eta c Y).lawNat
    (multiplicativeSourceLaw d eta c Y s)).mass
      (fun ω => Prod.fst ((multiplicativeSourcesCode eta c Y).decode ω)) = _
  rw [SourcesCode.law_nat_image_mass]
  funext n
  change ((multiplicativeSourceLaw d eta c Y s).image Prod.fst).mass n = _
  rw [DiscreteDistribution.image_fst_mass]
  simpa only [multiplicativeSourceLaw, dif_pos hK, LambertDigits.Examples.Poisson.sieve_sample_eq_framework_sample,
    uniformMass, one_div] using (Classical.choice hK).arith_marginal n

theorem multiplicative_source_nat_model_marginal {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD Y)))
    (hK : Nonempty (multiplicativeCoupling d eta c Y s)) :
    imageMass (multiplicativeMassNat d eta c Y s)
      (fun ω => ((multiplicativeSourcesCode eta c Y).decode ω).2) =
      (multiplicativeReference d eta c Y).mass := by
  change imageMass ((multiplicativeSourcesCode eta c Y).lawNat
    (multiplicativeSourceLaw d eta c Y s)).mass
      (fun ω => Prod.snd ((multiplicativeSourcesCode eta c Y).decode ω)) = _
  rw [SourcesCode.law_nat_image_mass]
  funext z
  change ((multiplicativeSourceLaw d eta c Y s).image Prod.snd).mass z = _
  rw [DiscreteDistribution.image_snd_mass]
  simpa only [multiplicativeSourceLaw, dif_pos hK, multiplicativeReference,
    natProductLaw, poissonDistribution, mean, multiplicativeModelMass, one_div] using
    (Classical.choice hK).poisson_marginal z

theorem multiplicative_reference_entropy_summable {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (Y : ℕ) :
    Summable (fun z => -(multiplicativeReference d eta c Y).mass z *
      Real.log ((multiplicativeReference d eta c Y).mass z)) := by
  change Summable (fun z => Real.negMulLog ((multiplicativeReference d eta c Y).mass z))
  apply nat_product_entropy_summable
  intro t
  exact poisson_negMulLog_summable (multiplicative_model_mass_nonneg d Y)

theorem multiplicative_z_star_nat_finite_entropy {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD Y)))
    (hK : Nonempty (multiplicativeCoupling d eta c Y s)) :
    finiteEntropy (multiplicativeMassNat d eta c Y s) (multiplicativeZStarNat eta c Y s) := by
  have hcode : imageMass (multiplicativeMassNat d eta c Y s) (multiplicativeZStarNat eta c Y s) =
      imageMass (multiplicativeReference d eta c Y).mass (multiplicativeFieldCode eta c Y).code := by
    rw [← multiplicative_source_nat_model_marginal d eta c Y s hK]
    exact (image_mass_composition (multiplicative_mass_nat_has_sum d eta c Y s).summable
      (fun ω => ((multiplicativeSourcesCode eta c Y).decode ω).2)
      (multiplicativeFieldCode eta c Y).code).symm
  unfold finiteEntropy
  rw [hcode]
  exact LambertDigits.Examples.Poisson.entropy_summable_code _ _ (multiplicative_reference_entropy_summable d eta c Y)

theorem multiplicative_coupling_error_nat {a : ℕ} (d : MStarData a)
    (eta c : ℝ) (Y : ℕ) (s : Fin (frameworkModulus (multiplicativeD Y)))
    (hK : Nonempty (multiplicativeCoupling d eta c Y s)) :
    (∑' ω, if multiplicativeZNat d eta c Y s ω ≠ multiplicativeZStarNat eta c Y s ω
      then multiplicativeMassNat d eta c Y s ω else 0) ≤
        4 / multiplicativeLambda Y ^ (4 : ℕ) := by
  have hh := congrFun ((multiplicativeSourcesCode eta c Y).law_nat_image_mass
    (multiplicativeSourceLaw d eta c Y s)
    (fun nz => decide (multiplicativeActualCount d eta c Y nz.1 ≠ nz.2))) true
  have he : (∑' ω, if multiplicativeActualCount d eta c Y
        ((multiplicativeSourcesCode eta c Y).decode ω).1 ≠
          ((multiplicativeSourcesCode eta c Y).decode ω).2
        then multiplicativeMassNat d eta c Y s ω else 0) =
      ∑' nz, if multiplicativeActualCount d eta c Y nz.1 ≠ nz.2
        then (multiplicativeSourceLaw d eta c Y s).mass nz else 0 := by
    simpa only [imageMass, decide_eq_true_eq, multiplicativeMassNat] using hh
  have hinj := (multiplicativeFieldCode eta c Y).leftInverse.injective
  calc
    _ = ∑' ω, if multiplicativeActualCount d eta c Y
        ((multiplicativeSourcesCode eta c Y).decode ω).1 ≠
          ((multiplicativeSourcesCode eta c Y).decode ω).2
        then multiplicativeMassNat d eta c Y s ω else 0 := by
      apply tsum_congr
      intro ω
      simp only [multiplicativeZNat, multiplicativeZStarNat, multiplicativeSourceNat, hinj.ne_iff]
    _ = _ := he
    _ ≤ _ := by
      have hevent : (∑' nz, if multiplicativeActualCount d eta c Y nz.1 ≠ nz.2
          then (multiplicativeSourceLaw d eta c Y s).mass nz else 0) =
          (Classical.choice hK).law.eventMass (fun nz =>
            fullCount (multiplicativeShifts eta c Y) (multiplicativePrimes d Y) nz.1 ≠ nz.2) := by
        simp only [multiplicativeSourceLaw, dif_pos hK, DiscreteDistribution.eventMass,
          multiplicativeActualCount]
        apply tsum_congr
        intro nz
        split_ifs <;> rfl
      exact hevent.trans_le (Classical.choice hK).error

theorem eventually_multiplicative_source_fields {a : ℕ} (d : MStarData a)
    {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (frameworkModulus (multiplicativeD Y)),
      (∀ ω, 0 ≤ multiplicativeMassNat d eta c Y s ω) ∧
      HasSum (multiplicativeMassNat d eta c Y s) 1 ∧
      imageMass (multiplicativeMassNat d eta c Y s) (multiplicativeSourceNat eta c Y s) =
        uniformMass (residueClassesSample (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) s) ∧
      finiteEntropy (multiplicativeMassNat d eta c Y s) (multiplicativeZStarNat eta c Y s) ∧
      (∑' ω, if multiplicativeZNat d eta c Y s ω ≠ multiplicativeZStarNat eta c Y s ω
        then multiplicativeMassNat d eta c Y s ω else 0) ≤
          4 / multiplicativeLambda Y ^ (4 : ℕ) := by
  filter_upwards [eventually_multiplicative_model d heta hc] with Y hY s
  exact ⟨multiplicative_mass_nat_nonneg d eta c Y s, multiplicative_mass_nat_has_sum d eta c Y s,
    multiplicative_source_nat_uniform d eta c Y s (hY s),
    multiplicative_z_star_nat_finite_entropy d eta c Y s (hY s),
    multiplicative_coupling_error_nat d eta c Y s (hY s)⟩

#print axioms multiplicative_source_nat_model_marginal
#print axioms multiplicative_coupling_error_nat
#print axioms eventually_multiplicative_source_fields

end LambertDigits.Pisot.Transfer
