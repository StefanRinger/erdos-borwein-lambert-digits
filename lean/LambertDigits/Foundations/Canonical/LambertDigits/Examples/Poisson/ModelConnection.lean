import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.Data
import LambertDigits.Arithmetic.Model.ModelProductCoupling

/-! # The concrete model fields of the framework instance

All theorems concern `omegaFrameworkData` itself. The only arithmetic
hypothesis still supplied here is the existence of its actual coupling;
neither model normality nor an independent copy of the remainder occurs
in the theorem statement.
-/

noncomputable section
open Finset Real Filter LambertDigits.Foundations.Entropy LambertDigits.Foundations.Entropy.ExampleParameters
open scoped Classical Topology

namespace LambertDigits.Examples.Poisson

set_option backward.isDefEq.respectTransparency false

/-- The inverse field as an explicit rewrite rule, including vector-valued
codes. Its statement does not leave `Function.LeftInverse` folded. -/
theorem sources_code_decode_code {I : Type*} (C : SourcesCode I) (i : I) :
    C.decode (C.code i) = i := C.leftInverse i

/-- The coded model name is literally the affine Poisson name, as a whole
function on all rows and positions. -/
theorem omega_model_name_at_model_code (Y : ℝ) (θ : PUnit.{1})
    (s : Fin (frameworkModulus (D Y))) (w : ℕ) (z : omegaModel Y) :
    omegaModelName Y θ s w ((omegaModelCode Y).code z) =
      (fun d => modelDigitsName 2 (ell Y)
        (omegaTranslation Y s w d + ∑ i, Poisson.readMatrix Y s d i * (z i : ℝ))) := by
  unfold omegaModelName
  rw [sources_code_decode_code]

/-- Summable entropy remains summable under an injective code
into the natural numbers, even when the code is not surjective. -/
theorem entropy_summable_code {I : Type*} (C : SourcesCode I) (p : I → ℝ)
    (hp : Summable (fun i => -(p i) * log (p i))) :
    Summable (fun n => -(imageMass p C.code n) * log (imageMass p C.code n)) := by
  apply (C.leftInverse.injective.summable_iff (fun n hn => ?_)).mp
  · simpa only [Function.comp_def, encoded_mass_code] using hp
  · have hz : imageMass p C.code n = 0 := by
      have hne (i : I) : C.code i ≠ n := fun h => hn ⟨i, h⟩
      simp only [imageMass, hne, if_false, tsum_zero]
    simp only [hz, neg_zero, zero_mul]

/-- Finite entropy of the complete, actually encoded model. -/
theorem omega_z_star_finite_entropy (Y : ℝ) (s : Fin (frameworkModulus (D Y)))
    (hK : Nonempty (OmegaCoupling Y s)) :
    finiteEntropy (omegaMass Y s) (omegaZStar Y s) := by
  have hcode : imageMass (omegaMass Y s) (omegaZStar Y s) =
      imageMass
        (poissonReferenceProduct (I := Fin (offsetCount Y)) (mu Y) (mu_nonneg Y)).mass
        (omegaModelCode Y).code := by
    rw [← omega_model_image Y s hK]
    exact (image_mass_composition (omega_mass_has_sum Y s).summable
      (fun q => ((omegaSourcesCode Y).decode q).2) (omegaModelCode Y).code).symm
  unfold finiteEntropy
  rw [hcode]
  apply entropy_summable_code
  simpa only [negMulLog] using
    (poisson_product_neg_mul_log_summable (I := Fin (offsetCount Y)) (mu_nonneg Y))

/-- The complete product law implies each genuine coordinate marginal. -/
theorem omega_model_coordinate (Y : ℝ) (s : Fin (frameworkModulus (D Y)))
    (hK : Nonempty (OmegaCoupling Y s)) (i : Fin (offsetCount Y)) (n : ℕ) :
    LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward (omegaMass Y s)
      (fun q => ((omegaSourcesCode Y).decode q).2 i) n =
        LambertDigits.Digits.Foundation.PoissonCells.poissonWeight (mu Y) n := by
  rw [← image_mass_eq_weighted_pushforward]
  have hcomp := congrFun (image_mass_composition (omega_mass_has_sum Y s).summable
    (fun q => ((omegaSourcesCode Y).decode q).2) (fun z => z i)) n
  rw [omega_model_image Y s hK] at hcomp
  rw [← hcomp]
  have hprod : poissonReferenceProduct (I := Fin (offsetCount Y)) (mu Y) (mu_nonneg Y) =
      LambertDigits.Arithmetic.Model.DiscreteDistribution.productLaw
        (fun _ : Fin (offsetCount Y) => LambertDigits.Arithmetic.Model.poissonDistribution (mu Y) (mu_nonneg Y)) := by
    apply LambertDigits.Arithmetic.Model.DiscreteDistribution.ext_mass
    intro z
    rfl
  change ((poissonReferenceProduct (I := Fin (offsetCount Y)) (mu Y) (mu_nonneg Y)).image
    (fun z => z i)).mass n = _
  rw [hprod, LambertDigits.Arithmetic.Model.DiscreteDistribution.product_law_image_coordinate]
  rfl

theorem omega_model_alphabet :
    ∀ᶠ Y : ℝ in atTop, ∀ θ s w z d,
      (omegaFrameworkData.scale Y).modelName θ s w z d ∈
        omegaFrameworkData.alphabet (omegaFrameworkData.scale Y).ell θ := by
  exact Filter.Eventually.of_forall (fun Y θ s w z d =>
    model_digits_name_mem_alphabet (by norm_num : 0 < (2 : ℕ)) _ _)

theorem omega_gain_nonneg :
    ∀ᶠ Y : ℝ in atTop, ∀ s w e, 0 ≤ (omegaFrameworkData.scale Y).gain s w e := by
  filter_upwards [Poisson.record_gain_nonneg_eventually] with Y hY s w e
  exact hY ((omegaRecordCode Y).decode e)

theorem omega_model_finite
    (hK : ∀ᶠ Y : ℝ in atTop, ∀ s, Nonempty (OmegaCoupling Y s)) :
    ∀ᶠ Y : ℝ in atTop, ∀ s,
      finiteEntropy ((omegaFrameworkData.scale Y).p s) ((omegaFrameworkData.scale Y).zStar s) := by
  filter_upwards [hK] with Y hY s
  exact omega_z_star_finite_entropy Y s (hY s)

/-- Atom bound for the completed natural-number record and model codes. -/
theorem omega_atom_bound
    (hK : ∀ᶠ Y : ℝ in atTop, ∀ s, Nonempty (OmegaCoupling Y s)) :
    ∀ᶠ Y : ℝ in atTop, ∀ θ s w c e,
      (∑' q, if (omegaFrameworkData.scale Y).modelName θ s w
          ((omegaFrameworkData.scale Y).zStar s q) = c ∧
          (omegaFrameworkData.scale Y).eta s w ((omegaFrameworkData.scale Y).zStar s q) = e
        then (omegaFrameworkData.scale Y).p s q else 0) ≤
      (∑' q, if (omegaFrameworkData.scale Y).eta s w
          ((omegaFrameworkData.scale Y).zStar s q) = e
        then (omegaFrameworkData.scale Y).p s q else 0) *
        (2 : ℝ) ^ (-(omegaFrameworkData.scale Y).gain s w e) := by
  filter_upwards [hK, Poisson.digit_atom_coupled_eventually (Ω := ℕ) (W := ℕ)]
    with Y hY hA
  intro θ s w c e
  have hZ : LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward (omegaMass Y s)
      (fun q => ((omegaSourcesCode Y).decode q).2) =
        (poissonReferenceProduct (I := Fin (offsetCount Y)) (mu Y) (mu_nonneg Y)).mass := by
    rw [← image_mass_eq_weighted_pushforward]
    exact omega_model_image Y s (hY s)
  have ha := hA s (omegaMass Y s) (omega_mass_has_sum Y s).summable
    (fun q => ((omegaSourcesCode Y).decode q).2) hZ (omegaTranslation Y s) w
  have hc := Poisson.atom_bound_recordcode (omegaMass Y s)
    (fun q d => modelDigitsName 2 (ell Y)
      (omegaTranslation Y s w d + ∑ i, Poisson.readMatrix Y s d i *
        (((omegaSourcesCode Y).decode q).2 i : ℝ)))
    (fun q => Poisson.record Y s ((omegaSourcesCode Y).decode q).2)
    (omegaRecordCode Y).code (omegaRecordCode Y).decode (omegaRecordCode Y).leftInverse
    (Poisson.recordGain Y) (by
      intro a r
      convert ha a r using 1 <;> congr <;> funext q <;> split_ifs <;> rfl) c e
  simp only [omegaFrameworkData, omegaFrameworkScale, omegaEta, omegaGain,
    omegaZStar, sources_code_decode_code, omega_model_name_at_model_code] at hc ⊢
  convert hc using 1 <;> congr <;> funext q <;> split_ifs <;> rfl

/-- The actual record gain used by the framework is asymptotically full. -/
theorem omega_gain
    (hK : ∀ᶠ Y : ℝ in atTop, ∀ s, Nonempty (OmegaCoupling Y s)) :
    ∀ᶠ Y : ℝ in atTop,
      (1 - omegaFrameworkData.gainError Y) *
        ((omegaFrameworkData.scale Y).M * (omegaFrameworkData.scale Y).ell : ℝ) *
          omegaFrameworkData.h ≤ (omegaFrameworkData.scale Y).middleGain := by
  filter_upwards [hK, Poisson.record_gain_eventually (Ω := ℕ)] with Y hY hG
  have hh := hG (omegaMass Y) (omega_mass_has_sum Y)
    (fun s q => ((omegaSourcesCode Y).decode q).2)
    (fun s i _ n => omega_model_coordinate Y s (hY s) i n)
  have hrhs : (omegaFrameworkData.scale Y).middleGain =
      (∑ s : Fin (frameworkModulus (D Y)), ∑' q, omegaMass Y s q *
        Poisson.recordGain Y (Poisson.record Y s ((omegaSourcesCode Y).decode q).2)) /
          (frameworkModulus (D Y) : ℝ) := by
    simp only [omegaFrameworkData, omegaFrameworkScale, FrameworkScale.middleGain,
      omegaGain, omegaEta, omegaZStar, sources_code_decode_code]
  rw [hrhs]
  have hlhs : (1 - omegaFrameworkData.gainError Y) *
      ((omegaFrameworkData.scale Y).M * (omegaFrameworkData.scale Y).ell : ℝ) *
        omegaFrameworkData.h =
      (((dilations (D Y)).card : ℝ) * (ell Y : ℝ)) * gainAssemblyFactor Y := by
    simp only [omegaFrameworkData, omegaFrameworkScale, FrameworkScale.M,
      logb_self_eq_one one_lt_two]
    ring
  rw [hlhs]
  exact hh

#print axioms omega_z_star_finite_entropy
#print axioms omega_model_coordinate
#print axioms omega_model_alphabet
#print axioms omega_gain_nonneg
#print axioms omega_model_finite
#print axioms omega_atom_bound
#print axioms omega_gain

set_option pp.proofs false in
#print omega_z_star_finite_entropy
set_option pp.proofs false in
#print omega_model_alphabet
set_option pp.proofs false in
#print omega_gain_nonneg
set_option pp.proofs false in
#print omega_model_finite
set_option pp.proofs false in
#print omega_atom_bound
set_option pp.proofs false in
#print omega_gain

end LambertDigits.Examples.Poisson
