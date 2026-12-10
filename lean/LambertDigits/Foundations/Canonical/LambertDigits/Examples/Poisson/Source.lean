import LambertDigits.Foundations.Canonical.Foundations_Entropy
import LambertDigits.Arithmetic.Model.ModelProductLaw
import LambertDigits.Sieve.SmallAtomsProof

/-! # The common original source from Section

The source carries both the original n and the entire model vector.
The uniform fiber lift preserves the joint counting law.
In particular, the remainder is never made independent of the model.
-/

noncomputable section
open Finset Filter Real
open scoped BigOperators Classical Topology

namespace LambertDigits.Examples.Poisson
open LambertDigits.Foundations.Entropy LambertDigits.Foundations.Entropy.ExampleParameters LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

set_option backward.isDefEq.respectTransparency false

/-- Number of all offset coordinates, including both endpoints of T. -/
def offsetCount (Y : ℝ) : ℕ := D Y * (ell Y + H0 Y + 1) + 1

abbrev omegaModel (Y : ℝ) := Fin (offsetCount Y) → ℕ
abbrev OmegaSource (Y : ℝ) := ℕ × omegaModel Y

/-- The public Fin indexing is exactly the original natural offset. -/
def offsetEquiv (Y : ℝ) : Fin (offsetCount Y) ≃ ↥(offsetField Y) where
  toFun i := ⟨i.val, Finset.mem_range.mpr i.isLt⟩
  invFun t := ⟨t.val, Finset.mem_range.mp t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- No offset permutation is introduced by this reindexing. -/
def modelVectorEquiv (Y : ℝ) : (↥(offsetField Y) → ℕ) ≃ omegaModel Y where
  toFun z i := z (offsetEquiv Y i)
  invFun z t := z ((offsetEquiv Y).symm t)
  left_inv z := by funext t; simp
  right_inv z := by funext t; simp

/-- The actual vector coupled by Lemma.
-/
def omegaActualCount (Y : ℝ) (n : ℕ) : omegaModel Y :=
  fun i => ((primeWindowSet Y).filter fun p => p ∣ n + i.val).card

@[simp] theorem model_vector_equiv_count (Y : ℝ) (n : ℕ) :
    modelVectorEquiv Y (count (offsetField Y) (primeWindowSet Y) n) =
      omegaActualCount Y n := rfl

/-- The progression uses exactly the frame's real endpoints.
-/
theorem sieve_sample_eq_framework_sample (N : ℝ) (Q : ℕ) (s : Fin Q) :
    probe N Q s = residueClassesSample N Q s := by
  unfold probe LambertDigits.Arithmetic.Model.initialClass LambertDigits.Arithmetic.Model.sample residueClassesSample positions
  apply Finset.filter_congr
  intro n hn
  change n % Q = s.val % Q ↔ n % Q = s.val
  rw [Nat.mod_eq_of_lt s.isLt]

theorem window_mean_eq_mu (Y : ℝ) : mean (primeWindowSet Y) = mu Y := by
  simp only [mean, mu, one_div]

/-- This is a concrete coupling lifted to its actual integer source.
There is no field asserting independence of that source and the model.
-/
structure OmegaCoupling (Y : ℝ) (s : Fin (frameworkModulus (D Y))) where
  law : DiscreteDistribution (OmegaSource Y)
  sourceMarginal : ∀ n,
    (law.image Prod.fst).mass n =
      uniformMass (residueClassesSample (N Y) (frameworkModulus (D Y)) s) n
  modelMarginal : law.image Prod.snd =
    poissonReferenceProduct (I := Fin (offsetCount Y)) (mu Y) (mu_nonneg Y)
  error : (∑' nz, if omegaActualCount Y nz.1 ≠ nz.2 then law.mass nz else 0) ≤
    4 / lambda Y ^ 4

/-- Exact transport of the full count coupling to n and Fin-indexed counts.
-/
def omegaCouplingFromCounters (Y : ℝ) (s : Fin (frameworkModulus (D Y)))
    (hS : (probe (N Y) (frameworkModulus (D Y)) s).Nonempty)
    (C : CountCoupling (N Y) (lambda Y) (frameworkModulus (D Y))
      (offsetField Y) (primeWindowSet Y) s) : OmegaCoupling Y s := by
  let f := count (offsetField Y) (primeWindowSet Y)
  have hC : ∀ v : ↥(offsetField Y) → ℕ, (∑' z, C.law.mass (v,z)) =
      (fiberCount (probe (N Y) (frameworkModulus (D Y)) s) f v : ℝ) /
        (probe (N Y) (frameworkModulus (D Y)) s).card := by
    intro v
    have hf : (countFiber (N Y) (frameworkModulus (D Y))
        (offsetField Y) (primeWindowSet Y) s v).card =
        fiberCount (probe (N Y) (frameworkModulus (D Y)) s) f v := by
      unfold countFiber fiberCount
      congr 1
      ext n
      simp only [mem_filter, f]
    simpa only [hf] using C.arith_marginal v
  let H := uniformFiberLift (probe (N Y) (frameworkModulus (D Y)) s) hS f C.law hC
  let e : (ℕ × (↥(offsetField Y) → ℕ)) ≃ OmegaSource Y :=
    Equiv.prodCongr (Equiv.refl ℕ) (modelVectorEquiv Y)
  let L := H.law.image e
  have hfst (n : ℕ) : (L.image Prod.fst).mass n =
      if n ∈ probe (N Y) (frameworkModulus (D Y)) s then
        (1 : ℝ) / (probe (N Y) (frameworkModulus (D Y)) s).card else 0 := by
    rw [DiscreteDistribution.image_composition_mass]
    change (H.law.image Prod.fst).mass n = _
    rw [DiscreteDistribution.image_fst_mass]
    exact H.firstMarginalDistribution n
  have hsnd (z : omegaModel Y) :
      (L.image Prod.snd).mass z =
        ∏ i : Fin (offsetCount Y), PaperParameter.poissonMass (mu Y) (z i) := by
    have heq : L.image Prod.snd =
        (H.law.image Prod.snd).image (modelVectorEquiv Y) := by
      apply DiscreteDistribution.ext_mass
      intro z
      simp only [L, DiscreteDistribution.image_composition_mass]
      rfl
    rw [heq, DiscreteDistribution.image_equiv_mass,
      DiscreteDistribution.image_snd_mass, H.second_marginal_distribution,
      C.poisson_marginal, window_mean_eq_mu]
    exact Fintype.prod_equiv (offsetEquiv Y).symm _ _ (fun _ => rfl)
  refine { law := L, sourceMarginal := ?_, modelMarginal := ?_, error := ?_ }
  · intro n
    rw [hfst, sieve_sample_eq_framework_sample]
    simp only [uniformMass, one_div]
  · apply DiscreteDistribution.ext_mass
    intro z
    exact hsnd z
  · have hE := H.discrepancy_equal
    have hsource :
        (∑' nz, if omegaActualCount Y nz.1 ≠ nz.2 then L.mass nz else 0) =
          H.law.eventMass (fun nz => f nz.1 ≠ nz.2) := by
      have hp (nz : ℕ × (↥(offsetField Y) → ℕ)) :
          omegaActualCount Y (e nz).1 ≠ (e nz).2 ↔ f nz.1 ≠ nz.2 := by
        change modelVectorEquiv Y (f nz.1) ≠ modelVectorEquiv Y nz.2 ↔ _
        exact (modelVectorEquiv Y).injective.ne_iff
      calc
        _ = L.eventMass (fun nz => omegaActualCount Y nz.1 ≠ nz.2) := by
          unfold DiscreteDistribution.eventMass
          apply tsum_congr
          intro nz
          by_cases he : omegaActualCount Y nz.1 = nz.2 <;> simp [he]
        _ = H.law.eventMass (fun nz =>
            omegaActualCount Y (e nz).1 ≠ (e nz).2) :=
          H.law.event_mass_image e _
        _ = H.law.eventMass (fun nz => f nz.1 ≠ nz.2) := by
          congr 1
          funext nz
          exact propext (hp nz)
    have hCerr : C.law.eventMass (fun vz => vz.1 ≠ vz.2) ≤
        4 / lambda Y ^ 4 := by
      convert C.error using 1
      unfold DiscreteDistribution.eventMass
      apply tsum_congr
      intro vz
      by_cases he : vz.1 = vz.2
      · simp [he]
      · have hp : ∃ t, vz.1 t ≠ vz.2 t := by
          simpa only [funext_iff, not_forall] using he
        simp only [if_pos he, if_pos hp]
    exact hsource.trans_le (hE.trans_le hCerr)

/-- At null-mass source integers one may change a deterministic remainder.
This is a support statement, not an independence statement. -/
theorem OmegaCoupling.mass_zero_outside {Y : ℝ}
    {s : Fin (frameworkModulus (D Y))} (C : OmegaCoupling Y s)
    {n : ℕ} (hn : n ∉ residueClassesSample (N Y) (frameworkModulus (D Y)) s)
    (z : omegaModel Y) : C.law.mass (n,z) = 0 := by
  have hle := (C.law.sum.summable.prod_factor n).le_tsum z
    (fun z' _ => C.law.nonneg (n,z'))
  rw [← DiscreteDistribution.image_fst_mass, C.sourceMarginal,
    uniformMass, if_neg hn] at hle
  exact le_antisymm hle (C.law.nonneg _)

/-- The original common source is encoded in one operation. -/
def omegaSourcesCode (Y : ℝ) : SourcesCode (OmegaSource Y) :=
  natSourcesCode (OmegaSource Y)

def omegaModelCode (Y : ℝ) : SourcesCode (omegaModel Y) :=
  natSourcesCode (omegaModel Y)

/-- Total extension on small scales. The displayed choice is used whenever
it exists; a harmless point law completes the definition elsewhere.
-/
def omegaSourceLaw (Y : ℝ) (s : Fin (frameworkModulus (D Y))) :
    DiscreteDistribution (OmegaSource Y) :=
  if h : Nonempty (OmegaCoupling Y s) then (Classical.choice h).law
  else (natDiracLaw 0).image (fun _ => (0, fun _ => 0))

def omegaMass (Y : ℝ) (s : Fin (frameworkModulus (D Y))) : ℕ → ℝ :=
  ((omegaSourcesCode Y).lawNat (omegaSourceLaw Y s)).mass

def omegaSource (Y : ℝ) (_s : Fin (frameworkModulus (D Y))) (q : ℕ) : ℕ :=
  ((omegaSourcesCode Y).decode q).1

def omegaZ (Y : ℝ) (s : Fin (frameworkModulus (D Y))) (q : ℕ) : ℕ :=
  (omegaModelCode Y).code (omegaActualCount Y (omegaSource Y s q))

def omegaZStar (Y : ℝ) (_s : Fin (frameworkModulus (D Y))) (q : ℕ) : ℕ :=
  (omegaModelCode Y).code ((omegaSourcesCode Y).decode q).2

theorem omega_mass_nonneg (Y : ℝ) (s : Fin (frameworkModulus (D Y))) :
    ∀ q, 0 ≤ omegaMass Y s q :=
  ((omegaSourcesCode Y).lawNat (omegaSourceLaw Y s)).nonneg

theorem omega_mass_has_sum (Y : ℝ) (s : Fin (frameworkModulus (D Y))) :
    HasSum (omegaMass Y s) 1 :=
  ((omegaSourcesCode Y).lawNat (omegaSourceLaw Y s)).sum

theorem omega_source_uniform (Y : ℝ) (s : Fin (frameworkModulus (D Y)))
    (h : Nonempty (OmegaCoupling Y s)) :
    imageMass (omegaMass Y s) (omegaSource Y s) =
      uniformMass (residueClassesSample (N Y) (frameworkModulus (D Y)) s) := by
  rw [show omegaSource Y s = fun q => Prod.fst ((omegaSourcesCode Y).decode q) from rfl]
  change imageMass ((omegaSourcesCode Y).lawNat (omegaSourceLaw Y s)).mass _ = _
  rw [SourcesCode.law_nat_image_mass]
  funext n
  change ((omegaSourceLaw Y s).image Prod.fst).mass n = _
  simpa only [omegaSourceLaw, dif_pos h] using (Classical.choice h).sourceMarginal n

/-- Every model observation sees the same unconditional Poisson product. -/
theorem omega_model_image (Y : ℝ) (s : Fin (frameworkModulus (D Y)))
    (h : Nonempty (OmegaCoupling Y s)) :
    imageMass (omegaMass Y s)
      (fun q => ((omegaSourcesCode Y).decode q).2) =
        (poissonReferenceProduct (I := Fin (offsetCount Y)) (mu Y) (mu_nonneg Y)).mass := by
  change imageMass ((omegaSourcesCode Y).lawNat (omegaSourceLaw Y s)).mass _ = _
  rw [SourcesCode.law_nat_image_mass]
  have hh : (omegaSourceLaw Y s).image Prod.snd =
      poissonReferenceProduct (I := Fin (offsetCount Y)) (mu Y) (mu_nonneg Y) := by
    simpa only [omegaSourceLaw, dif_pos h] using (Classical.choice h).modelMarginal
  exact congrArg DiscreteDistribution.mass hh

/-- The Section tail reserve is no larger than the already estimated reserve.
-/
theorem H0_le_x0 {Y : ℝ} (hlam : 0 ≤ lambda Y) :
    H0 Y ≤ LambertDigits.Arithmetic.Model.PaperParameter.x0 Y := by
  have hlog : (1 / 2 : ℝ) ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  apply Nat.ceil_mono
  change 4 * lambda Y / log 2 ≤ 16 * lambda Y
  apply (div_le_iff₀ (log_pos one_lt_two)).mpr
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 16 * lambda Y)
  nlinarith

theorem offset_field_subset {Y : ℝ} (hlam : 0 ≤ lambda Y) :
    offsetField Y ⊆ LambertDigits.Arithmetic.Model.PaperParameter.candidates Y := by
  apply Finset.range_mono
  unfold LambertDigits.Arithmetic.Model.PaperParameter.LPrime
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left (D Y) (Nat.add_le_add_right
      (Nat.add_le_add_left (H0_le_x0 hlam) (ell Y)) 1)) 1

/-- A prime larger than D is coprime to the literal L* modulus, including
its extra squarefree prime product. -/
theorem prime_coprime_framework_modulus {D p : ℕ} (hp : p.Prime) (hpD : D < p) :
    p.Coprime (frameworkModulus D) := by
  apply Nat.coprime_mul_iff_right.mpr
  constructor
  · have hprod : p.Coprime (∏ d ∈ Icc 1 D, d) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro d hd
      apply hp.coprime_iff_not_dvd.mpr
      intro hpd
      have hd' := mem_Icc.mp hd
      have hle := Nat.le_of_dvd hd'.1 hpd
      omega
    apply Nat.Coprime.of_dvd_right _ hprod
    apply LambertDigits.Arithmetic.Model.divisor_modulus_dvd
    intro d hd
    exact Finset.dvd_prod_of_mem (fun n : ℕ => n) hd
  · apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hqbound,hqprime⟩ := mem_filter.mp hq
    apply (Nat.coprime_primes hp hqprime).mpr
    have hqD : q ≤ D := by have := mem_range.mp hqbound; omega
    omega

theorem prime_window_larger_d :
    ∀ᶠ Y : ℝ in atTop, ∀ p ∈ primeWindowSet Y, D Y < p := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 16] with Y hlam hnu p hp
  have hD := LambertDigits.Arithmetic.Model.PaperParameter.D_le_quarter_lambda (by linarith) hnu
  have hp' := (mem_filter.mp hp).2.2
  have hpow : lambda Y ≤ lambda Y ^ 12 := by
    simpa only [pow_one] using pow_le_pow_right₀ hlam (by norm_num : (1:ℕ) ≤ 12)
  have hDr : (D Y : ℝ) < p := by linarith
  exact_mod_cast hDr

/-- All hypotheses of the uniform sieve are established on the actual
Section parameters, without identifying its strict window with the rounded one.
-/
theorem omega_sieve_parameter_eventually :
    ∀ᶠ Y : ℝ in atTop,
      (frameworkModulus (D Y) : ℝ) ≤ N Y ^ (1 / 8 : ℝ) ∧
      lambda Y ≤ 2 * log (log (N Y)) ∧
      ((offsetField Y).card : ℝ) ≤ lambda Y ^ 3 ∧
      (∀ t ∈ offsetField Y, ∀ u ∈ offsetField Y,
        |(t : ℝ) - u| < lambda Y ^ 12) ∧
      (∀ p ∈ primeWindowSet Y, p.Prime ∧ lambda Y ^ 12 < (p : ℝ) ∧
        (p : ℝ) ≤ N Y ^ ((lambda Y ^ 4)⁻¹) ∧ p.Coprime (frameworkModulus (D Y))) := by
  filter_upwards [framework_modulus_le_n_rpow (1/8) (by norm_num),
    LambertDigits.Arithmetic.Model.PaperParameter.eventually_lambda_le_two_log_log_N,
    LambertDigits.Arithmetic.Model.PaperParameter.eventually_candidates_bounds,
    LambertDigits.Arithmetic.Model.PaperParameter.eventually_candidates_diameter,
    lambda_tendsto.eventually_ge_atTop 0,
    prime_window_larger_d, eventually_gt_atTop (0:ℝ)] with Y hQ hlog hT hdiam hlam hP hY
  refine ⟨hQ,hlog,?_,?_,?_⟩
  · have hcard : ((offsetField Y).card : ℝ) ≤
        ((LambertDigits.Arithmetic.Model.PaperParameter.candidates Y).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (offset_field_subset hlam)
    exact hcard.trans hT.1
  · intro t ht u hu
    exact (LambertDigits.Arithmetic.Model.PaperParameter.candidates_distance_le Y
      (offset_field_subset hlam ht) (offset_field_subset hlam hu)).trans_lt hdiam
  · intro p hp
    obtain ⟨hprange,hpprime,hplow⟩ := mem_filter.mp hp
    have hpn : p ≤ ⌊N Y ^ ((lambda Y ^ 4)⁻¹)⌋₊ := by
      have := mem_range.mp hprange
      omega
    have hupper : (p : ℝ) ≤ N Y ^ ((lambda Y ^ 4)⁻¹) := by
      exact (by exact_mod_cast hpn : (p:ℝ) ≤ (⌊N Y ^ ((lambda Y ^ 4)⁻¹)⌋₊:ℝ)).trans
        (Nat.floor_le (Real.rpow_nonneg (LambertDigits.Arithmetic.Model.PaperParameter.N_pos hY).le _))
    exact ⟨hpprime,hplow,hupper,prime_coprime_framework_modulus hpprime (hP p hp)⟩

/-- The one common source is obtained from the proved sieve on all large real scales.
-/
theorem omega_coupling_eventually :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (frameworkModulus (D Y)), Nonempty (OmegaCoupling Y s) := by
  obtain ⟨N0,xi0,hN0,hxi0,hmodel⟩ :=
    LambertDigits.Sieve.model_lemma26_uniform_of_small_atoms LambertDigits.Sieve.small_atoms_uniform
  filter_upwards [N_tendsto.eventually_ge_atTop N0,
    N_tendsto.eventually_ge_atTop 4,
    lambda_tendsto.eventually_ge_atTop xi0,
    omega_sieve_parameter_eventually] with Y hN hN4 hlam hparam
  intro s
  obtain ⟨C⟩ := hmodel (N Y) (lambda Y) hN hlam hparam.2.1
    (frameworkModulus (D Y)) (framework_modulus_pos _) hparam.1
    (offsetField Y) (primeWindowSet Y) hparam.2.2.1 hparam.2.2.2.1 hparam.2.2.2.2 s
  have hS : (probe (N Y) (frameworkModulus (D Y)) s).Nonempty :=
    LambertDigits.Arithmetic.Model.initial_class_nonempty (framework_modulus_pos _)
      (LambertDigits.Arithmetic.Model.two_mul_modulus_le_of_eighth hN4 hparam.1)
  exact ⟨omegaCouplingFromCounters Y s hS C⟩

/-- Coding the full source and the two count vectors preserves the same global
coupling error, without a factor for the number of offsets. -/
theorem omega_coupling_error (Y : ℝ) (s : Fin (frameworkModulus (D Y)))
    (h : Nonempty (OmegaCoupling Y s)) :
    (∑' q, if omegaZ Y s q ≠ omegaZStar Y s q then omegaMass Y s q else 0) ≤
      4 / lambda Y ^ 4 := by
  have hh := congrFun ((omegaSourcesCode Y).law_nat_image_mass
    (omegaSourceLaw Y s) (fun nz => decide (omegaActualCount Y nz.1 ≠ nz.2))) true
  have he :
      (∑' q, if omegaActualCount Y ((omegaSourcesCode Y).decode q).1 ≠
          ((omegaSourcesCode Y).decode q).2 then omegaMass Y s q else 0) =
        ∑' nz, if omegaActualCount Y nz.1 ≠ nz.2
          then (omegaSourceLaw Y s).mass nz else 0 := by
    simpa only [imageMass, decide_eq_true_eq, omegaMass] using hh
  have hinj := (omegaModelCode Y).leftInverse.injective
  calc
    _ = ∑' q, if omegaActualCount Y ((omegaSourcesCode Y).decode q).1 ≠
          ((omegaSourcesCode Y).decode q).2 then omegaMass Y s q else 0 := by
      apply tsum_congr
      intro q
      simp only [omegaZ, omegaZStar, omegaSource, hinj.ne_iff]
    _ = _ := he
    _ ≤ _ := by
      simpa only [omegaSourceLaw, dif_pos h] using (Classical.choice h).error

theorem omega_coupling_error_eventually :
    ∀ᶠ Y : ℝ in atTop, ∀ s,
      (∑' q, if omegaZ Y s q ≠ omegaZStar Y s q then omegaMass Y s q else 0) ≤
        4 / lambda Y ^ 4 := by
  filter_upwards [omega_coupling_eventually] with Y h s
  exact omega_coupling_error Y s (h s)

/-- Outside the true progression the coded common source has zero mass. -/
theorem omega_mass_zero_outside {Y : ℝ} {s : Fin (frameworkModulus (D Y))}
    (h : Nonempty (OmegaCoupling Y s)) {q : ℕ}
    (hn : omegaSource Y s q ∉ residueClassesSample (N Y) (frameworkModulus (D Y)) s) :
    omegaMass Y s q = 0 := by
  unfold omegaMass SourcesCode.lawNat imageMass
  trans ∑' _nz : OmegaSource Y, (0 : ℝ)
  · apply tsum_congr
    intro nz
    by_cases he : (omegaSourcesCode Y).code nz = q
    · have hd : (omegaSourcesCode Y).decode q = nz := by
        rw [← he, (omegaSourcesCode Y).leftInverse nz]
      have hn' : nz.1 ∉ residueClassesSample (N Y) (frameworkModulus (D Y)) s := by
        simpa only [omegaSource, hd] using hn
      simp only [if_pos he, omegaSourceLaw, dif_pos h]
      exact (Classical.choice h).mass_zero_outside hn' nz.2
    · simp only [if_neg he]
  · exact tsum_zero

/-- A positive-mass observation always has the actual arithmetic source. -/
theorem omega_source_mem_of_mass {Y : ℝ} {s : Fin (frameworkModulus (D Y))}
    (h : Nonempty (OmegaCoupling Y s)) {q : ℕ} (hq : omegaMass Y s q ≠ 0) :
    omegaSource Y s q ∈ residueClassesSample (N Y) (frameworkModulus (D Y)) s := by
  by_contra hn
  exact hq (omega_mass_zero_outside h hn)

#print axioms omegaCouplingFromCounters
#print axioms omega_source_uniform
#print axioms omega_model_image
#print axioms omega_sieve_parameter_eventually
#print axioms omega_coupling_eventually
#print axioms omega_coupling_error_eventually
#print axioms omega_mass_zero_outside

end LambertDigits.Examples.Poisson
