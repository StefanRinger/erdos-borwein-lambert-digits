import LambertDigits.Arithmetic.Model.ModelProductLaw
import LambertDigits.Arithmetic.Model.ModelMaximalCoupling

/-!
# The exact single-prime approximation by independent Poisson variables

The categorical residue class law on
a finite coordinate type has mass 1−Rμ at zero and mass μ at each
unit vector. For Rμ≤1, its total variation from the product of R
Poisson(μ) laws is exactly Rμ(1−exp(−Rμ)), hence at most (Rμ)².
Taking μ=1/p gives the literal appendix bound R²/p².

The empty coordinate type and μ=0 are included. Neither the prime
model nor a reading field core contract is assumed here.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelOnePrime

set_option backward.isDefEq.respectTransparency false

variable {I : Type}

/-- An individual offset is hit by the selected residue class. -/
def unit (i : I) : I → ℕ := fun j => if j = i then 1 else 0

theorem unit_ne_zero (i : I) : unit i ≠ (0 : I → ℕ) := by
  intro h
  have hi := congrFun h i
  simp [unit] at hi

theorem unit_inj {i j : I} : unit i = unit j ↔ i = j := by
  constructor
  · intro h
    by_contra hij
    have hi := congrFun h i
    simp [unit, hij] at hi
  · rintro rfl
    rfl

variable [Fintype I]

def categoricalMass (μ : ℝ) (v : I → ℕ) : ℝ :=
  (if v = 0 then 1 - (Fintype.card I : ℝ) * μ else 0) +
    ∑ i : I, if v = unit i then μ else 0

theorem unit_sum_has_sum (c : ℝ) :
    HasSum (fun v : I → ℕ => ∑ i : I, if v = unit i then c else 0)
      ((Fintype.card I : ℝ) * c) := by
  have h : HasSum (fun v : I → ℕ => ∑ i : I, if v = unit i then c else 0)
      (∑ _i : I, c) :=
    hasSum_sum (fun i _ => hasSum_ite_eq (unit i) c)
  simpa only [sum_const, card_univ, nsmul_eq_mul] using h

theorem unit_sum_zero (c : ℝ) :
    (∑ i : I, if (0 : I → ℕ) = unit i then c else 0) = 0 := by
  apply sum_eq_zero
  intro i _
  exact if_neg (Ne.symm (unit_ne_zero i))

theorem unit_sum_unit (c : ℝ) (i : I) :
    (∑ j : I, if unit i = unit j then c else 0) = c := by
  simp only [unit_inj]
  simp

theorem categorical_mass_zero (μ : ℝ) :
    categoricalMass μ (0 : I → ℕ) = 1 - (Fintype.card I : ℝ) * μ := by
  simp [categoricalMass, unit_sum_zero]

theorem categorical_mass_unit (μ : ℝ) (i : I) :
    categoricalMass μ (unit i) = μ := by
  simp [categoricalMass, unit_ne_zero, unit_sum_unit]

theorem categorical_mass_otherwise (μ : ℝ) (v : I → ℕ) (hv : v ≠ 0)
    (he : ∀ i : I, v ≠ unit i) : categoricalMass μ v = 0 := by
  simp [categoricalMass, hv, he]

theorem categorical_mass_nonneg {μ : ℝ} (hμ : 0 ≤ μ)
    (hR : (Fintype.card I : ℝ) * μ ≤ 1) (v : I → ℕ) :
    0 ≤ categoricalMass μ v := by
  unfold categoricalMass
  apply add_nonneg
  · split_ifs
    · linarith
    · exact le_rfl
  · apply sum_nonneg
    intro i _
    split_ifs <;> positivity

theorem categorical_mass_has_sum (μ : ℝ) : HasSum (categoricalMass (I := I) μ) 1 := by
  have h := (hasSum_ite_eq (0 : I → ℕ) (1 - (Fintype.card I : ℝ) * μ)).add
    (unit_sum_has_sum (I := I) μ)
  have heq : 1 - (Fintype.card I : ℝ) * μ + (Fintype.card I : ℝ) * μ = 1 := by ring
  rw [heq] at h
  exact h

/-- The normalized residue class indicator law. -/
def categoricalLaw (μ : ℝ) (hμ : 0 ≤ μ)
    (hR : (Fintype.card I : ℝ) * μ ≤ 1) : DiscreteDistribution (I → ℕ) where
  mass := categoricalMass μ
  nonneg := categorical_mass_nonneg hμ hR
  sum := categorical_mass_has_sum μ

/-- The actual independent product of the single-prime Poisson laws. -/
def poissonLaw (μ : ℝ) (hμ : 0 ≤ μ) : DiscreteDistribution (I → ℕ) :=
  DiscreteDistribution.finiteProduct (fun _ : I => poissonDistribution μ hμ)

theorem prod_exp (μ : ℝ) :
    (∏ _i : I, Real.exp (-μ)) = Real.exp (-((Fintype.card I : ℝ) * μ)) := by
  rw [prod_const, card_univ, ← Real.exp_nat_mul]
  congr 1
  ring

theorem poisson_law_zero (μ : ℝ) (hμ : 0 ≤ μ) :
    (poissonLaw (I := I) μ hμ).mass 0 =
      Real.exp (-((Fintype.card I : ℝ) * μ)) := by
  change (∏ i : I, PaperParameter.poissonMass μ ((0 : I → ℕ) i)) = _
  simp only [Pi.zero_apply, PaperParameter.poissonMass, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  exact prod_exp μ

theorem poisson_law_unit (μ : ℝ) (hμ : 0 ≤ μ) (i : I) :
    (poissonLaw μ hμ).mass (unit i) =
      μ * Real.exp (-((Fintype.card I : ℝ) * μ)) := by
  change (∏ j : I, PaperParameter.poissonMass μ (unit i j)) = _
  have hterm (j : I) : PaperParameter.poissonMass μ (unit i j) =
      Real.exp (-μ) * (if j = i then μ else 1) := by
    by_cases hj : j = i <;> simp [unit, hj, PaperParameter.poissonMass]
  simp_rw [hterm]
  rw [prod_mul_distrib, prod_exp]
  simp [mul_comm]

theorem exp_neg_total_le_one {μ : ℝ} (hμ : 0 ≤ μ) :
    Real.exp (-((Fintype.card I : ℝ) * μ)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hμ))

theorem poisson_law_unit_le {μ : ℝ} (hμ : 0 ≤ μ) (i : I) :
    (poissonLaw μ hμ).mass (unit i) ≤ μ := by
  rw [poisson_law_unit]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (exp_neg_total_le_one (I := I) hμ) hμ

theorem categorical_zero_le_poisson (μ : ℝ) (hμ : 0 ≤ μ)
    (hR : (Fintype.card I : ℝ) * μ ≤ 1) :
    (categoricalLaw μ hμ hR).mass 0 ≤ (poissonLaw (I := I) μ hμ).mass 0 := by
  change categoricalMass μ (0 : I → ℕ) ≤ _
  rw [categorical_mass_zero, poisson_law_zero]
  have h := Real.add_one_le_exp (-((Fintype.card I : ℝ) * μ))
  linarith

private theorem negative_difference_zero_of_ge {A : Type}
    (p q : DiscreteDistribution A) (a : A) (hpq : q.mass a ≤ p.mass a) :
    DiscreteDistribution.negativeDifference p q a = 0 := by
  unfold DiscreteDistribution.negativeDifference
  split_ifs with h
  · linarith
  · rfl

/-- The negative part of Poisson minus categorical is supported exactly
    on the unit vectors. All zero-hit and multiple-hit cases are accounted for. -/
theorem negative_difference_eq_unit_sum (μ : ℝ) (hμ : 0 ≤ μ)
    (hR : (Fintype.card I : ℝ) * μ ≤ 1) (v : I → ℕ) :
    DiscreteDistribution.negativeDifference (poissonLaw μ hμ)
      (categoricalLaw μ hμ hR) v =
        ∑ i : I, if v = unit i then
          μ * (1 - Real.exp (-((Fintype.card I : ℝ) * μ))) else 0 := by
  by_cases hv : v = 0
  · subst v
    rw [unit_sum_zero]
    exact negative_difference_zero_of_ge _ _ _ (categorical_zero_le_poisson μ hμ hR)
  · by_cases he : ∃ i : I, v = unit i
    · obtain ⟨i, rfl⟩ := he
      rw [unit_sum_unit]
      have hle : (poissonLaw μ hμ).mass (unit i) ≤
          (categoricalLaw μ hμ hR).mass (unit i) := by
        change _ ≤ categoricalMass μ (unit i)
        rw [categorical_mass_unit]
        exact poisson_law_unit_le hμ i
      unfold DiscreteDistribution.negativeDifference
      rw [if_pos hle, poisson_law_unit]
      change categoricalMass μ (unit i) - _ = _
      rw [categorical_mass_unit]
      ring
    · have hnone : ∀ i : I, v ≠ unit i := by simpa only [not_exists] using he
      have hcat : (categoricalLaw μ hμ hR).mass v = 0 :=
        categorical_mass_otherwise μ v hv hnone
      rw [negative_difference_zero_of_ge _ _ _ (by rw [hcat]; exact (poissonLaw μ hμ).nonneg v)]
      symm
      apply sum_eq_zero
      intro i _
      exact if_neg (hnone i)

/-- The exact total variation of the two actual normalized vector laws. -/
theorem total_variation_exact (μ : ℝ) (hμ : 0 ≤ μ)
    (hR : (Fintype.card I : ℝ) * μ ≤ 1) :
    (categoricalLaw μ hμ hR).totalvariation (poissonLaw (I := I) μ hμ) =
      ((Fintype.card I : ℝ) * μ) *
        (1 - Real.exp (-((Fintype.card I : ℝ) * μ))) := by
  rw [DiscreteDistribution.totalvariation_symm,
    DiscreteDistribution.total_variation_eq_negative_sum]
  simp_rw [negative_difference_eq_unit_sum]
  rw [(unit_sum_has_sum (I := I)
    (μ * (1 - Real.exp (-((Fintype.card I : ℝ) * μ))))).tsum_eq]
  ring

/-- The purely scalar deduction needs no model argument. -/
theorem scalar_poisson_deviation_le {r : ℝ} (hr : 0 ≤ r) :
    r * (1 - Real.exp (-r)) ≤ r ^ 2 := by
  have h := Real.add_one_le_exp (-r)
  have hdiff : 1 - Real.exp (-r) ≤ r := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hdiff hr]

theorem total_variation_le_square (μ : ℝ) (hμ : 0 ≤ μ)
    (hR : (Fintype.card I : ℝ) * μ ≤ 1) :
    (categoricalLaw μ hμ hR).totalvariation (poissonLaw (I := I) μ hμ) ≤
      ((Fintype.card I : ℝ) * μ) ^ 2 := by
  rw [total_variation_exact]
  exact scalar_poisson_deviation_le (mul_nonneg (Nat.cast_nonneg _) hμ)

/-- The literal single-prime identity from the appendix; p need only be positive here. -/
theorem one_prime_total_variation_exact (p : ℝ) (hp : 0 < p)
    (hR : (Fintype.card I : ℝ) / p ≤ 1) :
    (categoricalLaw p⁻¹ (inv_nonneg.mpr hp.le) (by simpa only [div_eq_mul_inv] using hR)).totalvariation
      (poissonLaw (I := I) p⁻¹ (inv_nonneg.mpr hp.le)) =
        ((Fintype.card I : ℝ) / p) * (1 - Real.exp (-((Fintype.card I : ℝ) / p))) := by
  simpa only [div_eq_mul_inv] using
    total_variation_exact (I := I) p⁻¹ (inv_nonneg.mpr hp.le)
      (by simpa only [div_eq_mul_inv] using hR)

theorem one_prime_total_variation_le (p : ℝ) (hp : 0 < p)
    (hR : (Fintype.card I : ℝ) / p ≤ 1) :
    (categoricalLaw p⁻¹ (inv_nonneg.mpr hp.le) (by simpa only [div_eq_mul_inv] using hR)).totalvariation
      (poissonLaw (I := I) p⁻¹ (inv_nonneg.mpr hp.le)) ≤
        (Fintype.card I : ℝ) ^ 2 / p ^ 2 := by
  rw [one_prime_total_variation_exact p hp hR]
  simpa only [div_pow] using scalar_poisson_deviation_le
    (div_nonneg (Nat.cast_nonneg (Fintype.card I)) hp.le)

/-- The single-prime comparison has a concrete coupling with the stated
    error, already on the full natural vector space. -/
theorem one_prime_coupling_exists (p : ℝ) (hp : 0 < p)
    (hR : (Fintype.card I : ℝ) / p ≤ 1) :
    ∃ C : DiscreteDistribution ((I → ℕ) × (I → ℕ)),
      C.image Prod.fst =
        categoricalLaw p⁻¹ (inv_nonneg.mpr hp.le) (by simpa only [div_eq_mul_inv] using hR) ∧
      C.image Prod.snd = poissonLaw (I := I) p⁻¹ (inv_nonneg.mpr hp.le) ∧
      C.eventMass (fun ab => ab.1 ≠ ab.2) ≤ (Fintype.card I : ℝ) ^ 2 / p ^ 2 :=
  DiscreteDistribution.coupling_exists_of_total_variation_le _ _
    (one_prime_total_variation_le p hp hR)

/-- The actual hit vector of a residue class for pairwise distinct offset
    residues. No prime number theory is needed for this finite identity. -/
def residueClassesIndicator {p : ℕ} (site : I → Fin p) (r : Fin p) : I → ℕ :=
  fun i => if site i = r then 1 else 0

theorem residue_classes_indicator_test {p : ℕ} (site : I → Fin p)
    (hinj : Function.Injective site) (f : (I → ℕ) → ℝ) (r : Fin p) :
    f (residueClassesIndicator site r) =
      f 0 + ∑ i : I, if site i = r then f (unit i) - f 0 else 0 := by
  by_cases hr : ∃ i : I, site i = r
  · obtain ⟨i, hi⟩ := hr
    subst r
    have hv : residueClassesIndicator site (site i) = unit i := by
      funext j
      simp [residueClassesIndicator, unit, hinj.eq_iff]
    have hs : (∑ j : I, if site j = site i then f (unit j) - f 0 else 0) =
        f (unit i) - f 0 := by simp [hinj.eq_iff]
    rw [hv, hs]
    ring
  · have hnone : ∀ i : I, site i ≠ r := by simpa only [not_exists] using hr
    have hv : residueClassesIndicator site r = 0 := by
      funext i
      simp [residueClassesIndicator, hnone]
    simp [hv, hnone]

/-- The exact average over all p residue classes. -/
theorem residue_classes_indicator_test_sum {p : ℕ} (site : I → Fin p)
    (hinj : Function.Injective site) (f : (I → ℕ) → ℝ) :
    (∑ r : Fin p, f (residueClassesIndicator site r)) =
      ((p : ℝ) - Fintype.card I) * f 0 + ∑ i : I, f (unit i) := by
  calc
    _ = ∑ r : Fin p, (f 0 + ∑ i : I,
        if site i = r then f (unit i) - f 0 else 0) := by
      apply sum_congr rfl
      intro r _
      exact residue_classes_indicator_test site hinj f r
    _ = (p : ℝ) * f 0 + ∑ i : I, (f (unit i) - f 0) := by
      rw [sum_add_distrib, sum_comm]
      simp
    _ = _ := by
      rw [sum_sub_distrib]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      ring

def uniformResidueClass (p : ℕ) (hp : 0 < p) : DiscreteDistribution (Fin p) where
  mass := fun _ => (p : ℝ)⁻¹
  nonneg := fun _ => inv_nonneg.mpr (Nat.cast_nonneg p)
  sum := by
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    simpa [hpR] using hasSum_fintype (fun _ : Fin p => (p : ℝ)⁻¹)

theorem residue_classes_intensity_le_one {p : ℕ} (hp : 0 < p)
    (site : I → Fin p) (hinj : Function.Injective site) :
    (Fintype.card I : ℝ) / p ≤ 1 := by
  have hc : Fintype.card I ≤ p := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective site hinj
  have hcR : (Fintype.card I : ℝ) ≤ p := by exact_mod_cast hc
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  exact (div_le_one hpR).mpr hcR

theorem categorical_mass_eq_test (μ : ℝ) (v : I → ℕ) :
    categoricalMass μ v =
      (1 - (Fintype.card I : ℝ) * μ) * (if (0 : I → ℕ) = v then 1 else 0) +
        ∑ i : I, μ * (if unit i = v then 1 else 0) := by
  unfold categoricalMass
  congr 1
  · by_cases h : v = 0 <;> simp [h, eq_comm]
  · apply sum_congr rfl
    intro i _
    by_cases h : v = unit i <;> simp [h, eq_comm]

/-- The categorical law is exactly the pushforward of the uniform residue
    class; initial mass 1−R/p and unit masses are not merely postulated. -/
theorem uniform_residue_class_indicator_image {p : ℕ} (hp : 0 < p)
    (site : I → Fin p) (hinj : Function.Injective site) :
    (uniformResidueClass p hp).image (residueClassesIndicator site) =
      categoricalLaw (p : ℝ)⁻¹ (inv_nonneg.mpr (Nat.cast_nonneg p))
        (by simpa only [div_eq_mul_inv] using residue_classes_intensity_le_one hp site hinj) := by
  apply DiscreteDistribution.ext_mass
  intro v
  rw [DiscreteDistribution.image_mass, tsum_fintype]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  change _ = categoricalMass (p : ℝ)⁻¹ v
  calc
    _ = (∑ r : Fin p, if residueClassesIndicator site r = v then (1 : ℝ) else 0) / p := by
      rw [sum_div]
      apply sum_congr rfl
      intro r _
      by_cases h : residueClassesIndicator site r = v
      · simp only [if_pos h, uniformResidueClass, one_div]
      · simp only [if_neg h, zero_div]
    _ = (((p : ℝ) - Fintype.card I) * (if (0 : I → ℕ) = v then 1 else 0) +
        ∑ i : I, if unit i = v then 1 else 0) / p := by
      exact congrArg (fun x : ℝ => x / p)
        (residue_classes_indicator_test_sum site hinj (fun z => if z = v then 1 else 0))
    _ = _ := by
      rw [categorical_mass_eq_test, ← mul_sum]
      field_simp [hpR]

/-- The literal exact single-prime approximation for the actual residue
    class indicator vector under a uniform residue class. -/
theorem residue_classes_total_variation_exact {p : ℕ} (hp : 0 < p)
    (site : I → Fin p) (hinj : Function.Injective site) :
    ((uniformResidueClass p hp).image (residueClassesIndicator site)).totalvariation
      (poissonLaw (I := I) (p : ℝ)⁻¹ (inv_nonneg.mpr (Nat.cast_nonneg p))) =
        ((Fintype.card I : ℝ) / p) * (1 - Real.exp (-((Fintype.card I : ℝ) / p))) := by
  rw [uniform_residue_class_indicator_image hp site hinj]
  exact one_prime_total_variation_exact (p : ℝ) (by exact_mod_cast hp)
    (residue_classes_intensity_le_one hp site hinj)

theorem residue_classes_total_variation_le {p : ℕ} (hp : 0 < p)
    (site : I → Fin p) (hinj : Function.Injective site) :
    ((uniformResidueClass p hp).image (residueClassesIndicator site)).totalvariation
      (poissonLaw (I := I) (p : ℝ)⁻¹ (inv_nonneg.mpr (Nat.cast_nonneg p))) ≤
        (Fintype.card I : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
  rw [uniform_residue_class_indicator_image hp site hinj]
  exact one_prime_total_variation_le (p : ℝ) (by exact_mod_cast hp)
    (residue_classes_intensity_le_one hp site hinj)

theorem residue_classes_coupling_exists {p : ℕ} (hp : 0 < p)
    (site : I → Fin p) (hinj : Function.Injective site) :
    ∃ C : DiscreteDistribution ((I → ℕ) × (I → ℕ)),
      C.image Prod.fst = (uniformResidueClass p hp).image (residueClassesIndicator site) ∧
      C.image Prod.snd =
        poissonLaw (I := I) (p : ℝ)⁻¹ (inv_nonneg.mpr (Nat.cast_nonneg p)) ∧
      C.eventMass (fun ab => ab.1 ≠ ab.2) ≤
        (Fintype.card I : ℝ) ^ 2 / (p : ℝ) ^ 2 :=
  DiscreteDistribution.coupling_exists_of_total_variation_le _ _
    (residue_classes_total_variation_le hp site hinj)

#print axioms categorical_mass_has_sum
#print axioms poisson_law_unit
#print axioms total_variation_exact
#print axioms one_prime_total_variation_exact
#print axioms one_prime_total_variation_le
#print axioms one_prime_coupling_exists
#print axioms uniform_residue_class_indicator_image
#print axioms residue_classes_total_variation_le
#print axioms residue_classes_coupling_exists

end LambertDigits.Arithmetic.Model.ModelOnePrime
