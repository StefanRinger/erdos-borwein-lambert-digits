import LambertDigits.Arithmetic.Model.ModelPoissonOnePrime
import LambertDigits.Arithmetic.Model.ModelPoissonSum
import LambertDigits.Arithmetic.Model.ModelPrimeSquareSum

/-! # The independent residue class model of an entire prime window

An actual uniform residue class is
drawn for each prime. Its hit vector has the established categorical
law. The independent product of these vector laws is summed and
compared with the full independent Poisson vector.

This theorem does not identify the arithmetic law on an interval
with the independent residue class model. Precisely that preceding
sieve comparison is supplied separately by the model lemma.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelWindow
open DiscreteDistribution ModelOnePrime

set_option backward.isDefEq.respectTransparency false

variable {J I : Type} [Fintype J] [Fintype I]

/-- The actual pushforward of independent uniform prime residue classes,
after summing indicator vectors over the entire finite window. -/
def residueClassesWindowLaw (modul : J → ℕ) (hmodul : ∀ j, 0 < modul j)
    (site : ∀ j, I → Fin (modul j)) : DiscreteDistribution (I → ℕ) :=
  (productLaw (fun j =>
    (uniformResidueClass (modul j) (hmodul j)).image (residueClassesIndicator (site j)))).image
      (fun z : J → I → ℕ => fun i => ∑ j, z j i)

def windowMean (modul : J → ℕ) : ℝ := ∑ j, (modul j : ℝ)⁻¹

theorem window_mean_nonneg (modul : J → ℕ) : 0 ≤ windowMean modul := by
  unfold windowMean
  positivity

def windowPoissonLaw (modul : J → ℕ) : DiscreteDistribution (I → ℕ) :=
  finiteProduct (fun _i : I => poissonDistribution
    (windowMean modul) (window_mean_nonneg modul))

/-- Tensorization and the subsequent pushforward together cost only the
sum of the individual prime errors. No shift count factor is added. -/
theorem residue_classes_window_total_variation_le (modul : J → ℕ)
    (hmodul : ∀ j, 0 < modul j) (site : ∀ j, I → Fin (modul j))
    (hinj : ∀ j, Function.Injective (site j)) :
    (residueClassesWindowLaw modul hmodul site).totalvariation
      (windowPoissonLaw (I := I) modul) ≤
        ∑ j, (Fintype.card I : ℝ) ^ 2 / (modul j : ℝ) ^ 2 := by
  let p : J → DiscreteDistribution (I → ℕ) := fun j =>
    (uniformResidueClass (modul j) (hmodul j)).image (residueClassesIndicator (site j))
  let q : J → DiscreteDistribution (I → ℕ) := fun j =>
    poissonLaw (I := I) (modul j : ℝ)⁻¹ (inv_nonneg.mpr (Nat.cast_nonneg _))
  let f : (J → I → ℕ) → (I → ℕ) := fun z i => ∑ j, z j i
  have hq : (productLaw q).image f = windowPoissonLaw (I := I) modul := by
    exact ModelPoisson.poisson_prime_sums (fun j => (modul j : ℝ)⁻¹)
      (fun j => inv_nonneg.mpr (Nat.cast_nonneg _))
  change ((productLaw p).image f).totalvariation _ ≤ _
  rw [← hq]
  calc
    _ ≤ (productLaw p).totalvariation (productLaw q) :=
      total_variation_image_le _ _ f
    _ ≤ ∑ j, (p j).totalvariation (q j) := total_variation_product_law_le p q
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      exact residue_classes_total_variation_le (hmodul j) (site j) (hinj j)

/-- The comparison may alternatively be passed on as a concrete coupling
of the full count vector. -/
theorem residue_classes_window_coupling (modul : J → ℕ)
    (hmodul : ∀ j, 0 < modul j) (site : ∀ j, I → Fin (modul j))
    (hinj : ∀ j, Function.Injective (site j)) :
    ∃ C : DiscreteDistribution ((I → ℕ) × (I → ℕ)),
      C.image Prod.fst = residueClassesWindowLaw modul hmodul site ∧
      C.image Prod.snd = windowPoissonLaw (I := I) modul ∧
      C.eventMass (fun ab => ab.1 ≠ ab.2) ≤
        ∑ j, (Fintype.card I : ℝ) ^ 2 / (modul j : ℝ) ^ 2 :=
  coupling_exists_of_total_variation_le _ _
    (residue_classes_window_total_variation_le modul hmodul site hinj)

/-- The real appendix error for an arbitrary finite prime window above
xi^12. Only the lower window endpoint is required. -/
theorem residue_classes_window_total_variation_xi (P : Finset ℕ) {xi : ℝ}
    (hxi : 2 ≤ xi) (hR : (Fintype.card I : ℝ) ≤ xi ^ 3)
    (hP : ∀ p ∈ P, xi ^ 12 < (p : ℝ))
    (hpos : ∀ p : ↥P, 0 < p.val) (site : ∀ p : ↥P, I → Fin p.val)
    (hinj : ∀ p : ↥P, Function.Injective (site p)) :
    (residueClassesWindowLaw (fun p : ↥P => p.val) hpos site).totalvariation
      (windowPoissonLaw (I := I) (fun p : ↥P => p.val)) ≤
        2 * xi ^ 6 / (xi ^ 12 - 1) := by
  apply (residue_classes_window_total_variation_le _ hpos site hinj).trans
  have h := prime_comparison_square_sum_xi_paper P (Fintype.card I) hxi hR hP
  change (∑ p : ↥P, (Fintype.card I : ℝ) ^ 2 / (p.val : ℝ) ^ 2) ≤ _
  exact (Finset.sum_coe_sort P
    (fun p : ℕ => (Fintype.card I : ℝ) ^ 2 / (p : ℝ) ^ 2)).le.trans h

#print axioms residue_classes_window_total_variation_le
#print axioms residue_classes_window_coupling
#print axioms residue_classes_window_total_variation_xi

end LambertDigits.Arithmetic.Model.ModelWindow
