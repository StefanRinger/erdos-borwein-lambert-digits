import LambertDigits.Arithmetic.Model.ModelProductCoupling
import LambertDigits.Arithmetic.Model.PoissonAtom

/-! # The complete weighted count law and its genuine atom bound

conditioning on all but one positive-weight
class preserves its Poisson atom bound. No replacement by a scalar
Poisson law is made.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law.WeightedCount
variable {ι : Type} [Fintype ι]
set_option backward.isDefEq.respectTransparency false

/-- The literal weighted sum of every class count. -/
def count (w : ι → ℕ) (x : ι → ℕ) : ℕ := ∑ i, w i * x i

/-- Its actual law, as an image of the independent full class vector. -/
def law (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    DiscreteDistribution ℕ :=
  (productLaw (fun i => poissonDistribution (μ i) (hμ i))).image (count w)

/-- A positive integer dilation cannot increase any atom. -/
theorem dilation_atom_le (p : DiscreteDistribution ℕ) {w : ℕ} (hw : 0 < w)
    {a : ℝ} (ha : ∀ n, p.mass n ≤ a) (y : ℕ) :
    (p.image (fun n => w * n)).mass y ≤ a := by
  by_cases hy : ∃ n, w * n = y
  · obtain ⟨n, hn⟩ := hy
    rw [image_mass, tsum_eq_single n]
    · simpa only [hn, if_true] using ha n
    · intro m hmn
      have hm : w * m ≠ y := by
        intro heq
        exact hmn (Nat.eq_of_mul_eq_mul_left hw (heq.trans hn.symm))
      simp only [hm, if_false]
  · have hh (n : ℕ) : w * n ≠ y := fun hn => hy ⟨n, hn⟩
    rw [image_mass]
    simp only [hh, if_false, tsum_zero]
    exact (p.nonneg 0).trans (ha 0)

/-- Splitting one coordinate retains the exact independent product. -/
theorem product_split (p : ι → DiscreteDistribution ℕ) (i : ι) :
    (productLaw p).image (Equiv.funSplitAt i ℕ) =
      (p i).product (productLaw (fun j : {j // j ≠ i} => p j)) := by
  classical
  apply ext_mass
  intro z
  rw [image_equiv_mass]
  change (∏ j, (p j).mass ((Equiv.funSplitAt i ℕ).symm z j)) =
    (p i).mass z.1 * ∏ j : {j // j ≠ i}, (p j).mass (z.2 j)
  rw [Fintype.prod_eq_mul_prod_compl i]
  simp only [Equiv.funSplitAt_symm_apply, dif_pos rfl]
  congr 1
  rw [Finset.prod_subtype (p := fun j => j ≠ i) ({i}ᶜ : Finset ι) (by intro j; simp)]
  apply prod_congr rfl
  intro j _
  simp only [Equiv.funSplitAt_symm_apply, dif_neg j.property]

/-- Exact decomposition into a dilated pivot and an independent remainder. -/
theorem weighted_image_split (p : ι → DiscreteDistribution ℕ) (w : ι → ℕ) (i : ι) :
    (productLaw p).image (count w) =
      (((p i).image (fun n => w i * n)).product
        ((productLaw (fun j : {j // j ≠ i} => p j)).image
          (count (fun j : {j // j ≠ i} => w j)))).image
        (fun z : ℕ × ℕ => z.1 + z.2) := by
  classical
  rw [← product_image_components, image_composition, ← product_split p i,
    image_composition]
  congr 1
  funext x
  change (∑ j, w j * x j) = w i * x i + ∑ j : {j // j ≠ i}, w j * x j
  rw [Fintype.sum_eq_add_sum_compl i,
    Finset.sum_subtype (p := fun j => j ≠ i) ({i}ᶜ : Finset ι) (by intro j; simp)]

/-- An arbitrary positive-weight class controls atoms of the full count. -/
theorem atom_le (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (i : ι) (hw : 0 < w i) {a : ℝ}
    (ha : ∀ n, PaperParameter.poissonMass (μ i) n ≤ a) (y : ℕ) :
    (law w μ hμ).mass y ≤ a := by
  unfold law
  rw [weighted_image_split _ w i]
  apply additions_image_atom_le
  exact dilation_atom_le _ hw ha

/-- The usual Poisson atom estimate survives all other prime classes. -/
theorem atom_le_two_div_sqrt (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (i : ι) (hw : 0 < w i) (hi : 2 ≤ μ i) (y : ℕ) :
    (law w μ hμ).mass y ≤ 2 / Real.sqrt (μ i) :=
  atom_le w μ hμ i hw (poisson_mass_le_two_div_sqrt hi) y

#print axioms weighted_image_split
#print axioms atom_le_two_div_sqrt
end LambertDigits.NumberFields.Binary.Law.WeightedCount
