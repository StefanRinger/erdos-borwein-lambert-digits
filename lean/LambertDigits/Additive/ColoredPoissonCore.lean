import LambertDigits.Arithmetic.Model.ModelProductCoupling
import LambertDigits.Arithmetic.Model.ModelConnection

/-! # Finite product laws for the weighted colour sum

All statements concern actual image distributions.  Splitting a finite
product at one colour proves the atom bound without a lattice-span
assumption and without introducing an independent arithmetic remainder.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution
open scoped Classical BigOperators

namespace LambertDigits.Additive

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), an injective
recoding preserves a uniform upper bound for the atoms. -/
theorem injectiveImageAtomLe (p : DiscreteDistribution ℕ) (f : ℕ → ℕ)
    (hf : Function.Injective f) {a : ℝ} (ha : ∀ n, p.mass n ≤ a) (y : ℕ) :
    (p.image f).mass y ≤ a := by
  rw [image_mass]
  by_cases hy : ∃ n, f n = y
  · obtain ⟨n, hn⟩ := hy
    rw [tsum_eq_single n]
    · simpa only [hn, if_true] using ha n
    · intro m hmn
      have hm : f m ≠ y := fun h => hmn (hf (h.trans hn.symm))
      simp only [hm, if_false]
  · calc
      _ = ∑' _n : ℕ, (0 : ℝ) := tsum_congr (fun n => if_neg (fun hn => hy ⟨n, hn⟩))
      _ = 0 := tsum_zero
      _ ≤ a := (p.nonneg 0).trans (ha 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the complete
independent colour vector splits into one chosen colour and all others. -/
theorem productLawSplitAt {I : Type} [Fintype I] (p : I → DiscreteDistribution ℕ)
    (i : I) :
    (productLaw p).image (Equiv.funSplitAt i ℕ) =
      (p i).product (productLaw (fun j : {j : I // j ≠ i} => p j)) := by
  apply ext_mass
  rintro ⟨n, z⟩
  rw [image_equiv_mass]
  change (∏ j, (p j).mass ((Equiv.funSplitAt i ℕ).symm (n, z) j)) =
    (p i).mass n * ∏ j : {j : I // j ≠ i}, (p j).mass (z j)
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [Equiv.funSplitAt, Equiv.piSplitAt, Equiv.coe_fn_symm_mk, dite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [j.property, dite_false]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the weighted
sum factors as the chosen injective colour contribution plus the sum of
the remaining independent colours. -/
theorem weightedProductImage {I : Type} [Fintype I]
    (p : I → DiscreteDistribution ℕ) (weight : I → ℕ) (i : I) :
    (productLaw p).image (fun z => ∑ j, weight j * z j) =
      (((p i).image (fun n => weight i * n)).product
        ((productLaw (fun j : {j : I // j ≠ i} => p j)).image
          (fun z => ∑ j : {j : I // j ≠ i}, weight j * z j))).image
        (fun pair => pair.1 + pair.2) := by
  let e := Equiv.funSplitAt i ℕ
  let rest := fun z : {j : I // j ≠ i} → ℕ =>
    ∑ j : {j : I // j ≠ i}, weight j * z j
  let combine := fun nz : ℕ × ({j : I // j ≠ i} → ℕ) => weight i * nz.1 + rest nz.2
  have hsum : (fun z : I → ℕ => ∑ j, weight j * z j) =
      fun z => combine (e z) := by
    funext z
    exact Fintype.sum_eq_add_sum_subtype_ne (fun j => weight j * z j) i
  rw [hsum, ← image_composition, productLawSplitAt]
  rw [← product_image_components, image_composition]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), conditioning
on the other colours leaves at most one value of a positive-weight colour. -/
theorem weightedProductAtomLe {I : Type} [Fintype I]
    (p : I → DiscreteDistribution ℕ) (weight : I → ℕ) (i : I)
    (hi : 0 < weight i) {a : ℝ} (ha : ∀ n, (p i).mass n ≤ a) (y : ℕ) :
    ((productLaw p).image (fun z => ∑ j, weight j * z j)).mass y ≤ a := by
  rw [weightedProductImage p weight i]
  apply additions_image_atom_le
  intro n
  exact injectiveImageAtomLe (p i) (fun n => weight i * n)
    (fun _ _ h => Nat.eq_of_mul_eq_mul_left hi h) ha n

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), grouping the
actual product coordinates by offset preserves their complete product law. -/
theorem productLawCurry {I J A : Type} [Fintype I] [Fintype J]
    (p : I → J → DiscreteDistribution A) :
    (productLaw (fun ij : I × J => p ij.1 ij.2)).image
      (fun z i j => z (i, j)) = productLaw (fun i => productLaw (p i)) := by
  let e : ((I × J) → A) ≃ (I → J → A) :=
    { toFun := fun z i j => z (i, j)
      invFun := fun z ij => z ij.1 ij.2
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  apply ext_mass
  intro z
  change ((productLaw (fun ij : I × J => p ij.1 ij.2)).image e).mass z = _
  rw [image_equiv_mass]
  exact Fintype.prod_prod_type (fun ij : I × J => (p ij.1 ij.2).mass (z ij.1 ij.2))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), separate
weighted sums of colour rows remain independent across all offsets. -/
theorem weightedProductRows {I J : Type} [Fintype I] [Fintype J]
    (p : I → J → DiscreteDistribution ℕ) (weight : J → ℕ) :
    (productLaw (fun ij : I × J => p ij.1 ij.2)).image
      (fun z i => ∑ j, weight j * z (i, j)) =
      productLaw (fun i => (productLaw (p i)).image
        (fun z => ∑ j, weight j * z j)) := by
  rw [← product_law_image_components, ← productLawCurry, image_composition]

end LambertDigits.Additive
