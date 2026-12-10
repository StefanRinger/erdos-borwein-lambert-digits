import LambertDigits.Arithmetic.Model.ModelProductLaw
import LambertDigits.Arithmetic.Model.ModelMaximalCoupling
import LambertDigits.Arithmetic.Model.ModelProductCoupling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Additivity of the actual independent Poisson laws

The binary statement is established
by exact finite binomial convolution. The finite sum is then
connected through actual product and pushforward laws.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

set_option backward.isDefEq.respectTransparency false

namespace DiscreteDistribution

/-- The addition fiber in ℕ×ℕ is the finite convolution counted in full. -/
theorem additions_image_mass_convolution (p q : DiscreteDistribution ℕ) (n : ℕ) :
    ((p.product q).image (fun ab : ℕ × ℕ => ab.1 + ab.2)).mass n =
      ∑ k ∈ range (n + 1), p.mass k * q.mass (n - k) := by
  let f : ℕ × ℕ → ℝ := fun ab =>
    if ab.1 + ab.2 = n then p.mass ab.1 * q.mass ab.2 else 0
  have hs : Summable f :=
    (fiber_summable (p.product q) (fun ab : ℕ × ℕ => ab.1 + ab.2) n).congr
      (fun ab => by
        by_cases h : ab.1 + ab.2 = n <;> simp only [f, h, if_true, if_false, product_mass])
  have hi (k : ℕ) : (∑' j : ℕ, f (k, j)) =
      if k ≤ n then p.mass k * q.mass (n - k) else 0 := by
    by_cases hk : k ≤ n
    · rw [if_pos hk, tsum_eq_single (n - k)]
      · simp [f, Nat.add_sub_of_le hk]
      · intro j hj
        have hne : k + j ≠ n := by omega
        simp [f, hne]
    · have hne (j : ℕ) : k + j ≠ n := by omega
      simp [f, hk, hne]
  calc
    _ = ∑' ab, f ab := by
      rw [image_mass]
      apply tsum_congr
      intro ab
      by_cases h : ab.1 + ab.2 = n <;> simp only [f, h, if_true, if_false, product_mass]
    _ = ∑' k : ℕ, if k ≤ n then p.mass k * q.mass (n - k) else 0 := by
      rw [hs.tsum_prod]
      exact tsum_congr hi
    _ = _ := by
      rw [tsum_eq_sum (s := range (n + 1))]
      · apply sum_congr rfl
        intro k hk
        exact if_pos (by simpa only [mem_range, Nat.lt_succ_iff] using hk)
      · intro k hk
        exact if_neg (by simpa only [mem_range, Nat.lt_succ_iff] using hk)

end DiscreteDistribution

namespace ModelPoisson
open PaperParameter

theorem poisson_mass_convolution_summand (μ ν : ℝ) {n k : ℕ} (hk : k ≤ n) :
    poissonMass μ k * poissonMass ν (n - k) =
      (Real.exp (-(μ + ν)) / (n.factorial : ℝ)) *
        ((n.choose k : ℝ) * μ ^ k * ν ^ (n - k)) := by
  have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hdf : ((n - k).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - k)
  have hc : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  unfold poissonMass
  rw [neg_add, Real.exp_add]
  field_simp [hkf, hnf, hdf]
  rw [← hc]
  ring

/-- Finite binomial convolution, including zero Poisson means. -/
theorem poisson_mass_convolution (μ ν : ℝ) (n : ℕ) :
    (∑ k ∈ range (n + 1), poissonMass μ k * poissonMass ν (n - k)) =
      poissonMass (μ + ν) n := by
  have hbin : (∑ k ∈ range (n + 1), (n.choose k : ℝ) * μ ^ k * ν ^ (n - k)) =
      (μ + ν) ^ n := by
    rw [add_pow]
    apply sum_congr rfl
    intro k _
    ring
  calc
    _ = (Real.exp (-(μ + ν)) / (n.factorial : ℝ)) *
        ∑ k ∈ range (n + 1), (n.choose k : ℝ) * μ ^ k * ν ^ (n - k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      exact poisson_mass_convolution_summand μ ν (by simpa only [mem_range, Nat.lt_succ_iff] using hk)
    _ = _ := by
      rw [hbin]
      unfold poissonMass
      ring

/-- Exact binary additivity as equality of normalized pushforward laws. -/
theorem poisson_additions_image (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    ((poissonDistribution μ hμ).product (poissonDistribution ν hν)).image
      (fun ab : ℕ × ℕ => ab.1 + ab.2) = poissonDistribution (μ + ν) (add_nonneg hμ hν) := by
  apply DiscreteDistribution.ext_mass
  intro n
  rw [DiscreteDistribution.additions_image_mass_convolution]
  exact poisson_mass_convolution μ ν n

/-- The concrete coordinate decomposition for the induction step. -/
def finDecomposition (n : ℕ) : (Fin (n + 1) → ℕ) ≃ (ℕ × (Fin n → ℕ)) where
  toFun z := (z 0, fun i => z i.succ)
  invFun ab := Fin.cons ab.1 ab.2
  left_inv z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv ab := by
    rcases ab with ⟨a, z⟩
    simp

theorem finite_product_fin_decomposition {n : ℕ}
    (p : Fin (n + 1) → DiscreteDistribution ℕ) :
    (DiscreteDistribution.finiteProduct p).image (finDecomposition n) =
      (p 0).product (DiscreteDistribution.finiteProduct (fun i : Fin n => p i.succ)) := by
  apply DiscreteDistribution.ext_mass
  intro ab
  rw [DiscreteDistribution.image_equiv_mass]
  change (∏ i : Fin (n + 1), (p i).mass ((finDecomposition n).symm ab i)) = _
  rw [Fin.prod_univ_succ]
  simp only [finDecomposition, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ,
    DiscreteDistribution.product_mass, DiscreteDistribution.finite_product_mass]

private theorem image_identity {A : Type} (p : DiscreteDistribution A) :
    p.image (fun a => a) = p := by
  apply DiscreteDistribution.ext_mass
  intro a
  rw [DiscreteDistribution.image_mass]
  simp

theorem poisson_mass_mean_zero (n : ℕ) :
    poissonMass 0 n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [poissonMass]
  · simp [poissonMass, hn]

/-- Complete Fin induction for the independent sum; Fin 0 gives Pois(0). -/
theorem poisson_finite_sum_fin (n : ℕ) (μ : Fin n → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    (DiscreteDistribution.finiteProduct (fun i => poissonDistribution (μ i) (hμ i))).image
      (fun z : Fin n → ℕ => ∑ i, z i) =
        poissonDistribution (∑ i, μ i) (sum_nonneg (fun i _ => hμ i)) := by
  induction n with
  | zero =>
      apply DiscreteDistribution.ext_mass
      intro k
      have hf : (fun z : Fin 0 → ℕ => ∑ i, z i) = fun _ => 0 := by
        funext z
        simp
      rw [hf, DiscreteDistribution.image_constant]
      by_cases hk : k = 0 <;> simp [hk, poissonDistribution, poissonMass]
  | succ n ih =>
      let p₀ := poissonDistribution (μ 0) (hμ 0)
      let Q := DiscreteDistribution.finiteProduct
        (fun i : Fin n => poissonDistribution (μ i.succ) (hμ i.succ))
      let P := DiscreteDistribution.finiteProduct
        (fun i : Fin (n + 1) => poissonDistribution (μ i) (hμ i))
      have hsplit : P.image (finDecomposition n) = p₀.product Q :=
        finite_product_fin_decomposition (fun i => poissonDistribution (μ i) (hμ i))
      have htail : Q.image (fun z : Fin n → ℕ => ∑ i, z i) =
          poissonDistribution (∑ i : Fin n, μ i.succ) (sum_nonneg (fun i _ => hμ i.succ)) :=
        ih (fun i => μ i.succ) (fun i => hμ i.succ)
      have hprod : (p₀.product Q).image
          (fun ab : ℕ × (Fin n → ℕ) => (ab.1, ∑ i, ab.2 i)) =
            p₀.product (Q.image (fun z : Fin n → ℕ => ∑ i, z i)) := by
        simpa only [image_identity] using
          DiscreteDistribution.product_image_components p₀ Q (fun x => x)
            (fun z : Fin n → ℕ => ∑ i, z i)
      change P.image (fun z : Fin (n + 1) → ℕ => ∑ i, z i) = _
      calc
        _ = (P.image (finDecomposition n)).image
            (fun ab : ℕ × (Fin n → ℕ) => ab.1 + ∑ i, ab.2 i) := by
          rw [DiscreteDistribution.image_composition]
          congr 1
          funext z
          exact Fin.sum_univ_succ z
        _ = (p₀.product Q).image
            (fun ab : ℕ × (Fin n → ℕ) => ab.1 + ∑ i, ab.2 i) := by rw [hsplit]
        _ = ((p₀.product Q).image
            (fun ab : ℕ × (Fin n → ℕ) => (ab.1, ∑ i, ab.2 i))).image
              (fun ab : ℕ × ℕ => ab.1 + ab.2) := by
          rw [DiscreteDistribution.image_composition]
        _ = (p₀.product (Q.image (fun z : Fin n → ℕ => ∑ i, z i))).image
            (fun ab : ℕ × ℕ => ab.1 + ab.2) := by rw [hprod]
        _ = (p₀.product (poissonDistribution (∑ i : Fin n, μ i.succ)
            (sum_nonneg (fun i _ => hμ i.succ)))).image
              (fun ab : ℕ × ℕ => ab.1 + ab.2) := by rw [htail]
        _ = poissonDistribution (μ 0 + ∑ i : Fin n, μ i.succ)
            (add_nonneg (hμ 0) (sum_nonneg (fun i _ => hμ i.succ))) :=
          poisson_additions_image (μ 0) _ (hμ 0) _
        _ = _ := by
          apply DiscreteDistribution.ext_mass
          intro k
          change poissonMass (μ 0 + ∑ i : Fin n, μ i.succ) k = poissonMass (∑ i, μ i) k
          rw [Fin.sum_univ_succ μ]

/-- Arbitrary finite coordinates are reindexed exactly; the theorem
    is not restricted to a prescribed Fin support. -/
theorem poisson_finite_sum {I : Type} [Fintype I]
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    (DiscreteDistribution.finiteProduct (fun i => poissonDistribution (μ i) (hμ i))).image
      (fun z : I → ℕ => ∑ i, z i) =
        poissonDistribution (∑ i, μ i) (sum_nonneg (fun i _ => hμ i)) := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let P := DiscreteDistribution.finiteProduct (fun i => poissonDistribution (μ i) (hμ i))
  have hrename : P.image (fun z j => z (e j)) =
      DiscreteDistribution.finiteProduct
        (fun j : Fin (Fintype.card I) => poissonDistribution (μ (e j)) (hμ (e j))) := by
    simpa only [DiscreteDistribution.product_law_nat_eq] using
      DiscreteDistribution.product_law_image_reindexing
        (fun i => poissonDistribution (μ i) (hμ i)) e
  change P.image (fun z : I → ℕ => ∑ i, z i) = _
  calc
    _ = (P.image (fun z j => z (e j))).image
        (fun z : Fin (Fintype.card I) → ℕ => ∑ j, z j) := by
      rw [DiscreteDistribution.image_composition]
      congr 1
      funext z
      exact (e.sum_comp z).symm
    _ = (DiscreteDistribution.finiteProduct
        (fun j : Fin (Fintype.card I) => poissonDistribution (μ (e j)) (hμ (e j)))).image
          (fun z : Fin (Fintype.card I) → ℕ => ∑ j, z j) := by rw [hrename]
    _ = poissonDistribution (∑ j : Fin (Fintype.card I), μ (e j))
        (sum_nonneg (fun j _ => hμ (e j))) :=
      poisson_finite_sum_fin _ (fun j => μ (e j)) (fun j => hμ (e j))
    _ = _ := by
      apply DiscreteDistribution.ext_mass
      intro k
      change poissonMass (∑ j : Fin (Fintype.card I), μ (e j)) k = poissonMass (∑ i, μ i) k
      rw [e.sum_comp μ]

theorem poisson_product_sum {I : Type} [Fintype I]
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    (DiscreteDistribution.productLaw (fun i => poissonDistribution (μ i) (hμ i))).image
      (fun z : I → ℕ => ∑ i, z i) =
        poissonDistribution (∑ i, μ i) (sum_nonneg (fun i _ => hμ i)) := by
  rw [DiscreteDistribution.product_law_nat_eq]
  exact poisson_finite_sum μ hμ

/-- After transposition, sums along the prime axis are independent:
    the pushforward law is the full product of the Poisson sums.
    Both index sets may be empty, and individual means may be zero. -/
theorem poisson_independent_column_sums {I J : Type} [Fintype I] [Fintype J]
    (μ : I → J → ℝ) (hμ : ∀ i j, 0 ≤ μ i j) :
    (DiscreteDistribution.productLaw (fun i => DiscreteDistribution.productLaw
      (fun j => poissonDistribution (μ i j) (hμ i j)))).image
        (fun z : I → J → ℕ => fun j => ∑ i, z i j) =
      DiscreteDistribution.productLaw (fun j =>
        poissonDistribution (∑ i, μ i j) (sum_nonneg (fun i _ => hμ i j))) := by
  let P := DiscreteDistribution.productLaw (fun i => DiscreteDistribution.productLaw
    (fun j => poissonDistribution (μ i j) (hμ i j)))
  change P.image (fun z : I → J → ℕ => fun j => ∑ i, z i j) = _
  calc
    _ = (P.image (fun z : I → J → ℕ => fun j i => z i j)).image
        (fun z : J → I → ℕ => fun j => ∑ i, z j i) := by
      rw [DiscreteDistribution.image_composition]
    _ = (DiscreteDistribution.productLaw (fun j => DiscreteDistribution.productLaw
        (fun i => poissonDistribution (μ i j) (hμ i j)))).image
          (fun z : J → I → ℕ => fun j => ∑ i, z j i) := by
      rw [DiscreteDistribution.product_law_image_transposition]
    _ = DiscreteDistribution.productLaw (fun j =>
        (DiscreteDistribution.productLaw
          (fun i => poissonDistribution (μ i j) (hμ i j))).image
            (fun z : I → ℕ => ∑ i, z i)) :=
      DiscreteDistribution.product_law_image_components _ _
    _ = _ := by
      congr 1
      funext j
      exact poisson_product_sum (fun i => μ i j) (fun i => hμ i j)

/-- Direct unmarked transfer: each prime row has the same mean at all
    shifts, and after summation the shifts remain independent with
    the summed mean. -/
theorem poisson_prime_sums {P T : Type} [Fintype P] [Fintype T]
    (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) :
    (DiscreteDistribution.productLaw (fun p => DiscreteDistribution.finiteProduct
      (fun _t : T => poissonDistribution (μ p) (hμ p)))).image
        (fun z : P → T → ℕ => fun t => ∑ p, z p t) =
      DiscreteDistribution.finiteProduct (fun _t : T =>
        poissonDistribution (∑ p, μ p) (sum_nonneg (fun p _ => hμ p))) := by
  simpa only [DiscreteDistribution.product_law_nat_eq] using
    poisson_independent_column_sums (fun p (_t : T) => μ p) (fun p _t => hμ p)

#print axioms poisson_mass_convolution
#print axioms poisson_additions_image
#print axioms finite_product_fin_decomposition
#print axioms poisson_finite_sum_fin
#print axioms poisson_finite_sum
#print axioms poisson_independent_column_sums
#print axioms poisson_prime_sums

end ModelPoisson
end LambertDigits.Arithmetic.Model
