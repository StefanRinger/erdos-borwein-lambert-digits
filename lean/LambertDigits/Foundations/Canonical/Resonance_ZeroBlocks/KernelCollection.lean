import LambertDigits.Foundations.Canonical.Facades.Resonance_ZeroBlocks.SieveImports
import LambertDigits.Resonance.ZeroBlocks.SieveParameter
import LambertDigits.Resonance.ZeroBlocks.ResidueClassesProbability
import LambertDigits.Arithmetic.Model.ModelBandMoments
import LambertDigits.Arithmetic.Model.ModelProductCoupling
import LambertDigits.Arithmetic.Model.ModelImageTransfer
import LambertDigits.Resonance.ZeroBlocks.AtomTests
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.RankinModel
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import LambertDigits.Resonance.ZeroBlocks.LambertCollection
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AHitAtoms
import LambertDigits.Resonance.ZeroBlocks.Definitions
import LambertDigits.Resonance.ZeroBlocks.ScalesCollection
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AJensenAverage

/-! Literal arithmetic and full Bernoulli core comparisons.
Generated from the eleven listed editing sources; no proof body is changed. -/

section SieveApplication

/-! # The literal the corresponding statement application, Step 3

The scale inequality, small relative error and pairwise incongruence are
checked explicitly. The core-to-progression encoding is kept separate.
-/

noncomputable section
open Finset
open scoped BigOperators
namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Sieve.RelativeSieve

/-- the corresponding statement with the actual fixed parameters of the resonant proof. The relative
error remains multiplied by the small Euler mass; it is never replaced by
an absolute total-variation error.
-/
theorem resonance_sieve_application :
    ∃ w₁ : ℝ, 2 ≤ w₁ ∧
      ∀ (k m u S : ℕ), 1 ≤ k → 1 ≤ m → m ≤ 2 * k → 480 * k + 16 ≤ u →
        ∀ (N z : ℝ), w₁ ≤ N → 2 ≤ z → z ≤ N ^ ((u : ℝ)⁻¹) →
          ∀ P : Finset ℕ,
            (∀ p ∈ P, p.Prime ∧ max (max (4 * (k : ℝ)) w₁) S < p ∧ (p : ℝ) ≤ z) →
            ∀ Q X : ℕ, 0 < Q → 1 ≤ X → (∀ p ∈ P, p.Coprime Q) →
              ∀ I : Finset ℤ, LambertDigits.Sieve.isArithmeticProgression I Q X →
                ∀ h : Fin m → ℕ, Function.Injective h → (∀ i, h i ≤ S) →
                  |((I.filter (fun n => ∀ p ∈ P,
                    ¬ (p : ℤ) ∣ (∏ i, (n + h i)))).card : ℝ) -
                      (X : ℝ) * ∏ p ∈ P, (1 - (m : ℝ) / p)| ≤
                    (Real.exp (-100 * (k : ℝ)) / 2) * (X : ℝ) *
                      (∏ p ∈ P, (1 - (m : ℝ) / p)) +
                        N ^ (1 / 4 : ℝ) * (Real.log N) ^ (m + 1) := by
  obtain ⟨w₁, hw₁, hsieve⟩ := LambertDigits.Sieve.relative_sieve_lemma_a6
  refine ⟨w₁, hw₁, ?_⟩
  intro k m u S hk hm hmk hu N z hN hz hzu P hP Q X hQ hX hPQ I hI h hinj hhS
  have hN1 : 1 ≤ N := (by linarith : (1 : ℝ) ≤ w₁).trans hN
  have huNat : 8 * (60 * k) + 16 ≤ u := by omega
  have hu' : (8 * ((60 * k : ℕ) : ℝ) + 16) ≤ u := by exact_mod_cast huNat
  have hlevel : z ≤ N ^ ((8 * ((60 * k : ℕ) : ℝ) + 16)⁻¹) := by
    apply hzu.trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hu'
  have hP' : ∀ p ∈ P, p.Prime ∧ max (2 * (m : ℝ)) w₁ < (p : ℝ) ∧ (p : ℝ) ≤ z := by
    intro p hp
    refine ⟨(hP p hp).1, ?_, (hP p hp).2.2⟩
    have hmm : (2 * (m : ℝ)) ≤ 4 * k := by exact_mod_cast (show 2 * m ≤ 4 * k by omega)
    exact (max_le_max_right w₁ hmm).trans_lt
      ((le_max_left _ _).trans_lt (hP p hp).2.1)
  have hε := resonance_sieve_epsilon hk hmk
  have hε1 : sieveEpsilon m (60 * k) ≤ 1 := hε.trans
    (Real.exp_le_one_iff.mpr (by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith))
  have hinc : ∀ p ∈ P, ∀ i j : Fin m, i ≠ j →
      ¬Int.ModEq (p : ℤ) (h i) (h j) := by
    intro p hp
    apply offsets_incongruent h hinj hhS
    exact_mod_cast ((le_max_right _ _).trans_lt (hP p hp).2.1)
  have hcount := hsieve m (60 * k) hm (by omega) ⟨30 * k, by omega⟩ hε1
    N z hN hz hlevel P hP' Q X hQ hX hPQ I hI (fun i => (h i : ℤ)) hinc
  apply hcount.trans
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_right
  · apply mul_le_mul_of_nonneg_right (by linarith [hε]) (Nat.cast_nonneg X)
  · apply Finset.prod_nonneg
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1.pos
    have hmm := (le_max_left _ _).trans_lt (hP' p hp).2.1
    have hfrac : (m : ℝ) / p ≤ 1 := (div_le_one hp0).2 (by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)
    linarith

end LambertDigits.Resonance.ZeroBlocks

end 
end SieveApplication

section BernoulliKernels

/-!
# The literal finite Bernoulli law used in the resonance model

The law of `K` is the pushforward of the proved independent Bernoulli
product by its number of true coordinates. Its finite support and exact
normalization discharge the law hypotheses in the residue-average lemmas.
No probabilistic model is postulated here.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelBandMoments

set_option backward.isDefEq.respectTransparency false

/-- Law of the number of successes in the actual finite Bernoulli product. -/
def bernoulliCountLaw {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) : DiscreteDistribution ℕ :=
  (product q hq0 hq1).image hitsNumber

theorem bernoulli_count_law_mass {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (k : ℕ) :
    (bernoulliCountLaw q hq0 hq1).mass k =
      ∑ z : I → Bool, if hitsNumber z = k then (product q hq0 hq1).mass z else 0 := by
  unfold bernoulliCountLaw
  rw [DiscreteDistribution.image_mass]
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : hitsNumber z = k <;> simp [h]

theorem bernoulliCountLaw_nonneg {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (k : ℕ) :
    0 ≤ (bernoulliCountLaw q hq0 hq1).mass k :=
  (bernoulliCountLaw q hq0 hq1).nonneg k

theorem bernoulli_count_le_card {I : Type} [Fintype I] (z : I → Bool) :
    hitsNumber z ≤ Fintype.card I := by
  exact (card_filter_le _ _).trans_eq (card_univ)

theorem bernoulliCountLaw_zero_of_gt {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) {k : ℕ}
    (hk : Fintype.card I < k) :
    (bernoulliCountLaw q hq0 hq1).mass k = 0 := by
  rw [bernoulli_count_law_mass]
  apply sum_eq_zero
  intro z _hz
  have hne : hitsNumber z ≠ k := by
    have hh := bernoulli_count_le_card z
    omega
  simp only [hne, if_false]

/-- Exact normalization on the natural finite support, including an empty prime set. -/
theorem bernoulliCountLaw_sum_one {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (∑ k ∈ range (Fintype.card I + 1), (bernoulliCountLaw q hq0 hq1).mass k) = 1 := by
  calc
    _ = ∑' k, (bernoulliCountLaw q hq0 hq1).mass k := by
      symm
      apply tsum_eq_sum
      intro k hk
      apply bernoulliCountLaw_zero_of_gt q hq0 hq1
      have hh : ¬k < Fintype.card I + 1 := by simpa only [mem_range] using hk
      omega
    _ = 1 := (bernoulliCountLaw q hq0 hq1).sum.tsum_eq

/-- Every finite test has exactly the expectation under the Bernoulli product. -/
theorem bernoulliCountLaw_test_eq {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (f : ℕ → ℝ) :
    (∑ k ∈ range (Fintype.card I + 1), (bernoulliCountLaw q hq0 hq1).mass k * f k) =
      expectation q hq0 hq1 (fun z => f (hitsNumber z)) := by
  unfold expectation
  simp_rw [bernoulli_count_law_mass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _hz
  have hzmem : hitsNumber z ∈ range (Fintype.card I + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (bernoulli_count_le_card z))
  simp only [ite_mul, zero_mul]
  simp [hzmem, eq_comm]

/-- Each prime has precisely the paper's success probability `1/p`. -/
def primeBernoulliCountLaw (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    DiscreteDistribution ℕ :=
  bernoulliCountLaw (fun p : P => 1 / (p.val : ℝ))
    (fun p => by positivity)
    (fun p => (div_le_one (by exact_mod_cast (hP p.val p.property).pos)).mpr
      (by exact_mod_cast (hP p.val p.property).one_lt.le))

theorem primeBernoulliCountLaw_sum_one
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ k ∈ range (P.card + 1), (primeBernoulliCountLaw P hP).mass k) = 1 := by
  unfold primeBernoulliCountLaw
  simpa only [Fintype.card_coe] using bernoulliCountLaw_sum_one
    (fun p : P => 1 / (p.val : ℝ))
    (fun p => by positivity)
    (fun p => (div_le_one (by exact_mod_cast (hP p.val p.property).pos)).mpr
      (by exact_mod_cast (hP p.val p.property).one_lt.le))

/-- Step 5(a) for the full Bernoulli count of the actual active-prime set. -/
theorem mean_primeBernoulli_hit_le
    (P J : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (Q t r width Δ : ℕ)
    (alive : ℕ → Prop) (E h : ℕ → ℕ) (H : ℝ)
    (hQ : 0 < Q) (ht : 0 < t)
    (halive : ∀ a, alive (a + Q) ↔ alive a)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a)
    (hH : (1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ)) ≤ H) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J,
      supportedFiniteHitKernel (range (P.card + 1)) (primeBernoulliCountLaw P hP).mass
        t r width Δ alive E h j (a + j)) ≤
      supportResidueProportion Q alive * (((width : ℝ) + r * Δ) / t) + H / t + 1 := by
  exact mean_supportedFiniteHitKernel_le_of_height_mean
    (range (P.card + 1)) J (primeBernoulliCountLaw P hP).mass Q t r width Δ alive E h H
    (fun k _ => (primeBernoulliCountLaw P hP).nonneg k)
    (primeBernoulliCountLaw_sum_one P hP).le hQ ht halive hE hh hH

/-- Step 5(b) for the full Bernoulli count, including the support convention. -/
theorem mean_primeBernoulli_tail_le_one
    (P J : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (Q t r width Δ : ℕ) (c : ℝ)
    (alive : ℕ → Prop) (E h : ℕ → ℕ)
    (hQ : 0 < Q) (hc : 2 ≤ c) (ht : 0 < t)
    (halive : ∀ a, alive (a + Q) ↔ alive a)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J,
      supportedFiniteTailKernel (range (P.card + 1)) (primeBernoulliCountLaw P hP).mass
        c t r width Δ alive E h j (a + j)) ≤ 1 := by
  exact mean_supportedFiniteTailKernel_le_one
    (range (P.card + 1)) J (primeBernoulliCountLaw P hP).mass Q t r width Δ c alive E h
    (fun k _ => (primeBernoulliCountLaw P hP).nonneg k)
    (primeBernoulliCountLaw_sum_one P hP).le hQ hc ht halive hE hh

#print axioms bernoulliCountLaw_sum_one
#print axioms mean_primeBernoulli_hit_le
#print axioms mean_primeBernoulli_tail_le_one

end LambertDigits.Resonance.ZeroBlocks

end 
end BernoulliKernels

section BernoulliTotalVariation

/-!
# The full independent Bernoulli comparison

This compares the categorical prime-residue row to the genuine independent
Bernoulli row on the entire Nat-vector space, including multiple hits.
No collision pattern is deleted or renormalized.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelOnePrime

set_option backward.isDefEq.respectTransparency false

def natBernoulliMass (q : ℝ) (n : ℕ) : ℝ :=
  (if n = 0 then 1 - q else 0) + (if n = 1 then q else 0)

def natBernoulli (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : DiscreteDistribution ℕ where
  mass := natBernoulliMass q
  nonneg := by
    intro n
    unfold natBernoulliMass
    split_ifs <;> linarith
  sum := by
    unfold natBernoulliMass
    have h := (hasSum_ite_eq (0 : ℕ) (1 - q)).add (hasSum_ite_eq (1 : ℕ) q)
    simpa only [sub_add_cancel] using h

@[simp] theorem natBernoulli_zero (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (natBernoulli q hq0 hq1).mass 0 = 1 - q := by
  simp [natBernoulli, natBernoulliMass]

@[simp] theorem natBernoulli_one (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (natBernoulli q hq0 hq1).mass 1 = q := by
  simp [natBernoulli, natBernoulliMass]

theorem natBernoulli_eq_bool_image (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    natBernoulli q hq0 hq1 =
      (LambertDigits.Arithmetic.Model.ModelBandMoments.bernoulli q hq0 hq1).image
        (fun b => if b then (1 : ℕ) else 0) := by
  apply ext_mass
  intro n
  rw [image_mass, tsum_fintype]
  simp [natBernoulli, natBernoulliMass,
    LambertDigits.Arithmetic.Model.ModelBandMoments.bernoulli, LambertDigits.Arithmetic.Model.ModelBandMoments.bernoulliMass,
    eq_comm, add_comm]

variable {I : Type} [Fintype I]

def independentBernoulliRow (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    DiscreteDistribution (I → ℕ) :=
  finiteProduct (fun _ : I => natBernoulli q hq0 hq1)

theorem independentBernoulliRow_zero (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (independentBernoulliRow (I := I) q hq0 hq1).mass 0 =
      (1 - q) ^ Fintype.card I := by
  simp [independentBernoulliRow]

theorem independentBernoulliRow_unit (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : I) :
    (independentBernoulliRow q hq0 hq1).mass (unit i) =
      q * (1 - q) ^ (Fintype.card I - 1) := by
  change (∏ j : I, (natBernoulli q hq0 hq1).mass (unit i j)) = _
  rw [← mul_prod_erase univ _ (mem_univ i)]
  have hprod : (∏ j ∈ univ.erase i,
      (natBernoulli q hq0 hq1).mass (unit i j)) =
      (1 - q) ^ (Fintype.card I - 1) := by
    calc
      _ = ∏ _j ∈ univ.erase i, (1 - q) := by
        apply prod_congr rfl
        intro j hj
        simp [unit, (mem_erase.mp hj).1]
      _ = _ := by simp
  rw [hprod]
  simp [unit]

theorem categorical_zero_le_independentBernoulli (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hR : (Fintype.card I : ℝ) * q ≤ 1) :
    (categoricalLaw q hq0 hR).mass 0 ≤
      (independentBernoulliRow (I := I) q hq0 hq1).mass 0 := by
  change categoricalMass q (0 : I → ℕ) ≤ _
  rw [categorical_mass_zero, independentBernoulliRow_zero]
  have h := one_add_mul_le_pow (a := -q) (by linarith : -2 ≤ -q) (Fintype.card I)
  simpa only [mul_neg, sub_eq_add_neg] using h

private theorem negativeDifference_zero_of_le {A : Type}
    (p q : DiscreteDistribution A) (a : A) (h : q.mass a ≤ p.mass a) :
    negativeDifference p q a = 0 := by
  unfold negativeDifference
  split_ifs <;> linarith

theorem bernoulli_negativeDifference (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hR : (Fintype.card I : ℝ) * q ≤ 1) (v : I → ℕ) :
    negativeDifference (independentBernoulliRow q hq0 hq1)
      (categoricalLaw q hq0 hR) v =
        ∑ i : I, if v = unit i then q * (1 - (1 - q) ^ (Fintype.card I - 1)) else 0 := by
  by_cases hv : v = 0
  · subst v
    rw [unit_sum_zero]
    exact negativeDifference_zero_of_le _ _ _
      (categorical_zero_le_independentBernoulli q hq0 hq1 hR)
  · by_cases he : ∃ i : I, v = unit i
    · obtain ⟨i, rfl⟩ := he
      rw [unit_sum_unit]
      have hle : (independentBernoulliRow q hq0 hq1).mass (unit i) ≤
          (categoricalLaw q hq0 hR).mass (unit i) := by
        change _ ≤ categoricalMass q (unit i)
        rw [independentBernoulliRow_unit, categorical_mass_unit]
        exact mul_le_of_le_one_right hq0 (pow_le_one₀ (by linarith) (by linarith))
      unfold negativeDifference
      rw [if_pos hle, independentBernoulliRow_unit]
      change categoricalMass q (unit i) - _ = _
      rw [categorical_mass_unit]
      ring
    · have hnone : ∀ i : I, v ≠ unit i := by simpa only [not_exists] using he
      have hcat : (categoricalLaw q hq0 hR).mass v = 0 :=
        categorical_mass_otherwise q v hv hnone
      rw [negativeDifference_zero_of_le _ _ _
        (by rw [hcat]; exact (independentBernoulliRow q hq0 hq1).nonneg v)]
      symm
      apply sum_eq_zero
      intro i _
      exact if_neg (hnone i)

/-- Exact TV on the full row space, including simultaneous Bernoulli hits. -/
theorem categorical_bernoulli_totalvariation_exact (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hR : (Fintype.card I : ℝ) * q ≤ 1) :
    (categoricalLaw q hq0 hR).totalvariation
      (independentBernoulliRow (I := I) q hq0 hq1) =
        (Fintype.card I : ℝ) * q * (1 - (1 - q) ^ (Fintype.card I - 1)) := by
  rw [totalvariation_symm, total_variation_eq_negative_sum]
  simp_rw [bernoulli_negativeDifference]
  rw [(unit_sum_has_sum (I := I)
    (q * (1 - (1 - q) ^ (Fintype.card I - 1)))).tsum_eq]
  ring

theorem categorical_bernoulli_totalvariation_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hR : (Fintype.card I : ℝ) * q ≤ 1) :
    (categoricalLaw q hq0 hR).totalvariation
      (independentBernoulliRow (I := I) q hq0 hq1) ≤
        (Fintype.card I : ℝ) ^ 2 * q ^ 2 := by
  rw [categorical_bernoulli_totalvariation_exact]
  have h := one_add_mul_le_pow (a := -q) (by linarith : -2 ≤ -q) (Fintype.card I - 1)
  have hcard : ((Fintype.card I - 1 : ℕ) : ℝ) ≤ Fintype.card I := by
    exact_mod_cast Nat.sub_le (Fintype.card I) 1
  have htail : 1 - (1 - q) ^ (Fintype.card I - 1) ≤ (Fintype.card I : ℝ) * q := by
    have hmul := mul_le_mul_of_nonneg_right hcard hq0
    simp only [mul_neg, ← sub_eq_add_neg] at h
    linarith
  nlinarith [mul_le_mul_of_nonneg_left htail
    (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) hq0)]

variable {J : Type} [Fintype J]

def independentBernoulliArray (q : J → ℝ)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) : DiscreteDistribution (J → I → ℕ) :=
  productLaw (fun j => independentBernoulliRow (q j) (hq0 j) (hq1 j))

/-- The complete product comparison; no core cutoff or support restriction. -/
theorem categorical_bernoulli_product_totalvariation_le (q : J → ℝ)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (hR : ∀ j, (Fintype.card I : ℝ) * q j ≤ 1) :
    (productLaw (fun j => categoricalLaw (q j) (hq0 j) (hR j))).totalvariation
      (independentBernoulliArray (I := I) q hq0 hq1) ≤
        (Fintype.card I : ℝ) ^ 2 * ∑ j, (q j) ^ 2 := by
  refine (total_variation_product_law_le _ _).trans ?_
  rw [mul_sum]
  exact sum_le_sum (fun j _ => categorical_bernoulli_totalvariation_le
    (q j) (hq0 j) (hq1 j) (hR j))

#print axioms natBernoulli_eq_bool_image
#print axioms categorical_bernoulli_totalvariation_exact
#print axioms categorical_bernoulli_product_totalvariation_le

end LambertDigits.Resonance.ZeroBlocks

end 
end BernoulliTotalVariation

section KernelBernoulliComparison

/-!
# Prime-residue cores compared with the complete Bernoulli array

The initial law is the actual pushforward of independent uniform residues.
The comparison includes every Bernoulli collision pattern. Bounded tests
are compared on the entire space, not just the categorical support.
-/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport

set_option backward.isDefEq.respectTransparency false

def primeIndependentBernoulli (T P : Finset ℕ) (hpos : ∀ p : P, 0 < p.val) :
    DiscreteDistribution (↥P → Offset T → ℕ) :=
  independentBernoulliArray (I := Offset T) (fun p : P => (p.val : ℝ)⁻¹)
    (fun p => inv_nonneg.mpr (Nat.cast_nonneg _))
    (fun p => by
      have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast hpos p
      simpa only [one_div, inv_one] using
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp)

theorem prime_reference_bernoulli_totalvariation_le_sum
    (T P : Finset ℕ) (hpos : ∀ p : P, 0 < p.val)
    (hdiam : ∀ p ∈ P, ∀ i ∈ T, ∀ j ∈ T, |(i : ℝ) - j| < (p : ℝ)) :
    (referencePrimePatternsLaw T P hpos).totalvariation
      (primeIndependentBernoulli T P hpos) ≤
        (T.card : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
  rw [reference_prime_patterns_eq_categorical T P hpos hdiam]
  have hq0 (p : P) : 0 ≤ (p.val : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hq1 (p : P) : (p.val : ℝ)⁻¹ ≤ 1 := by
    have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast hpos p
    simpa only [one_div, inv_one] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp
  have hR (p : P) : (Fintype.card (Offset T) : ℝ) * (p.val : ℝ)⁻¹ ≤ 1 := by
    simpa only [div_eq_mul_inv] using ModelOnePrime.residue_classes_intensity_le_one (hpos p)
      (fun i : Offset T => site p.val (hpos p) i.val)
      (site_offset_injective T p.val (hpos p) (hdiam p.val p.property))
  have hsum : (∑ p : P, ((p.val : ℝ)⁻¹) ^ 2) =
      ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
    calc
      _ = ∑ p ∈ P, ((p : ℝ)⁻¹) ^ 2 := Finset.sum_coe_sort P _
      _ = _ := by simp only [inv_pow, one_div]
  have hh := categorical_bernoulli_product_totalvariation_le
    (I := Offset T) (fun p : P => (p.val : ℝ)⁻¹) hq0 hq1 hR
  rw [hsum] at hh
  simpa only [ModelLargeAtoms.referenceLaw, primeIndependentBernoulli,
    Offset, Fintype.card_coe] using hh

/-- Integer w gives the exact 1/w square-tail constant needed in the paper. -/
theorem inverse_square_finset_nat_tail_le (P : Finset ℕ) {w : ℕ}
    (hw : 0 < w) (hP : ∀ p ∈ P, w < p) :
    (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (w : ℝ) := by
  have hsub : P ⊆ Ioc w (P.sup id) := by
    intro p hp
    exact mem_Ioc.mpr ⟨hP p hp, Finset.le_sup (f := id) hp⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => by positivity)).trans (LambertDigits.Arithmetic.Model.inverse_square_tail_le hw _)

theorem prime_reference_bernoulli_totalvariation_le
    (T P : Finset ℕ) (hpos : ∀ p : P, 0 < p.val)
    (hdiam : ∀ p ∈ P, ∀ i ∈ T, ∀ j ∈ T, |(i : ℝ) - j| < (p : ℝ))
    {w : ℕ} (hw : 0 < w) (hP : ∀ p ∈ P, w < p) :
    (referencePrimePatternsLaw T P hpos).totalvariation
      (primeIndependentBernoulli T P hpos) ≤ (T.card : ℝ) ^ 2 / (w : ℝ) := by
  refine (prime_reference_bernoulli_totalvariation_le_sum T P hpos hdiam).trans ?_
  simpa only [div_eq_mul_inv, one_div, one_mul] using
    mul_le_mul_of_nonneg_left (inverse_square_finset_nat_tail_le P hw hP)
      (sq_nonneg (T.card : ℝ))

theorem bounded_test_summable {A : Type} (p : DiscreteDistribution A)
    (F : A → ℝ) (hF : ∀ a, 0 ≤ F a ∧ F a ≤ 1) :
    Summable (fun a => p.mass a * F a) := by
  exact Summable.of_nonneg_of_le
    (fun a => mul_nonneg (p.nonneg a) (hF a).1)
    (fun a => mul_le_of_le_one_right (p.nonneg a) (hF a).2) p.sum.summable

private theorem bounded_test_sub_le_tv {A : Type} (p q : DiscreteDistribution A)
    (F : A → ℝ) (hF : ∀ a, 0 ≤ F a ∧ F a ≤ 1) :
    p.mean F - q.mean F ≤ p.totalvariation q := by
  unfold DiscreteDistribution.mean
  rw [← (bounded_test_summable p F hF).tsum_sub (bounded_test_summable q F hF),
    totalvariation_symm, total_variation_eq_negative_sum]
  apply ((bounded_test_summable p F hF).sub
    (bounded_test_summable q F hF)).tsum_le_tsum _ (negative_difference_summable q p)
  intro a
  unfold negativeDifference
  split_ifs with h
  · have hh := mul_le_mul_of_nonneg_left (hF a).2 (sub_nonneg.mpr h)
    nlinarith
  · have hh := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_ge h)) (hF a).1
    nlinarith

/-- TV controls every [0,1]-valued test with constant one. -/
theorem bounded_test_difference_le_totalvariation {A : Type}
    (p q : DiscreteDistribution A) (F : A → ℝ) (hF : ∀ a, 0 ≤ F a ∧ F a ≤ 1) :
    |p.mean F - q.mean F| ≤ p.totalvariation q := by
  apply abs_le.mpr
  have h := bounded_test_sub_le_tv q p F hF
  rw [totalvariation_symm q p] at h
  exact ⟨by linarith, bounded_test_sub_le_tv p q F hF⟩

/-- The genuine Bernoulli comparison in `lem:zero:laws`, for a full-space test. -/
theorem prime_reference_bernoulli_test_le
    (T P : Finset ℕ) (hpos : ∀ p : P, 0 < p.val)
    (hdiam : ∀ p ∈ P, ∀ i ∈ T, ∀ j ∈ T, |(i : ℝ) - j| < (p : ℝ))
    {w : ℕ} (hw : 0 < w) (hP : ∀ p ∈ P, w < p)
    (F : (↥P → Offset T → ℕ) → ℝ) (hF : ∀ v, 0 ≤ F v ∧ F v ≤ 1) :
    |(referencePrimePatternsLaw T P hpos).mean F -
      (primeIndependentBernoulli T P hpos).mean F| ≤ (T.card : ℝ) ^ 2 / (w : ℝ) :=
  (bounded_test_difference_le_totalvariation _ _ F hF).trans
    (prime_reference_bernoulli_totalvariation_le T P hpos hdiam hw hP)

#print axioms prime_reference_bernoulli_totalvariation_le
#print axioms bounded_test_difference_le_totalvariation
#print axioms prime_reference_bernoulli_test_le

end LambertDigits.Resonance.ZeroBlocks

end 
end KernelBernoulliComparison

section KernelAtoms

/-!
# Literal relative rad-core atoms at the resonant sieve scale

The arithmetic core is exactly `primePatterns`: divisibility by a
prime is recorded even when that prime square divides the shifted integer.
The selected primes enter the CRT modulus; only zero rows are sieved.
Thus no squarefree-core convention or square-exception transfer is used.

The final finite test estimate retains its relative model expectation.
Its reference law is the independent prime-residue law P_circle. The
further comparison with independent Bernoulli entries remains separate.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Sieve LambertDigits.Sieve.RelativeSieve
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Arithmetic.Model.ModelLargeAtoms LambertDigits.Arithmetic.Model.ModelOnePrime

set_option backward.isDefEq.respectTransparency false

private theorem rad_offset_diameter {T P : Finset ℕ} {S : ℕ} {w : ℝ}
    (hSw : (S : ℝ) < w) (hT : ∀ j ∈ T, j ≤ S)
    (hP : ∀ p ∈ P, w < (p : ℝ)) :
    ∀ p ∈ P, ∀ i ∈ T, ∀ j ∈ T, |(i : ℝ) - j| < (p : ℝ) := by
  intro p hp i hi j hj
  have hiS : (i : ℝ) ≤ S := by exact_mod_cast hT i hi
  have hjS : (j : ℝ) ≤ S := by exact_mod_cast hT j hj
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hSp := hSw.trans (hP p hp)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The paper's cutoff on each selected site implies the total rad-core
cutoff used for summing the small atoms. This is asserted only for the
actual zero/unit-row support; collisions stay in the separate TV step. -/
theorem rad_core_le_of_site_le
    (N θ : ℝ) (T P : Finset ℕ) (hN : 1 ≤ N)
    (v : ↥P → Offset T → ℕ) (hv : ∀ p, admissibleRow (v p))
    (hsite : ∀ t : Offset T, (patternsProduct T P v t : ℝ) ≤ N ^ θ)
    (hdegree : (T.card : ℝ) * θ ≤ 1 / 2) :
    core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ) := by
  rw [core_eq_patterns_product T P v hv, Nat.cast_prod]
  calc
    (∏ t : Offset T, (patternsProduct T P v t : ℝ)) ≤
        ∏ _t : Offset T, N ^ θ :=
      prod_le_prod₀ (fun t _ => Nat.cast_nonneg _) (fun t _ => hsite t)
    _ = (N ^ θ) ^ T.card := by simp [Offset]
    _ = N ^ (θ * (T.card : ℝ)) := by
      rw [Real.rpow_mul (by linarith : 0 ≤ N), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)

/-- A relative count for the actual divisibility-pattern fibre, with every
sieve-level, size and incongruence condition explicit. The atom itself may
be arbitrarily small; its main mass still multiplies the relative error. -/
theorem rad_atom_count_relative
    (N z w : ℝ) (Q k u S : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hQ : 0 < Q) (hk : 1 ≤ k) (hu : 480 * k + 16 ≤ u)
    (hN : Real.exp 6 ≤ N) (hz : 1 ≤ z)
    (hlevel : z ≤ N ^ ((u : ℝ)⁻¹))
    (hw : max (4 * (k : ℝ)) sieveThreshold ≤ w) (hSw : (S : ℝ) < w)
    (hT : 0 < T.card) (hTk : T.card ≤ 2 * k) (hTS : ∀ j ∈ T, j ≤ S)
    (hP : ∀ p ∈ P, p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z ∧ p.Coprime Q)
    (v : ↥P → Offset T → ℕ) (hv : ∀ p, admissibleRow (v p)) :
    |(((probe N Q s).filter fun n => primePatterns T P n = v).card : ℝ) -
        (N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ))) *
          zeroProduct (fun p : ↥P => (p.val : ℝ)) v| ≤
      (Real.exp (-100 * (k : ℝ)) / 2) *
        (N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ))) *
          zeroProduct (fun p : ↥P => (p.val : ℝ)) v +
        N ^ (1 / 4 : ℝ) * Real.log N ^ (T.card + 1) := by
  have hN1 : 1 ≤ N :=
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 6)).trans hN
  have hlog : 2 ≤ Real.log N := by
    have hh := Real.log_le_log (Real.exp_pos 6) hN
    rw [Real.log_exp] at hh
    linarith
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hcop : ∀ p ∈ P, p.Coprime Q := fun p hp => (hP p hp).2.2.2
  have hdiam := rad_offset_diameter hSw hTS (fun p hp => (hP p hp).2.1)
  have huNat : 8 * (60 * k) + 16 ≤ u := by omega
  have hu' : (8 * ((60 * k : ℕ) : ℝ) + 16) ≤ u := by exact_mod_cast huNat
  have hupper : z ≤ N ^ ((8 * ((60 * k : ℕ) : ℝ) + 16)⁻¹) := by
    apply hlevel.trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hu'
  have heps := resonance_sieve_epsilon hk hTk
  have heps1 : sieveEpsilon T.card (60 * k) ≤ 1 :=
    heps.trans (Real.exp_le_one_iff.mpr (by
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]))
  have hwin : ∀ p ∈ patternsProhibitionPrime T P v,
      p.Prime ∧ max (2 * (T.card : ℝ)) sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ z := by
    intro p hp
    have hpP := patterns_prohibition_prime_subset T P v hp
    have hcard : 2 * (T.card : ℝ) ≤ 4 * k := by
      exact_mod_cast (show 2 * T.card ≤ 4 * k by omega)
    refine ⟨hprime p hpP, ?_, (hP p hpP).2.2.1⟩
    exact ((max_le_max_right sieveThreshold hcard).trans hw).trans_lt (hP p hpP).2.1
  have hmod : 0 < Q * patternsCoreNat T P v :=
    Nat.mul_pos hQ (patterns_core_nat_pos T P v hprime)
  have hsieve := sieve_relative N z hN1 hlog hz (60 * k)
    (by exact ⟨30 * k, by omega⟩) T (patternsProhibitionPrime T P v)
    hT (by omega) heps1 hupper hwin (Q * patternsCoreNat T P v) hmod
    (fun p hp => patterns_prohibition_prime_coprime_total_modulus T P v hprime Q hcop p hp)
    (fun p hp => hdiam p (patterns_prohibition_prime_subset T P v hp))
    (patternsClass T P v hprime hv Q hQ hcop s)
  simp only [primeHits, not_exists, not_and] at hsieve
  rw [← patterns_fiber_eq_sieve_sample N T P v hprime hv hdiam Q hQ hcop s,
    Nat.cast_mul, ← zero_product_eq_prohibited_product T P v] at hsieve
  have heps' : sieveEpsilon T.card (60 * k) / 2 ≤ Real.exp (-100 * (k : ℝ)) / 2 := by
    linarith
  have hX0 : 0 ≤ N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ)) := by positivity
  have hV0 := (zero_product_mem_icc T P (fun p => (hprime p.val p.property).pos) hdiam v).1
  exact hsieve.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heps' hX0) hV0) le_rfl)

/-- Normalization by the actual residue-class sample, retaining the relative
atom mass. No renormalization of a truncated law is performed. -/
theorem rad_atom_probability_relative
    (N z w : ℝ) (Q k u S : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty)
    (hQ : 0 < Q) (hk : 1 ≤ k) (hu : 480 * k + 16 ≤ u)
    (hN : Real.exp 6 ≤ N) (hNQ : 2 * (Q : ℝ) ≤ N) (hz : 1 ≤ z)
    (hlevel : z ≤ N ^ ((u : ℝ)⁻¹))
    (hw : max (4 * (k : ℝ)) sieveThreshold ≤ w) (hSw : (S : ℝ) < w)
    (hT : 0 < T.card) (hTk : T.card ≤ 2 * k) (hTS : ∀ j ∈ T, j ≤ S)
    (hP : ∀ p ∈ P, p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z ∧ p.Coprime Q)
    (v : ↥P → Offset T → ℕ) (hv : ∀ p, admissibleRow (v p)) :
    |(arithmeticPrimePatternsLaw N Q T P s hS).mass v -
        (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).1.pos)).mass v| ≤
      (Real.exp (-100 * (k : ℝ)) / 2) *
        (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).1.pos)).mass v +
      3 * (Q : ℝ) * N ^ (-3 / 4 : ℝ) * Real.log N ^ (T.card + 1) := by
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hpos : ∀ p : ↥P, 0 < p.val := fun p => (hprime p.val p.property).pos
  have hdiam := rad_offset_diameter hSw hTS (fun p hp => (hP p hp).2.1)
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hN0 : 0 < N := (Real.exp_pos 6).trans_le hN
  have hd : (1 : ℝ) ≤ patternsCoreNat T P v := by
    exact_mod_cast (show 1 ≤ patternsCoreNat T P v from patterns_core_nat_pos T P v hprime)
  have hδ0 : 0 ≤ Real.exp (-100 * (k : ℝ)) / 2 := by positivity
  have hδ1 : Real.exp (-100 * (k : ℝ)) / 2 ≤ 1 / 2 := by
    have hh := Real.exp_le_one_iff.mpr
      (show -100 * (k : ℝ) ≤ 0 by
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))])
    linarith
  have hV := zero_product_mem_icc T P hpos hdiam v
  have hcount := rad_atom_count_relative N z w Q k u S T P s hQ hk hu hN hz hlevel
    hw hSw hT hTk hTS hP v hv
  have hh := sieve_error_normalization N Q (patternsCoreNat T P v)
    (N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ))) (probe N Q s).card
    (((probe N Q s).filter fun n => primePatterns T P n = v).card : ℝ)
    (zeroProduct (fun p : ↥P => (p.val : ℝ)) v) (Real.exp (-100 * (k : ℝ)) / 2)
    (N ^ (1 / 4 : ℝ) * Real.log N ^ (T.card + 1))
    hQr hNQ hd hV.1 hV.2 hδ0 hδ1 (sieve_error_six_le N T.card hN) (by simp)
    (sample_card_error_sharp N Q s hN0.le hQ).le hcount
  rw [sieve_error_normalization_power N Q (Real.log N) T.card hN0] at hh
  simp only [arithmetic_prime_patterns_mass,
    reference_mass_eq_v_div_patterns_core_nat T P hpos hdiam v hv]
  exact hh

/-- The first comparison in `lem:zero:laws`, for every bounded test with a
small total rad-core. The relative error is multiplied by E_circle(F),
not by one. The absolute error includes the proved actual atom count. -/
theorem rad_small_test_relative
    (N z w : ℝ) (Q k u S : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty)
    (hQ : 0 < Q) (hk : 1 ≤ k) (hu : 480 * k + 16 ≤ u)
    (hN : Real.exp 6 ≤ N) (hNQ : 2 * (Q : ℝ) ≤ N) (hz : 1 ≤ z)
    (hlevel : z ≤ N ^ ((u : ℝ)⁻¹))
    (hw : max (4 * (k : ℝ)) sieveThreshold ≤ w) (hSw : (S : ℝ) < w)
    (hT : 0 < T.card) (hTk : T.card ≤ 2 * k) (hTS : ∀ j ∈ T, j ≤ S)
    (hP : ∀ p ∈ P, p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z ∧ p.Coprime Q)
    (F : (↥P → Offset T → ℕ) → ℝ) (hF : ∀ v, 0 ≤ F v ∧ F v ≤ 1)
    (hcut : ∀ v ∈ (patternsSupport (I := Offset T) (J := ↥P)),
      N ^ (1 / 2 : ℝ) < core (fun p : ↥P => (p.val : ℝ)) v → F v = 0) :
    |(∑ v ∈ (patternsSupport (I := Offset T) (J := ↥P)),
        F v * (arithmeticPrimePatternsLaw N Q T P s hS).mass v) -
      (∑ v ∈ (patternsSupport (I := Offset T) (J := ↥P)),
        F v * (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).1.pos)).mass v)| ≤
      (Real.exp (-100 * (k : ℝ)) / 2) *
        (∑ v ∈ (patternsSupport (I := Offset T) (J := ↥P)),
          F v * (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).1.pos)).mass v) +
        3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * Real.log N) ^ (2 * T.card + 1) := by
  let U := patternsSupport (I := Offset T) (J := ↥P)
  let A := U.filter (fun v => core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ))
  let actual := (arithmeticPrimePatternsLaw N Q T P s hS).mass
  let reference := (referencePrimePatternsLaw T P
    (fun p => (hP p.val p.property).1.pos)).mass
  let R : ℝ := 3 * (Q : ℝ) * N ^ (-3 / 4 : ℝ) * Real.log N ^ (T.card + 1)
  have hN2 : Real.exp 2 ≤ N :=
    (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 6)).trans hN
  have hN0 : 0 < N := (Real.exp_pos 6).trans_le hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg
    ((Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 6)).trans hN)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have htruncate (a : (↥P → Offset T → ℕ) → ℝ) :
      (∑ v ∈ A, F v * a v) = ∑ v ∈ U, F v * a v := by
    apply sum_subset (filter_subset _ _)
    intro v hv hvA
    have hbig : N ^ (1 / 2 : ℝ) < core (fun p : ↥P => (p.val : ℝ)) v := by
      apply lt_of_not_ge
      intro hle
      exact hvA (mem_filter.mpr ⟨hv, hle⟩)
    rw [hcut v hv hbig, zero_mul]
  have hatom (v : ↥P → Offset T → ℕ) (hv : v ∈ A) :
      |actual v - reference v| ≤ (Real.exp (-100 * (k : ℝ)) / 2) * reference v + R := by
    exact rad_atom_probability_relative N z w Q k u S T P s hS hQ hk hu hN hNQ hz
      hlevel hw hSw hT hTk hTS hP v
      ((mem_patterns_support_iff v).mp (mem_filter.mp hv).1)
  have hh := weighted_relative_atom_comparison A actual reference F
    (Real.exp (-100 * (k : ℝ)) / 2) R (fun v _ => hF v) hR hatom
  simp only [htruncate actual, htruncate reference] at hh
  have hcard : (A.card : ℝ) ≤ N ^ (1 / 2 : ℝ) * (2 * Real.log N) ^ T.card :=
    small_prime_patterns_card_paper T P (fun p hp => (hP p hp).1) N hN2
  have herror : (A.card : ℝ) * R ≤
      3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * Real.log N) ^ (2 * T.card + 1) := by
    exact (mul_le_mul_of_nonneg_right hcard hR).trans
      (small_atoms_absolute_error N Q T.card hN2)
  exact hh.trans (add_le_add le_rfl herror)

#print axioms rad_atom_count_relative
#print axioms rad_atom_probability_relative
#print axioms rad_small_test_relative
#print axioms rad_core_le_of_site_le

end LambertDigits.Resonance.ZeroBlocks

end 
end KernelAtoms

section RelativeKernelLaws

/-!
# The two actual core laws, with relative error

The left law is the uniform arithmetic sample in the original residue
class. The right law has independent Bernoulli indicators at every prime
and site. Only the arithmetic and residue laws are rewritten as sums over
the categorical support; the Bernoulli expectation is always complete.
-/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.ModelLargeAtoms LambertDigits.Sieve.RelativeSieve

set_option backward.isDefEq.respectTransparency false

theorem mean_eq_weighted_sum_of_support {A : Type} (p : DiscreteDistribution A)
    (U : Finset A) (hp : ∀ a, a ∉ U → p.mass a = 0) (F : A → ℝ) :
    p.mean F = ∑ a ∈ U, F a * p.mass a := by
  unfold DiscreteDistribution.mean
  rw [tsum_eq_sum (s := U) (fun a ha => by rw [hp a ha, zero_mul])]
  exact sum_congr rfl (fun a _ => mul_comm _ _)

/-- Bonferroni's order-zero term is exact; the corresponding statement is used only at positive rank.
-/
theorem rad_bernoulli_test_empty
    (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hSample : (probe N Q s).Nonempty) (hpos : ∀ p : P, 0 < p.val)
    (hT : T.card = 0) (F : (↥P → Offset T → ℕ) → ℝ) :
    (arithmeticPrimePatternsLaw N Q T P s hSample).mean F =
      (primeIndependentBernoulli T P hpos).mean F := by
  have hTempty : T = ∅ := card_eq_zero.mp hT
  subst T
  letI : IsEmpty (Offset (∅ : Finset ℕ)) :=
    ⟨fun t => (Finset.notMem_empty t.val) t.property⟩
  have h := LambertDigits.Arithmetic.Model.DiscreteDistribution.eq_of_subsingleton
    (arithmeticPrimePatternsLaw N Q ∅ P s hSample)
    (primeIndependentBernoulli ∅ P hpos)
  exact congrArg (fun p => p.mean F) h

/-- The quantitative small-core comparison with both literal laws. Every
sieve-level, offset, core-cut and normalization hypothesis is displayed. -/
theorem rad_bernoulli_test_relative
    (N z : ℝ) (w Q k u S : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hSample : (probe N Q s).Nonempty)
    (hQ : 0 < Q) (hk : 1 ≤ k) (hu : 480 * k + 16 ≤ u)
    (hN : Real.exp 6 ≤ N) (hNQ : 2 * (Q : ℝ) ≤ N) (hz : 1 ≤ z)
    (hlevel : z ≤ N ^ ((u : ℝ)⁻¹))
    (hw : max (4 * (k : ℝ)) sieveThreshold ≤ (w : ℝ)) (hSw : S < w)
    (hT : 0 < T.card) (hTk : T.card ≤ 2 * k) (hTS : ∀ j ∈ T, j ≤ S)
    (hP : ∀ p ∈ P, p.Prime ∧ w < p ∧ (p : ℝ) ≤ z ∧ p.Coprime Q)
    (F : (↥P → Offset T → ℕ) → ℝ) (hF : ∀ v, 0 ≤ F v ∧ F v ≤ 1)
    (hcut : ∀ v ∈ (patternsSupport (I := Offset T) (J := ↥P)),
      N ^ (1 / 2 : ℝ) < core (fun p : ↥P => (p.val : ℝ)) v → F v = 0) :
    |(arithmeticPrimePatternsLaw N Q T P s hSample).mean F -
      (primeIndependentBernoulli T P (fun p => (hP p.val p.property).1.pos)).mean F| ≤
        Real.exp (-100 * (k : ℝ)) *
          (primeIndependentBernoulli T P (fun p => (hP p.val p.property).1.pos)).mean F +
        8 * (k : ℝ) ^ 2 / (w : ℝ) +
        3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * Real.log N) ^ (2 * T.card + 1) := by
  have hpos : ∀ p : P, 0 < p.val := fun p => (hP p.val p.property).1.pos
  have hPr : ∀ p ∈ P,
      p.Prime ∧ (w : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ z ∧ p.Coprime Q := by
    intro p hp
    exact ⟨(hP p hp).1, by exact_mod_cast (hP p hp).2.1, (hP p hp).2.2⟩
  have hdiam : ∀ p ∈ P, ∀ i ∈ T, ∀ j ∈ T, |(i : ℝ) - j| < (p : ℝ) := by
    intro p hp i hi j hj
    have hiS : (i : ℝ) ≤ S := by exact_mod_cast hTS i hi
    have hjS : (j : ℝ) ≤ S := by exact_mod_cast hTS j hj
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hSp : (S : ℝ) < p := by exact_mod_cast hSw.trans (hP p hp).2.1
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hactual := mean_eq_weighted_sum_of_support
    (arithmeticPrimePatternsLaw N Q T P s hSample) patternsSupport
    (arithmetic_prime_patterns_mass_zero_outside N Q T P s hSample hdiam) F
  have hreference := mean_eq_weighted_sum_of_support
    (referencePrimePatternsLaw T P hpos) patternsSupport
    (reference_prime_patterns_mass_zero_outside T P hpos hdiam) F
  have hrel := rad_small_test_relative N z (w : ℝ) Q k u S T P s hSample
    hQ hk hu hN hNQ hz hlevel hw (by exact_mod_cast hSw) hT hTk hTS hPr F hF hcut
  rw [← hactual, ← hreference] at hrel
  have hw0 : 0 < w := lt_of_le_of_lt (Nat.zero_le S) hSw
  have htv := prime_reference_bernoulli_test_le T P hpos hdiam hw0
    (fun p hp => (hP p hp).2.1) F hF
  have hε0 : 0 ≤ Real.exp (-100 * (k : ℝ)) / 2 := by positivity
  have hε1 : Real.exp (-100 * (k : ℝ)) / 2 ≤ 1 := by
    have hh := Real.exp_le_one_iff.mpr
      (show -100 * (k : ℝ) ≤ 0 by
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))])
    linarith
  have hcombined := relative_comparison_after_absolute_transfer hε0 hrel htv
  have hcollision := core_collision_allowance hTk hε1
    (show (0 : ℝ) < w by exact_mod_cast hw0)
  have hmean : 0 ≤ (primeIndependentBernoulli T P hpos).mean F := by
    unfold DiscreteDistribution.mean
    exact tsum_nonneg (fun v => mul_nonneg
      ((primeIndependentBernoulli T P hpos).nonneg v) (hF v).1)
  have hεle : Real.exp (-100 * (k : ℝ)) / 2 ≤ Real.exp (-100 * (k : ℝ)) := by
    linarith [Real.exp_pos (-100 * (k : ℝ))]
  have hmain := mul_le_mul_of_nonneg_right hεle hmean
  exact hcombined.trans (by linarith)

#print axioms rad_bernoulli_test_relative
end LambertDigits.Resonance.ZeroBlocks

end 
end RelativeKernelLaws

section BernoulliIndependence

/-!
# Exact site independence of the full Bernoulli array

The prime-wise construction used in the TV comparison is transposed into
independent sites. Arbitrary observations of a site's whole prime vector
remain independent, including its core together with its prime count.
The count law is identified with the literal Bool-Bernoulli law of Step 5.
-/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelBandMoments

set_option backward.isDefEq.respectTransparency false

variable {I J : Type} [Fintype I] [Fintype J]

theorem independentBernoulliArray_transpose (q : J → ℝ)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) :
    (independentBernoulliArray (I := I) q hq0 hq1).image
      (fun v i j => v j i) =
        productLaw (fun _i : I =>
          finiteProduct (fun j : J => natBernoulli (q j) (hq0 j) (hq1 j))) := by
  unfold independentBernoulliArray independentBernoulliRow
  simp_rw [← product_law_nat_eq]
  exact product_law_image_transposition
    (fun j (_i : I) => natBernoulli (q j) (hq0 j) (hq1 j))

/-- This is the full joint law of arbitrary site observations. In
particular, no core truncation is imposed when asserting independence. -/
theorem independentBernoulliArray_site_observations {A : Type}
    (q : J → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (f : I → (J → ℕ) → A) :
    (independentBernoulliArray (I := I) q hq0 hq1).image
      (fun v i => f i (fun j => v j i)) =
        productLaw (fun i : I =>
          (finiteProduct (fun j : J => natBernoulli (q j) (hq0 j) (hq1 j))).image
            (f i)) := by
  calc
    _ = ((independentBernoulliArray (I := I) q hq0 hq1).image
        (fun v i j => v j i)).image (fun v i => f i (v i)) := by
      rw [image_composition]
    _ = _ := by
      rw [independentBernoulliArray_transpose, product_law_image_components]

theorem natBernoulliProduct_eq_bool_image (q : J → ℝ)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) :
    finiteProduct (fun j : J => natBernoulli (q j) (hq0 j) (hq1 j)) =
      (LambertDigits.Arithmetic.Model.ModelBandMoments.product q hq0 hq1).image
        (fun z j => if z j then (1 : ℕ) else 0) := by
  unfold LambertDigits.Arithmetic.Model.ModelBandMoments.product
  rw [product_law_image_components
    (fun j : J => LambertDigits.Arithmetic.Model.ModelBandMoments.bernoulli (q j) (hq0 j) (hq1 j))
    (fun (_j : J) (b : Bool) => if b then (1 : ℕ) else 0),
    ← product_law_nat_eq]
  congr 1
  funext j
  exact natBernoulli_eq_bool_image (q j) (hq0 j) (hq1 j)

theorem bool_sum_eq_hits_number (z : J → Bool) :
    (∑ j : J, if z j then (1 : ℕ) else 0) = hitsNumber z := by
  change (∑ j : J, if z j = true then (1 : ℕ) else 0) =
    (univ.filter (fun j => z j = true)).card
  rw [← sum_filter]
  simp

theorem natBernoulli_sum_law_eq_countLaw (q : J → ℝ)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) :
    (finiteProduct (fun j : J => natBernoulli (q j) (hq0 j) (hq1 j))).image
      (fun v => ∑ j, v j) = bernoulliCountLaw q hq0 hq1 := by
  rw [natBernoulliProduct_eq_bool_image, image_composition]
  unfold bernoulliCountLaw
  congr 1
  funext z
  exact bool_sum_eq_hits_number z

/-- Every site's count has precisely the same previously constructed
Bernoulli-count law, and the entire family is jointly independent. -/
theorem independentBernoulliArray_count_law (q : J → ℝ)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) :
    (independentBernoulliArray (I := I) q hq0 hq1).image
      (fun v i => ∑ j, v j i) =
        productLaw (fun _i : I => bernoulliCountLaw q hq0 hq1) := by
  have h := independentBernoulliArray_site_observations q hq0 hq1
    (fun (_i : I) (v : J → ℕ) => ∑ j, v j)
  simpa only [natBernoulli_sum_law_eq_countLaw] using h

#print axioms independentBernoulliArray_site_observations
#print axioms natBernoulli_sum_law_eq_countLaw
#print axioms independentBernoulliArray_count_law
end LambertDigits.Resonance.ZeroBlocks

end 
end BernoulliIndependence

section BernoulliAtomBridge

/-!
# The Bool count law and the original subset atom are the same law

The bridge is the literal bijection between Bool-valued prime vectors and
subsets of the prime set. Both the number of selected primes and every
individual product mass are preserved. Thus the original atom bound applies
to the actual count law used by the independent Bernoulli array.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelBandMoments
open LambertDigits.Digits.Foundation.Resonant

set_option backward.isDefEq.respectTransparency false

def boolPrimeSubset (P : Finset ℕ) (z : P → Bool) : Finset ℕ :=
  (hitsSet z).map ⟨fun p : P => p.val, Subtype.val_injective⟩

theorem boolPrimeSubset_subset (P : Finset ℕ) (z : P → Bool) :
    boolPrimeSubset P z ⊆ P := by
  intro n hn
  obtain ⟨p, _hp, rfl⟩ := mem_map.mp hn
  exact p.property

@[simp] theorem mem_boolPrimeSubset (P : Finset ℕ) (z : P → Bool) (p : P) :
    p.val ∈ boolPrimeSubset P z ↔ z p = true := by
  change p.val ∈ (hitsSet z).map _ ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have hqp' : q = p := Subtype.ext hqp
    subst q
    exact (mem_filter.mp hq).2
  · intro hp
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩

@[simp] theorem boolPrimeSubset_card (P : Finset ℕ) (z : P → Bool) :
    (boolPrimeSubset P z).card = hitsNumber z := by
  simp only [boolPrimeSubset, card_map, hitsNumber]

theorem boolPrimeSubset_injective (P : Finset ℕ) :
    Function.Injective (boolPrimeSubset P) := by
  intro z z' h
  funext p
  have hmem : (p.val ∈ boolPrimeSubset P z) ↔ p.val ∈ boolPrimeSubset P z' := by
    rw [h]
  have hb : z p = true ↔ z' p = true := by
    simpa only [mem_boolPrimeSubset] using hmem
  cases hz : z p <;> cases hz' : z' p <;> simp_all

theorem boolPrimeSubset_surjective (P : Finset ℕ) (d : Finset ℕ) (hd : d ⊆ P) :
    ∃ z : P → Bool, boolPrimeSubset P z = d := by
  let z : P → Bool := fun p => decide (p.val ∈ d)
  refine ⟨z, ?_⟩
  ext n
  constructor
  · intro hn
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
    have hz := (mem_filter.mp hp).2
    change p.val ∈ d
    simpa only [z, decide_eq_true_eq] using hz
  · intro hn
    apply mem_map.mpr
    refine ⟨⟨n, hd hn⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    simpa only [z, decide_eq_true_eq] using hn

private theorem bernoulliLawWeight_eq_prod_ite (q : ℕ → ℝ)
    {P d : Finset ℕ} (hd : d ⊆ P) :
    bernoulliLawWeight q P d =
      ∏ p ∈ P, if p ∈ d then q p else 1 - q p := by
  have hy : P.filter (fun p => p ∈ d) = d := by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hd h, h⟩⟩
  have hn : P.filter (fun p => p ∉ d) = P \ d := by
    ext p
    simp only [mem_filter, mem_sdiff]
  unfold bernoulliLawWeight
  rw [prod_ite, hy, hn]

/-- The literal mass of a Bool vector equals the original subset product mass. -/
theorem bool_prime_product_mass (q : ℕ → ℝ) (P : Finset ℕ)
    (hq0 : ∀ p : P, 0 ≤ q p) (hq1 : ∀ p : P, q p ≤ 1)
    (z : P → Bool) :
    (product (fun p : P => q p) hq0 hq1).mass z =
      bernoulliLawWeight q P (boolPrimeSubset P z) := by
  calc
    _ = ∏ p : P, if p.val ∈ boolPrimeSubset P z then q p else 1 - q p := by
      rw [product_mass]
      apply prod_congr rfl
      intro p _hp
      simp only [bernoulliMass, mem_boolPrimeSubset]
    _ = ∏ p ∈ P, if p ∈ boolPrimeSubset P z then q p else 1 - q p :=
      prod_coe_sort P (fun p : ℕ =>
        if p ∈ boolPrimeSubset P z then q p else 1 - q p)
    _ = _ := (bernoulliLawWeight_eq_prod_ite q (boolPrimeSubset_subset P z)).symm

/-- Exact equality of the two full count laws, for every finite set and
every admissible success-probability profile. Empty sets are included. -/
theorem bernoulli_count_law_mass_eq_bernoulli_law_atom
    (q : ℕ → ℝ) (P : Finset ℕ)
    (hq0 : ∀ p : P, 0 ≤ q p) (hq1 : ∀ p : P, q p ≤ 1) (k : ℕ) :
    (bernoulliCountLaw (fun p : P => q p) hq0 hq1).mass k =
      bernoulliLawAtom q P k := by
  letI : DecidableEq ↥P := Classical.decEq _
  rw [bernoulli_count_law_mass, bernoulliLawAtom, sum_filter]
  apply sum_bij (fun z _hz => boolPrimeSubset P z)
  · intro z _hz
    exact mem_powerset.mpr (boolPrimeSubset_subset P z)
  · intro z _hz z' _hz' h
    exact boolPrimeSubset_injective P h
  · intro d hd
    obtain ⟨z, hz⟩ := boolPrimeSubset_surjective P d (mem_powerset.mp hd)
    exact ⟨z, mem_univ _, hz⟩
  · intro z _hz
    rw [boolPrimeSubset_card, bool_prime_product_mass]

/-- The prime count is exactly the atom controlled by the original
inverse-square-root theorem. No new distribution or atom bound is assumed. -/
theorem prime_bernoulli_count_law_mass_eq_bernoulli_atom
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (k : ℕ) :
    (primeBernoulliCountLaw P hP).mass k = bernoulliAtom P k := by
  unfold primeBernoulliCountLaw
  have h := bernoulli_count_law_mass_eq_bernoulli_law_atom
    (fun p => 1 / (p : ℝ)) P
    (fun p => by positivity)
    (fun p => (div_le_one (by exact_mod_cast (hP p.val p.property).pos)).mpr
      (by exact_mod_cast (hP p.val p.property).one_lt.le)) k
  simpa only [one_div, bernoulliLawAtom, bernoulliLawWeight,
    bernoulliAtom, bernoulliWeight] using h

#print axioms bernoulli_count_law_mass_eq_bernoulli_law_atom
#print axioms prime_bernoulli_count_law_mass_eq_bernoulli_atom

end LambertDigits.Resonance.ZeroBlocks

end 
end BernoulliAtomBridge

section ActiveBernoulliAtoms

/-!
# Full Bernoulli count law on an arbitrary active-prime subset

The original inverse-square-root atom theorem is already uniform in its
finite set of primes. This file supplies the active-subset specialization
and normalization needed to use the same law in the residue-class averages.
The atom constant 6 is sufficient: only the eventual vanishing of the
largest short-window probability is used in the resonance proof.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Digits.Foundation.Resonant

theorem bernoulliLawAtom_sum_range (q : ℕ → ℝ) (P : Finset ℕ) :
    (∑ k ∈ range (P.card + 1), bernoulliLawAtom q P k) = 1 := by
  calc
    _ = ∑ d ∈ P.powerset, bernoulliLawWeight q P d := by
      unfold bernoulliLawAtom
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      have hcard : d.card ≤ P.card := card_le_card (mem_powerset.mp hd)
      simp only [sum_ite_eq, mem_range, Nat.lt_succ_iff, hcard, if_true]
    _ = 1 := sum_bernoulliLawWeight q P

theorem bernoulliAtom_sum_range (P : Finset ℕ) :
    (∑ k ∈ range (P.card + 1), bernoulliAtom P k) = 1 :=
  bernoulliLawAtom_sum_range (fun p => (p : ℝ)⁻¹) P

theorem bernoulliAtom_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (k : ℕ) :
    0 ≤ bernoulliAtom P k := by
  exact sum_nonneg (fun _ _ => bernoulliWeight_nonneg hP)

/-- The prime-square tail remains valid after retaining only active primes. -/
theorem active_prime_square_sum_le_half {P : Finset ℕ} {T z : ℕ}
    (hT : 2 ≤ T) (hP : P ⊆ middleWindow T z) :
    (∑ p ∈ P, ((p : ℝ)⁻¹) ^ 2) ≤ 1 / 2 := by
  have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT
  calc
    _ ≤ ∑ p ∈ middleWindow T z, ((p : ℝ)⁻¹) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => sq_nonneg _)
    _ ≤ 1 / (T : ℝ) := by
      simpa only [one_div, inv_pow] using prime_square_tail_le (T := T) (z := z) (by omega)
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hTr

/-- No all-prime Mertens assumption is present. Any active subset with
the displayed reciprocal-sum lower bound has the required atom estimate. -/
theorem active_bernoulliAtom_le_six_div_sqrt {P : Finset ℕ} {T z : ℕ}
    (hT : 2 ≤ T) (hP : P ⊆ middleWindow T z)
    {lam : ℝ} (hlam : 4 ≤ lam)
    (hmean : lam / 2 ≤ ∑ p ∈ P, (p : ℝ)⁻¹) (k : ℕ) :
    bernoulliAtom P k ≤ 6 / Real.sqrt lam := by
  have hq : ∀ p ∈ P, 0 ≤ (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 1 / 2 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (mem_filter.mp (hP hp)).2.two_le
    refine ⟨by positivity, ?_⟩
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp2
  exact bernoulliLawAtom_le_six_div_sqrt (fun p => (p : ℝ)⁻¹) P hq
    (active_prime_square_sum_le_half hT hP) hlam hmean k

/-- The actual buffered-hit probability is bounded by the number of
admissible counts times the largest full-law atom. -/
theorem finiteHitKernel_range_le_atom
    (cap t r width Δ : ℕ) (ρ : ℕ → ℝ) (E h : ℕ → ℕ) (j a : ℕ)
    (hr : 0 < r) (atom : ℝ) (hatom0 : 0 ≤ atom)
    (hatom : ∀ k ∈ range (cap + 1), ρ k ≤ atom) :
    finiteHitKernel (range (cap + 1)) ρ t r width Δ E h j a ≤
      ((width + h a + r * Δ : ℕ) : ℝ) * atom := by
  change (∑ k ∈ aHitRanks cap t (E a) r j width (h a) Δ, ρ k) ≤ _
  calc
    _ ≤ ∑ _k ∈ aHitRanks cap t (E a) r j width (h a) Δ, atom := by
      apply sum_le_sum
      intro k hk
      exact hatom k (mem_filter.mp hk).1
    _ = ((aHitRanks cap t (E a) r j width (h a) Δ).card : ℝ) * atom := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast aHitRanks_card_le cap t (E a) r j width (h a) Δ hr) hatom0

theorem supportedFiniteHitKernel_range_le_atom
    (cap t r width Δ : ℕ) (ρ : ℕ → ℝ) (alive : ℕ → Prop)
    (E h : ℕ → ℕ) (j a : ℕ) (hr : 0 < r)
    (atom : ℝ) (hatom0 : 0 ≤ atom)
    (hatom : ∀ k ∈ range (cap + 1), ρ k ≤ atom) :
    supportedFiniteHitKernel (range (cap + 1)) ρ t r width Δ alive E h j a ≤
      ((width + h a + r * Δ : ℕ) : ℝ) * atom := by
  by_cases ha : alive a
  · simpa only [supportedFiniteHitKernel, if_pos ha] using
      finiteHitKernel_range_le_atom cap t r width Δ ρ E h j a hr atom hatom0 hatom
  · simp only [supportedFiniteHitKernel, if_neg ha]
    exact mul_nonneg (Nat.cast_nonneg _) hatom0

theorem mean_activeBernoulli_hit_le
    (P J : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (Q t r width Δ : ℕ)
    (alive : ℕ → Prop) (E h : ℕ → ℕ) (H : ℝ)
    (hQ : 0 < Q) (ht : 0 < t)
    (halive : ∀ a, alive (a + Q) ↔ alive a)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a)
    (hH : (1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ)) ≤ H) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J,
      supportedFiniteHitKernel (range (P.card + 1)) (bernoulliAtom P)
        t r width Δ alive E h j (a + j)) ≤
      supportResidueProportion Q alive * (((width : ℝ) + r * Δ) / t) + H / t + 1 := by
  exact mean_supportedFiniteHitKernel_le_of_height_mean
    (range (P.card + 1)) J (bernoulliAtom P) Q t r width Δ alive E h H
    (fun k _ => bernoulliAtom_nonneg P (fun p hp => (hP p hp).one_lt.le) k)
    (bernoulliAtom_sum_range P).le hQ ht halive hE hh hH

theorem mean_activeBernoulli_tail_le_one
    (P J : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (Q t r width Δ : ℕ) (c : ℝ)
    (alive : ℕ → Prop) (E h : ℕ → ℕ)
    (hQ : 0 < Q) (hc : 2 ≤ c) (ht : 0 < t)
    (halive : ∀ a, alive (a + Q) ↔ alive a)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J,
      supportedFiniteTailKernel (range (P.card + 1)) (bernoulliAtom P)
        c t r width Δ alive E h j (a + j)) ≤ 1 := by
  exact mean_supportedFiniteTailKernel_le_one
    (range (P.card + 1)) J (bernoulliAtom P) Q t r width Δ c alive E h
    (fun k _ => bernoulliAtom_nonneg P (fun p hp => (hP p hp).one_lt.le) k)
    (bernoulliAtom_sum_range P).le hQ hc ht halive hE hh

#print axioms bernoulliAtom_sum_range
#print axioms active_bernoulliAtom_le_six_div_sqrt
#print axioms supportedFiniteHitKernel_range_le_atom
#print axioms mean_activeBernoulli_hit_le
#print axioms mean_activeBernoulli_tail_le_one

end LambertDigits.Resonance.ZeroBlocks

end 
end ActiveBernoulliAtoms

section ActiveWindowScales

/-!
# The actual active-prime mean in the resonant window

The mean is first identified with the difference of the two active
reciprocal sums from the coefficient-class definition. At the paper's
cutoff floor(exp(sqrt(log(log N)))) the lower endpoint is negligible.
Thus the same parameter κ·log(log N) can be used in the
Bernoulli atom bound, without assuming a separate local limit law.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Resonance.ZeroBlocks

/-- The literal active primes in the real interval `(w,z]`. -/
def activePrimeWindow (P : Set ℕ) (w : ℕ) (z : ℝ) : Finset ℕ :=
  ((⌊z⌋₊).primesLE.filter (fun p => p ∈ P)).filter (fun p => w < p)

theorem mem_activePrimeWindow (P : Set ℕ) (w p : ℕ) (z : ℝ) :
    p ∈ activePrimeWindow P w z ↔
      p.Prime ∧ p ∈ P ∧ w < p ∧ p ≤ ⌊z⌋₊ := by
  simp only [activePrimeWindow, mem_filter, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.1.2, h.1.2, h.2, h.1.1.1⟩,
    fun h => ⟨⟨⟨h.2.2.2, h.1⟩, h.2.1⟩, h.2.2.1⟩⟩

/-- This is an exact finite-sum identity, including a floor at the real
upper endpoint; no limiting density is used in the identity. -/
theorem activePrimeWindow_sum_eq_difference (P : Set ℕ) (w : ℕ) (z : ℝ)
    (hwz : (w : ℝ) ≤ z) :
    (∑ p ∈ activePrimeWindow P w z, (p : ℝ)⁻¹) =
      activePrimeReciprocalSum P z - activePrimeReciprocalSum P (w : ℝ) := by
  let A := (⌊z⌋₊).primesLE.filter (fun p => p ∈ P)
  let D := w.primesLE.filter (fun p => p ∈ P)
  have hwfloor : w ≤ ⌊z⌋₊ := Nat.le_floor hwz
  have hlow : A.filter (fun p => p ≤ w) = D := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpA, hpw⟩ := mem_filter.mp hp
      obtain ⟨hpz, hpP⟩ := mem_filter.mp hpA
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨hpw, (Nat.mem_primesLE.mp hpz).2⟩, hpP⟩
    · intro hp
      obtain ⟨hpw, hpP⟩ := mem_filter.mp hp
      obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpw
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hle.trans hwfloor, hprime⟩, hpP⟩, hle⟩
  have hsum := sum_filter_add_sum_filter_not A (fun p => p ≤ w)
    (fun p => (p : ℝ)⁻¹)
  rw [hlow] at hsum
  simp only [not_le] at hsum
  change (∑ p ∈ D, (p : ℝ)⁻¹) +
    (∑ p ∈ activePrimeWindow P w z, (p : ℝ)⁻¹) = ∑ p ∈ A, (p : ℝ)⁻¹ at hsum
  unfold activePrimeReciprocalSum
  rw [Nat.floor_natCast]
  change (∑ p ∈ activePrimeWindow P w z, (p : ℝ)⁻¹) =
    (∑ p ∈ A, (p : ℝ)⁻¹) - ∑ p ∈ D, (p : ℝ)⁻¹
  linarith

/-- The exact finite active set used at scale N. -/
def resonanceActiveWindow (P : Set ℕ) (u : ℝ) (N : ℕ) : Finset ℕ :=
  activePrimeWindow P (resonanceSmallCutoff N) ((N : ℝ) ^ (1 / u))

private theorem log_log_smallCutoff_le_quarter {N : ℕ}
    (hlam : 16 ≤ paperLogScale N) (hw : 2 ≤ resonanceSmallCutoff N) :
    Real.log (Real.log (resonanceSmallCutoff N : ℝ)) ≤ paperLogScale N / 4 := by
  have hwR : (1 : ℝ) < resonanceSmallCutoff N := by
    exact_mod_cast (show 1 < resonanceSmallCutoff N by omega)
  have hlogw : 0 < Real.log (resonanceSmallCutoff N : ℝ) := Real.log_pos hwR
  have hupper := (exponentialSqrtCutoff_bounds
    (x := paperLogScale N) (by linarith)).2
  have hlogupper : Real.log (resonanceSmallCutoff N : ℝ) ≤
      Real.sqrt (paperLogScale N) := by
    have hh := Real.log_le_log (by linarith : (0 : ℝ) < resonanceSmallCutoff N) hupper
    simpa only [resonanceSmallCutoff, Real.log_exp] using hh
  have hsqrt : (4 : ℝ) ≤ Real.sqrt (paperLogScale N) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hsq := Real.sq_sqrt (show 0 ≤ paperLogScale N by linarith)
  have hsmall : Real.sqrt (paperLogScale N) ≤ paperLogScale N / 4 := by
    nlinarith
  have hloglog := Real.log_le_log hlogw hlogupper
  have hlogroot := Real.log_le_sub_one_of_pos
    (show 0 < Real.sqrt (paperLogScale N) by linarith)
  linarith

/-- The active Mertens assumption itself supplies the mean hypothesis of
the existing atom theorem, with λ replaced by κ·log(log N). -/
theorem active_window_mean_eventually (P : Set ℕ) (κ u : ℝ)
    (hκ : 0 < κ) (hu : 0 < u) (hM : ActiveMertens P κ) :
    ∀ᶠ N : ℕ in atTop,
      4 ≤ κ * paperLogScale N ∧
      (κ * paperLogScale N) / 2 ≤
        ∑ p ∈ resonanceActiveWindow P u N, (p : ℝ)⁻¹ := by
  obtain ⟨C, _hC, hM⟩ := hM
  have hzlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / u)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hu)).comp tendsto_natCast_atTop_atTop
  have hwlim : Tendsto (fun N : ℕ => (resonanceSmallCutoff N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp resonanceSmallCutoff_tendsto_atTop
  filter_upwards [hzlim.eventually hM, hwlim.eventually hM,
    resonanceSmallCutoff_le_rpow_eventually (one_div_pos.mpr hu),
    resonanceSmallCutoff_tendsto_atTop.eventually_ge_atTop 2,
    paperLogScale_tendsto_atTop.eventually_ge_atTop 16,
    paperLogScale_tendsto_atTop.eventually_ge_atTop (4 / κ),
    paperLogScale_tendsto_atTop.eventually_ge_atTop (4 * (κ * Real.log u + 2 * C) / κ),
    eventually_ge_atTop (2 : ℕ)]
    with N hz hw hcut hw2 hlam hlam4 hconstant hN2
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNr
  have hlogz : Real.log (Real.log ((N : ℝ) ^ (1 / u))) =
      paperLogScale N - Real.log u := by
    change Real.log (Real.log ((N : ℝ) ^ (1 / u))) =
      Real.log (Real.log (N : ℝ)) - Real.log u
    rw [Real.log_rpow (by linarith : (0 : ℝ) < N),
      show (1 / u) * Real.log (N : ℝ) = Real.log (N : ℝ) / u by ring,
      Real.log_div hlogN.ne' hu.ne']
  have hzlower := (abs_le.mp hz).1
  rw [hlogz] at hzlower
  have hwupper := (abs_le.mp hw).2
  have hlogw := mul_le_mul_of_nonneg_left
    (log_log_smallCutoff_le_quarter hlam hw2) hκ.le
  have hconst : κ * Real.log u + 2 * C ≤ κ * paperLogScale N / 4 := by
    have hh := (div_le_iff₀ hκ).mp hconstant
    nlinarith
  refine ⟨?_, ?_⟩
  · have hh := (div_le_iff₀ hκ).mp hlam4
    nlinarith
  · rw [resonanceActiveWindow, activePrimeWindow_sum_eq_difference P _ _ hcut]
    nlinarith

theorem MStarData.active_window_mean_eventually {a : ℕ} (d : MStarData a)
    {u : ℝ} (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop,
      4 ≤ d.κ₀ * paperLogScale N ∧
      (d.κ₀ * paperLogScale N) / 2 ≤
        ∑ p ∈ resonanceActiveWindow d.P₀ u N, (p : ℝ)⁻¹ :=
  LambertDigits.Resonance.ZeroBlocks.active_window_mean_eventually d.P₀ d.κ₀ u d.κ₀_pos hu d.active_mertens

#print axioms activePrimeWindow_sum_eq_difference
#print axioms active_window_mean_eventually
#print axioms MStarData.active_window_mean_eventually

end LambertDigits.Resonance.ZeroBlocks

end 
end ActiveWindowScales

section ClassJensen

/-!
# Actual class averaging with the prefactor from Step 4

Only the bounded exponential term is replaced by a uniform residue
average. The exceptional event is averaged with the exact class sizes,
so its global mass is paid exactly once. The bound is homogeneous in
the nonnegative prefactor κ; in the paper κ is one third.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Digits.Foundation.Resonant

/-- The literal AP/Jensen step with the positive main prefactor retained.
No conditional bound on the exceptional set is assumed. -/
theorem dyadic_event_lower_scaled_jensen
    {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (G : Finset ℕ) (hG : G ⊆ range Q) (U : ℕ → ℝ)
    (A Bad : ℕ → Prop) [DecidablePred A] [DecidablePred Bad]
    (κ p moment err : ℝ) (hκ : 0 ≤ κ) (hp : 0 < p)
    (hmoment0 : 0 ≤ moment) (herr : 0 ≤ err)
    (hU : ∀ a ∈ range Q, 0 ≤ U a)
    (hmass : p ≤ (G.card : ℝ) / Q)
    (hmoment : (1 / (Q : ℝ)) * (∑ a ∈ range Q, U a) ≤ moment)
    (hclass : ∀ a ∈ G, κ * Real.exp (-U a) - err -
      apMean N Q a (fun n => if Bad n then 1 else 0) ≤
        apMean N Q a (fun n => if A n then 1 else 0)) :
    κ * p * Real.exp (-moment / p) - err - κ * (Q : ℝ) / N -
      dyadicMean N (fun n => if Bad n then 1 else 0) ≤
        dyadicMean N (fun n => if A n then 1 else 0) := by
  let w : ℕ → ℝ := fun a => ((apClass N Q a).card : ℝ) / N
  let V : ℕ → ℝ := fun a => if a ∈ G then κ * Real.exp (-U a) else 0
  have hpoint (a : ℕ) : V a - err -
      apMean N Q a (fun n => if Bad n then 1 else 0) ≤
        apMean N Q a (fun n => if A n then 1 else 0) := by
    by_cases ha : a ∈ G
    · simpa only [V, if_pos ha] using hclass a ha
    · have hb : 0 ≤ apMean N Q a (fun n => if Bad n then (1 : ℝ) else 0) :=
        apMean_nonneg (fun n _ => by split_ifs <;> norm_num)
      have ha0 : 0 ≤ apMean N Q a (fun n => if A n then (1 : ℝ) else 0) :=
        apMean_nonneg (fun n _ => by split_ifs <;> norm_num)
      simp only [V, if_neg ha]
      linarith
  have hweights : (∑ a ∈ range Q, w a) = 1 := by
    have hs := sum_apClasses (N := N) hQ (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, two_mul,
      Nat.add_sub_cancel_left] at hs
    unfold w
    rw [← sum_div, hs, div_self (by exact_mod_cast hN.ne')]
  have hsum := sum_le_sum (fun a (_ha : a ∈ range Q) =>
    mul_le_mul_of_nonneg_left (hpoint a) (show 0 ≤ w a by unfold w; positivity))
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hweights, one_mul] at hsum
  have ha := dyadicMean_eq_weighted_classes (N := N) hQ
    (fun n => if A n then (1 : ℝ) else 0)
  have hb := dyadicMean_eq_weighted_classes (N := N) hQ
    (fun n => if Bad n then (1 : ℝ) else 0)
  change _ = ∑ a ∈ range Q, w a * _ at ha hb
  rw [← ha, ← hb] at hsum
  change (∑ a ∈ range Q, w a * V a) - err -
    dyadicMean N (fun n => if Bad n then (1 : ℝ) else 0) ≤
      dyadicMean N (fun n => if A n then (1 : ℝ) else 0) at hsum
  have hV : ∀ a ∈ range Q, |V a| ≤ κ := by
    intro a ha
    by_cases hg : a ∈ G
    · dsimp only [V]
      rw [if_pos hg, abs_mul, abs_of_nonneg hκ, abs_of_pos (Real.exp_pos _)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by linarith [hU a ha])) hκ
    · simpa only [V, if_neg hg, abs_zero] using hκ
  have hclose := weighted_ap_classes_close_uniform hN hQ V hκ hV
  have hlower := (abs_le.mp hclose).1
  have hfilter : (range Q).filter (fun a => a ∈ G) = G := by
    ext a
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hG h, h⟩⟩
  have hVsum : (∑ a ∈ range Q, V a) = κ * ∑ a ∈ G, Real.exp (-U a) := by
    unfold V
    rw [← sum_filter, hfilter, ← mul_sum]
  have hGmoment : (∑ a ∈ G, (1 / (Q : ℝ)) * U a) ≤ moment := by
    rw [← mul_sum]
    apply le_trans _ hmoment
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hG (fun a ha _ => hU a ha)) (by positivity)
  have hGmass : p ≤ ∑ _a ∈ G, (1 / (Q : ℝ)) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one_div] using hmass
  have hj := mul_le_mul_of_nonneg_left
    (finite_jensen_lower G (fun _ => 1 / (Q : ℝ)) U p moment
      (fun _ _ => by positivity) hp hmoment0 hGmass hGmoment) hκ
  rw [← mul_sum] at hj
  have hscaled : κ * ((1 / (Q : ℝ)) * ∑ a ∈ G, Real.exp (-U a)) =
      (1 / (Q : ℝ)) * ∑ a ∈ range Q, V a := by
    rw [hVsum]
    ring
  rw [hscaled] at hj
  change -((Q : ℝ) * κ / N) ≤ (∑ a ∈ range Q, w a * V a) -
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, V a) at hlower
  have hmain : κ * p * Real.exp (-moment / p) - κ * (Q : ℝ) / N ≤
      ∑ a ∈ range Q, w a * V a := by
    simp only [neg_div] at hj ⊢
    have htransfer : (1 / (Q : ℝ)) * (∑ a ∈ range Q, V a) -
        ((Q : ℝ) * κ / N) ≤ ∑ a ∈ range Q, w a * V a := by
      have hh := add_le_add_right hlower ((1 / (Q : ℝ)) * (∑ a ∈ range Q, V a))
      convert hh using 1 <;> ring
    calc
      _ = κ * (p * Real.exp (-(moment / p))) - ((Q : ℝ) * κ / N) := by ring
      _ ≤ (1 / (Q : ℝ)) * (∑ a ∈ range Q, V a) - ((Q : ℝ) * κ / N) :=
        sub_le_sub_right hj _
      _ ≤ _ := htransfer
  have htotal := sub_le_sub_right (sub_le_sub_right hmain err)
    (dyadicMean N (fun n => if Bad n then (1 : ℝ) else 0))
  convert htotal.trans hsum using 1 <;> first | ring | congr 1

#print axioms dyadic_event_lower_scaled_jensen

end LambertDigits.Resonance.ZeroBlocks

end 
end ClassJensen

#check @LambertDigits.Resonance.ZeroBlocks.resonance_sieve_application

#check @LambertDigits.Resonance.ZeroBlocks.categorical_bernoulli_totalvariation_exact

#check @LambertDigits.Resonance.ZeroBlocks.prime_reference_bernoulli_test_le

#check @LambertDigits.Resonance.ZeroBlocks.rad_small_test_relative

#check @LambertDigits.Resonance.ZeroBlocks.rad_bernoulli_test_relative

#check @LambertDigits.Resonance.ZeroBlocks.independentBernoulliArray_site_observations

#check @LambertDigits.Resonance.ZeroBlocks.independentBernoulliArray_count_law

#check @LambertDigits.Resonance.ZeroBlocks.bernoulli_count_law_mass_eq_bernoulli_law_atom

#check @LambertDigits.Resonance.ZeroBlocks.dyadic_event_lower_scaled_jensen

#print axioms LambertDigits.Resonance.ZeroBlocks.resonance_sieve_application
