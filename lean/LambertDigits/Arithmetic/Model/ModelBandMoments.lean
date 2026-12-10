import LambertDigits.Arithmetic.Model.ModelProductCoupling
import LambertDigits.Arithmetic.Model.ModelBonferroni
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Actual Bernoulli bands and their binomial moments

The independent Bernoulli product is
constructed as a normalized discrete distribution. The binomial moment
formula is an equality for the actual hit count, not an additional
model assumption. Empty coordinate sets and k=0 are allowed.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelBandMoments

set_option backward.isDefEq.respectTransparency false

def bernoulliMass (q : ℝ) (b : Bool) : ℝ := if b = true then q else 1 - q

theorem bernoulli_mass_has_sum (q : ℝ) : HasSum (bernoulliMass q) 1 := by
  have h : (∑ b : Bool, bernoulliMass q b) = 1 := by
    simp [bernoulliMass]
  simpa only [h] using hasSum_fintype (bernoulliMass q)

def bernoulli (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : DiscreteDistribution Bool where
  mass := bernoulliMass q
  nonneg := by intro b; unfold bernoulliMass; split_ifs <;> linarith
  sum := bernoulli_mass_has_sum q

def product {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) : DiscreteDistribution (I → Bool) :=
  DiscreteDistribution.productLaw (fun i => bernoulli (q i) (hq0 i) (hq1 i))

@[simp] theorem product_mass {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (z : I → Bool) :
    (product q hq0 hq1).mass z = ∏ i, bernoulliMass (q i) (z i) := rfl

def expectation {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ z, (product q hq0 hq1).mass z * f z

/-- The full finite independence formula for arbitrary tests. -/
theorem expectation_coordinate_product {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (f : I → Bool → ℝ) :
    expectation q hq0 hq1 (fun z => ∏ i, f i (z i)) =
      ∏ i, (q i * f i true + (1 - q i) * f i false) := by
  unfold expectation
  simp only [product_mass, ← Finset.prod_mul_distrib]
  have h := Finset.prod_univ_sum (fun _ : I => (univ : Finset Bool))
    (fun i b => bernoulliMass (q i) b * f i b)
  simpa only [Fintype.piFinset_univ, Fintype.sum_bool, bernoulliMass,
    Bool.false_eq_true, if_false, if_true] using h.symm

def sharedTrue {I : Type} (s : Finset I) (z : I → Bool) : ℝ :=
  if ∀ i ∈ s, z i = true then 1 else 0

theorem shared_true_prod {I : Type} [Fintype I] (s : Finset I) (z : I → Bool) :
    sharedTrue s z = ∏ i, (if i ∈ s → z i = true then (1 : ℝ) else 0) := by
  simp [sharedTrue, Fintype.prod_boole]

theorem expectation_shared_true {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (s : Finset I) :
    expectation q hq0 hq1 (sharedTrue s) = ∏ i ∈ s, q i := by
  have h := expectation_coordinate_product q hq0 hq1
    (fun i b => if i ∈ s → b = true then (1 : ℝ) else 0)
  have he : (fun z : I → Bool => ∏ i, (if i ∈ s → z i = true then (1 : ℝ) else 0)) =
      sharedTrue s := by funext z; exact (shared_true_prod s z).symm
  rw [he] at h
  rw [h, ← Finset.prod_ite_mem_eq s q]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases his : i ∈ s <;> simp [his]

def hitsSet {I : Type} [Fintype I] (z : I → Bool) : Finset I :=
  univ.filter (fun i => z i = true)

def hitsNumber {I : Type} [Fintype I] (z : I → Bool) : ℕ :=
  (hitsSet z).card

/-- A selection of k true coordinates is exactly a subset of the hits. -/
theorem choose_hits_eq_sum {I : Type} [Fintype I] (z : I → Bool) (k : ℕ) :
    ((hitsNumber z).choose k : ℝ) =
      ∑ s ∈ (univ : Finset I).powersetCard k, sharedTrue s z := by
  have hset : (hitsSet z).powersetCard k =
      ((univ : Finset I).powersetCard k).filter (fun s => ∀ i ∈ s, z i = true) := by
    ext s
    simp [Finset.mem_powersetCard, hitsSet, Finset.subset_iff, and_comm]
  have hc := congrArg Finset.card hset
  rw [Finset.card_powersetCard] at hc
  calc
    _ = ((((univ : Finset I).powersetCard k).filter
        (fun s => ∀ i ∈ s, z i = true)).card : ℝ) := by exact_mod_cast hc
    _ = _ := by
      rw [Finset.natCast_card_filter]
      apply Finset.sum_congr rfl
      intro s hs
      by_cases h : ∀ i ∈ s, z i = true <;> simp [sharedTrue, h]

/-- The exact actual binomial moment formula of the independent band. -/
theorem binomialMoment_eq {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (k : ℕ) :
    expectation q hq0 hq1 (fun z => ((hitsNumber z).choose k : ℝ)) =
      ∑ s ∈ (univ : Finset I).powersetCard k, ∏ i ∈ s, q i := by
  unfold expectation
  simp_rw [choose_hits_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  exact expectation_shared_true q hq0 hq1 s

/-- The elementary symmetric sum of a finite coordinate set. -/
def elementaryBandSum {I : Type} (s : Finset I) (q : I → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, q i

theorem elementary_sum_insert_succ {I : Type} (s : Finset I) (q : I → ℝ)
    (a : I) (ha : a ∉ s) (k : ℕ) :
    elementaryBandSum (insert a s) q (k + 1) =
      elementaryBandSum s q (k + 1) + q a * elementaryBandSum s q k := by
  classical
  have hnot (t : Finset I) (ht : t ∈ s.powersetCard k) : a ∉ t :=
    fun hat => ha ((Finset.mem_powersetCard.mp ht).1 hat)
  have hd : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro t ht him
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp him
    exact ha ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self a u))
  have hinj : ∀ t ∈ s.powersetCard k, ∀ u ∈ s.powersetCard k,
      insert a t = insert a u → t = u := by
    intro t ht u hu heq
    have he := congrArg (fun v : Finset I => v.erase a) heq
    simpa only [Finset.erase_insert (hnot t ht), Finset.erase_insert (hnot u hu)] using he
  unfold elementaryBandSum
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hd,
    Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  exact Finset.prod_insert (hnot t ht)

/-- The factorial majorant is established without an additional probabilistic input. -/
theorem elementary_sum_le {I : Type} (s : Finset I) (q : I → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (k : ℕ) :
    elementaryBandSum s q k ≤ (∑ i ∈ s, q i) ^ k / (k.factorial : ℝ) := by
  classical
  revert hq
  induction s using Finset.induction_on generalizing k with
  | empty =>
      intro hq
      cases k with
      | zero => simp [elementaryBandSum]
      | succ k =>
          have he : (∅ : Finset I).powersetCard (k + 1) = ∅ :=
            Finset.powersetCard_eq_empty.mpr (by simp)
          simp [elementaryBandSum, he]
  | @insert a s ha ih =>
      intro hq
      have hqa := hq a (Finset.mem_insert_self a s)
      have hqs : ∀ i ∈ s, 0 ≤ q i := fun i hi => hq i (Finset.mem_insert_of_mem hi)
      have hsum0 : 0 ≤ ∑ i ∈ s, q i := Finset.sum_nonneg hqs
      cases k with
      | zero => simp [elementaryBandSum]
      | succ k =>
          rw [elementary_sum_insert_succ s q a ha k, Finset.sum_insert ha]
          have hf0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
          have hf1 : (0 : ℝ) < (k + 1).factorial := by exact_mod_cast Nat.factorial_pos (k + 1)
          have h0 := (le_div_iff₀ hf0).mp (ih k hqs)
          have h1 := (le_div_iff₀ hf1).mp (ih (k + 1) hqs)
          have hb := pow_add_mul_le_add_pow hsum0
            (show 0 ≤ 2 * (∑ i ∈ s, q i) + q a by positivity) (k + 1)
          apply (le_div_iff₀ hf1).mpr
          calc
            _ = elementaryBandSum s q (k + 1) * ((k + 1).factorial : ℝ) +
                ((k + 1 : ℕ) : ℝ) * q a * (elementaryBandSum s q k * (k.factorial : ℝ)) := by
                  rw [Nat.factorial_succ, Nat.cast_mul]
                  ring
            _ ≤ (∑ i ∈ s, q i) ^ (k + 1) +
                ((k + 1 : ℕ) : ℝ) * q a * (∑ i ∈ s, q i) ^ k :=
                  add_le_add h1 (mul_le_mul_of_nonneg_left h0 (by positivity))
            _ ≤ ((∑ i ∈ s, q i) + q a) ^ (k + 1) := by
                  simpa only [Nat.add_sub_cancel_right, mul_assoc, mul_left_comm, mul_comm] using hb
            _ = _ := by rw [add_comm]

theorem binomialMoment_le {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (k : ℕ) :
    expectation q hq0 hq1 (fun z => ((hitsNumber z).choose k : ℝ)) ≤
      (∑ i, q i) ^ k / (k.factorial : ℝ) := by
  rw [binomialMoment_eq]
  exact elementary_sum_le univ q (fun i _ => hq0 i) k

theorem hits_number_eq_zero_iff {I : Type} [Fintype I] (z : I → Bool) :
    hitsNumber z = 0 ↔ ∀ i, z i = false := by
  simp [hitsNumber, hitsSet, Finset.filter_eq_empty_iff]

/-- The actual void probability of the independent band. -/
theorem expectation_zero {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    expectation q hq0 hq1 (fun z => ModelBonferroni.zeroIndicator (hitsNumber z)) =
      ∏ i, (1 - q i) := by
  have h := expectation_coordinate_product q hq0 hq1
    (fun _ b => if b = false then (1 : ℝ) else 0)
  have he : (fun z : I → Bool => ∏ i, (if z i = false then (1 : ℝ) else 0)) =
      (fun z => ModelBonferroni.zeroIndicator (hitsNumber z)) := by
    funext z
    simp [Fintype.prod_boole, ModelBonferroni.zeroIndicator, hits_number_eq_zero_iff]
  rw [he] at h
  simpa using h

/-- The elementary pointwise form of log(1-q)≥-2q, without a boundary logarithm. -/
theorem exp_neg_two_le_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hqh : q ≤ 1 / 2) :
    Real.exp (-(2 * q)) ≤ 1 - q := by
  have hq1 : 0 ≤ 1 - q := by linarith
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * q)) hq1
  have hprod : 1 ≤ (1 - q) * Real.exp (2 * q) := by
    nlinarith [mul_nonneg hq0 (show 0 ≤ 1 - 2 * q by linarith)]
  rw [Real.exp_neg, ← one_div]
  exact (div_le_iff₀ (Real.exp_pos (2 * q))).mpr hprod

theorem zero_product_lower {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hqh : ∀ i, q i ≤ 1 / 2) :
    Real.exp (-2 * ∑ i, q i) ≤ ∏ i, (1 - q i) := by
  have he : -2 * (∑ i, q i) = ∑ i, -(2 * q i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => Real.exp_nonneg _)
    (fun i _ => exp_neg_two_le_one_sub (hq0 i) (hqh i))

/-- Expected even Bonferroni sums lie between V and V plus the
    explicitly controlled binomial moment. -/
theorem expectation_u_bounds {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (k : ℕ) (hk : Even k) :
    (∏ i, (1 - q i)) ≤
        expectation q hq0 hq1 (fun z => ModelBonferroni.U k (hitsNumber z)) ∧
      expectation q hq0 hq1 (fun z => ModelBonferroni.U k (hitsNumber z)) ≤
        (∏ i, (1 - q i)) + (∑ i, q i) ^ k / (k.factorial : ℝ) := by
  have hl : expectation q hq0 hq1 (fun z => ModelBonferroni.zeroIndicator (hitsNumber z)) ≤
      expectation q hq0 hq1 (fun z => ModelBonferroni.U k (hitsNumber z)) := by
    apply Finset.sum_le_sum
    intro z hz
    exact mul_le_mul_of_nonneg_left
      (sub_nonneg.mp (ModelBonferroni.U_error_bounds k (hitsNumber z) hk).1)
      ((product q hq0 hq1).nonneg z)
  have hu : expectation q hq0 hq1 (fun z => ModelBonferroni.U k (hitsNumber z)) ≤
      expectation q hq0 hq1 (fun z => ModelBonferroni.zeroIndicator (hitsNumber z)) +
        expectation q hq0 hq1 (fun z => ((hitsNumber z).choose k : ℝ)) := by
    unfold expectation
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z hz
    have h := mul_le_mul_of_nonneg_left
      (ModelBonferroni.U_error_bounds k (hitsNumber z) hk).2
      ((product q hq0 hq1).nonneg z)
    nlinarith
  rw [expectation_zero] at hl hu
  exact ⟨hl, hu.trans (add_le_add (le_refl _) (binomialMoment_le q hq0 hq1 k))⟩

/-- The literal relative band estimate with an upper intensity M≥Σqᵢ. -/
theorem expectation_u_relative {I : Type} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hqh : ∀ i, q i ≤ 1 / 2)
    (M : ℝ) (hM : (∑ i, q i) ≤ M) (k : ℕ) (hk : Even k) :
    (∏ i, (1 - q i)) ≤
        expectation q hq0 (fun i => (hqh i).trans (by norm_num))
          (fun z => ModelBonferroni.U k (hitsNumber z)) ∧
      expectation q hq0 (fun i => (hqh i).trans (by norm_num))
          (fun z => ModelBonferroni.U k (hitsNumber z)) ≤
        (∏ i, (1 - q i)) * (1 + Real.exp (2 * M) * M ^ k / (k.factorial : ℝ)) := by
  have hq1 : ∀ i, q i ≤ 1 := fun i => (hqh i).trans (by norm_num)
  have hU := expectation_u_bounds q hq0 hq1 k hk
  have hsum0 : 0 ≤ ∑ i, q i := Finset.sum_nonneg (fun i _ => hq0 i)
  have hM0 : 0 ≤ M := hsum0.trans hM
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hpow : (∑ i, q i) ^ k / (k.factorial : ℝ) ≤ M ^ k / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hsum0 hM k) hf.le
  have hV : Real.exp (-2 * M) ≤ ∏ i, (1 - q i) :=
    (Real.exp_le_exp.mpr (by linarith)).trans (zero_product_lower q hq0 hqh)
  have hVe := mul_le_mul_of_nonneg_right hV (Real.exp_nonneg (2 * M))
  have he : Real.exp (-2 * M) * Real.exp (2 * M) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [he] at hVe
  have hcost := mul_le_mul_of_nonneg_right hVe
    (div_nonneg (pow_nonneg hM0 k) hf.le)
  refine ⟨hU.1, ?_⟩
  calc
    _ ≤ (∏ i, (1 - q i)) + M ^ k / (k.factorial : ℝ) :=
      hU.2.trans (add_le_add (le_refl _) hpow)
    _ ≤ (∏ i, (1 - q i)) +
        ((∏ i, (1 - q i)) * Real.exp (2 * M)) * (M ^ k / (k.factorial : ℝ)) := by
          simpa only [one_mul] using add_le_add (le_refl (∏ i, (1 - q i))) hcost
    _ = _ := by ring

#print axioms bernoulli_mass_has_sum
#print axioms expectation_coordinate_product
#print axioms binomialMoment_eq
#print axioms binomialMoment_le
#print axioms zero_product_lower
#print axioms expectation_u_bounds
#print axioms expectation_u_relative

end LambertDigits.Arithmetic.Model.ModelBandMoments
