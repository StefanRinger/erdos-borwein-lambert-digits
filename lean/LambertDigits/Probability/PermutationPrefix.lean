import LambertDigits.Probability.PermutationSource
import Mathlib.Order.Interval.Finset.Fin

/-!
# Exact prefix probabilities of a uniform permutation

Swapping two unread values preserves each prefix fiber. Normalization
therefore gives exactly 1/(q-n) as the conditional mass of every unread value.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

/-- The values already read before time n. -/
def permutationRead {q : ℕ} (n : ℕ) (x : Fin q → Fin q) : Finset (Fin q) :=
  (univ.filter (fun j : Fin q => j.val < n)).image x

@[simp] theorem mem_permutation_read {q n : ℕ} {x : Fin q → Fin q} {z : Fin q} :
    z ∈ permutationRead n x ↔ ∃ j, j.val < n ∧ x j = z := by
  simp [permutationRead]

theorem permutation_read_card {q n : ℕ} (hn : n < q) (x : Fin q → Fin q)
    (hx : Function.Injective x) : (permutationRead n x).card = n := by
  rw [permutationRead, card_image_of_injective _ hx]
  have hs : (univ.filter (fun j : Fin q => j.val < n)) = Iio (⟨n, hn⟩ : Fin q) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_Iio]
    rfl
  rw [hs, Fin.card_Iio]

theorem permutation_value_unread {q n : ℕ} (i : Fin q) (hni : n ≤ i.val)
    (x : Fin q → Fin q) (hx : Function.Injective x) : x i ∉ permutationRead n x := by
  rintro h
  obtain ⟨j, hj, hji⟩ := mem_permutation_read.mp h
  have he := hx hji
  subst j
  exact (Nat.not_lt_of_ge hni) hj

/-- Swapping unread values leaves the observed prefix fiber unchanged. -/
theorem permutation_prefix_swap {q n : ℕ} (x : Fin q → Fin q) (a b : Fin q)
    (ha : a ∉ permutationRead n x) (hb : b ∉ permutationRead n x)
    (σ : Equiv.Perm (Fin q)) :
    equalTo n x (fun j => Equiv.swap a b (σ j)) ↔ equalTo n x σ := by
  have hfix (j : Fin q) (hj : j.val < n) : Equiv.swap a b (x j) = x j := by
    apply Equiv.swap_apply_of_ne_of_ne
    · exact fun h => ha (mem_permutation_read.mpr ⟨j, hj, h⟩)
    · exact fun h => hb (mem_permutation_read.mpr ⟨j, hj, h⟩)
  constructor
  · intro h j hj
    have he := congrArg (Equiv.swap a b) (h j hj)
    simpa only [hfix j hj, Equiv.swap_apply_self] using he
  · intro h j hj
    dsimp only
    rw [← h j hj, hfix j hj]

/-- The conditional mass of any coordinate value not yet revealed. -/
def permutationRate {q : ℕ} (n : ℕ) (i : Fin q) (x : Fin q → Fin q) (z : Fin q) : ℝ :=
  conditionalExpectation (permutationLaw q).mass n
    (fun y => if y i = z then 1 else 0) x

theorem permutation_rate_fiber {q : ℕ} (n : ℕ) (i : Fin q) (x : Fin q → Fin q) (z : Fin q) :
    permutationRate n i x z =
      (∑ σ : Equiv.Perm (Fin q),
        if equalTo n x σ then (if σ i = z then (1 : ℝ) else 0) else 0) /
      ((univ.filter (fun σ : Equiv.Perm (Fin q) => equalTo n x σ)).card : ℝ) := by
  exact conditional_expectation_equal_image
    (fun σ : Equiv.Perm (Fin q) => (σ : Fin q → Fin q)) n
    (fun y => if y i = z then 1 else 0) x

/-- All unread values have the same mass in the same prefix fiber. -/
theorem permutation_rate_equal {q n : ℕ} (i : Fin q) (x : Fin q → Fin q) (a b : Fin q)
    (ha : a ∉ permutationRead n x) (hb : b ∉ permutationRead n x) :
    permutationRate n i x a = permutationRate n i x b := by
  let E : Equiv.Perm (Equiv.Perm (Fin q)) :=
    { toFun := fun σ => σ.trans (Equiv.swap a b)
      invFun := fun σ => σ.trans (Equiv.swap a b)
      left_inv := by intro σ; ext j; simp
      right_inv := by intro σ; ext j; simp }
  rw [permutation_rate_fiber, permutation_rate_fiber]
  congr 1
  symm
  apply Fintype.sum_equiv E
  intro σ
  dsimp only [E, Equiv.coe_fn_mk, Equiv.trans_apply]
  change (if equalTo n x σ then (if σ i = b then (1 : ℝ) else 0) else 0) =
    (if equalTo n x (fun j => Equiv.swap a b (σ j)) then
      (if Equiv.swap a b (σ i) = a then 1 else 0) else 0)
  have hp := permutation_prefix_swap x a b ha hb σ
  have hz : Equiv.swap a b (σ i) = a ↔ σ i = b := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  simp only [hp, hz]

/-- A previously revealed value cannot reappear at a later site. -/
theorem permutation_rate_read_zero {q n : ℕ} (i : Fin q) (hni : n ≤ i.val)
    (x : Fin q → Fin q) (z : Fin q) (hz : z ∈ permutationRead n x) :
    permutationRate n i x z = 0 := by
  obtain ⟨j, hj, hxj⟩ := mem_permutation_read.mp hz
  rw [permutation_rate_fiber]
  have hsum : (∑ σ : Equiv.Perm (Fin q),
      if equalTo n x σ then (if σ i = z then (1 : ℝ) else 0) else 0) = 0 := by
    apply sum_eq_zero
    intro σ _
    by_cases hp : equalTo n x σ
    · have hn : σ i ≠ z := by
        intro hzi
        have he : σ j = σ i := (hp j hj).symm.trans (hxj.trans hzi.symm)
        have hji := σ.injective he
        subst j
        exact (Nat.not_lt_of_ge hni) hj
      simp [hp, hn]
    · simp [hp]
  rw [hsum, zero_div]

/-- Conditional coordinate masses sum to one on each positive fiber. -/
theorem permutationRate_sum {q n : ℕ} (i : Fin q) (x : Fin q → Fin q)
    (hx : (permutationLaw q).mass x ≠ 0) : ∑ z, permutationRate n i x z = 1 := by
  unfold permutationRate
  rw [← conditional_expectation_sum (permutationLaw q).mass n univ
    (fun z y => if y i = z then 1 else 0)]
  have hf : (fun y : Fin q → Fin q => ∑ z, if y i = z then (1 : ℝ) else 0) =
      (fun _ => 1) := by funext y; simp
  rw [hf]
  exact conditional_expectation_predictable n (fun _ => 1) (predictable.constant n 1)
    (prefix_mass_pos (permutationLaw q).nonneg n hx).ne'

/-- The exact conditional uniform distribution on the q-n still free values. -/
theorem permutation_conditional_indicator {q n : ℕ} (i : Fin q) (hni : n ≤ i.val)
    (x : Fin q → Fin q) (hx : (permutationLaw q).mass x ≠ 0) (z : Fin q) :
    permutationRate n i x z =
      if z ∈ permutationRead n x then 0 else 1 / ((q - n : ℕ) : ℝ) := by
  have hxi := ((permutation_law_ne_zero_iff q x).mp hx).injective
  have hnq : n < q := hni.trans_lt i.isLt
  have hxn : x i ∉ permutationRead n x := permutation_value_unread i hni x hxi
  let T := univ \ permutationRead n x
  have hT : T.card = q - n := by
    dsimp only [T]
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin,
      permutation_read_card hnq x hxi]
  have hsum : (∑ z, permutationRate n i x z) =
      (T.card : ℝ) * permutationRate n i x (x i) := by
    calc
      _ = ∑ z ∈ T, permutationRate n i x z := by
        symm
        apply sum_subset (subset_univ _)
        intro z _ hz
        have hseen : z ∈ permutationRead n x := by simpa only [T, mem_sdiff, mem_univ, true_and, not_not] using hz
        exact permutation_rate_read_zero i hni x z hseen
      _ = ∑ z ∈ T, permutationRate n i x (x i) := by
        apply sum_congr rfl
        intro z hz
        exact permutation_rate_equal i x z (x i) (mem_sdiff.mp hz).2 hxn
      _ = _ := by simp
  have hqn : ((q - n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hnq).ne'
  have hmass : permutationRate n i x (x i) = 1 / ((q - n : ℕ) : ℝ) := by
    rw [hT, permutationRate_sum i x hx] at hsum
    apply (eq_div_iff hqn).mpr
    nlinarith
  by_cases hz : z ∈ permutationRead n x
  · rw [if_pos hz]
    exact permutation_rate_read_zero i hni x z hz
  · rw [if_neg hz, permutation_rate_equal i x z (x i) hz hxn, hmass]

/-- The site row used in the core: zero on original values, 1/(q-i) on new values. -/
theorem permutation_conditional_row {q : ℕ} (i : Fin q) (x : Fin q → Fin q)
    (hx : (permutationLaw q).mass x ≠ 0) (z : Fin q) :
    conditionalRow (permutationLaw q).mass (permutationReference q) i x z =
      if z ∈ permutationRead i.val x then 0 else 1 / ((q - i.val : ℕ) : ℝ) := by
  have he := conditional_expectation_row (permutationReference q) i
    (fun _ u => if u = z then (1 : ℝ) else 0)
    (fun u => predictable.constant i.val _)
    (prefix_mass_pos (permutationLaw q).nonneg i.val hx).ne'
  have he' : permutationRate i.val i x z =
      conditionalRow (permutationLaw q).mass (permutationReference q) i x z := by
    simpa only [permutationRate, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] using he
  rw [← he']
  exact permutation_conditional_indicator i le_rfl x hx z

/-- Every site value is unconditionally uniform despite full dependence. -/
theorem permutation_coordinate_uniform {q : ℕ} (i z : Fin q) :
    expectation (permutationLaw q).mass (fun x => if x i = z then 1 else 0) =
      1 / (q : ℝ) := by
  let x : Fin q → Fin q := fun j => j
  have hx : (permutationLaw q).mass x ≠ 0 :=
    (permutation_law_ne_zero_iff q x).mpr Function.bijective_id
  have h := permutation_conditional_indicator i (Nat.zero_le i.val) x hx z
  have he : permutationRate 0 i x z =
      expectation (permutationLaw q).mass (fun y => if y i = z then 1 else 0) := by
    simp only [permutationRate, conditionalExpectation, equal_to_zero, if_true,
      prefix_mass_zero, (permutationLaw q).sum_eq_one, div_one, expectation]
  rw [he] at h
  simpa [permutationRead] using h

#print axioms permutation_conditional_row
#print axioms permutation_coordinate_uniform

end LambertDigits.Probability
