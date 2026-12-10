import LambertDigits.Foundations.Canonical.Resonance_Geometry.Events

/-!
# The literal unmarked and marked core tests

The single-site law below is the full Bernoulli prime vector.  Its finite
observation remembers the selected prime subset, including every collision
between distinct sites.  The exact arithmetic tests use the very same H/V
as the deterministic decomposition in `Events`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.Geometry
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.ModelLargeAtoms LambertDigits.Arithmetic.Model.ModelOnePrime

set_option backward.isDefEq.respectTransparency false

/-- A complete prime subset at one Bernoulli site. -/
def primeSubsetLaw (P : Finset ℕ) (hpos : ∀ p : P, 0 < p.val) :
    DiscreteDistribution (Finset ↥P) :=
  (finiteProduct (fun p : P => natBernoulli (p.val : ℝ)⁻¹
    (inv_nonneg.mpr (Nat.cast_nonneg _)) (by
      have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast hpos p
      simpa only [one_div, inv_one] using
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp))).image
    (fun v => univ.filter (fun p => v p = 1))

/-- Product of the selected primes. The empty subset has product one. -/
def siteCore (P : Finset ℕ) (D : Finset ↥P) : ℕ := ∏ p ∈ D, p.val

/-- Finite observations preserve the full Bernoulli law, without core truncation. -/
theorem primeSubsetLaw_independent (T P : Finset ℕ)
    (hpos : ∀ p : P, 0 < p.val) :
    (primeIndependentBernoulli T P hpos).image
      (fun v t => patternsPrimeFiber T P v t) =
      productLaw (fun _ : Offset T => primeSubsetLaw P hpos) := by
  exact independentBernoulliArray_site_observations
    (fun p : P => (p.val : ℝ)⁻¹)
    (fun p => inv_nonneg.mpr (Nat.cast_nonneg _))
    (fun p => by
      have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast hpos p
      simpa only [one_div, inv_one] using
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp)
    (fun (_ : Offset T) v => univ.filter (fun p => v p = 1))

/-- The selected subset cardinality has the full Bernoulli count law. -/
theorem primeSubsetLaw_card_law (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (primeSubsetLaw P (fun p => (hP p.val p.property).pos)).image Finset.card =
      primeBernoulliCountLaw P hP := by
  unfold primeSubsetLaw
  rw [natBernoulliProduct_eq_bool_image, image_composition, image_composition]
  unfold primeBernoulliCountLaw bernoulliCountLaw
  simp only [one_div]
  congr 1
  funext z
  simp only [LambertDigits.Arithmetic.Model.ModelBandMoments.hitsNumber]
  congr 1
  ext p
  cases hp : z p <;> simp [LambertDigits.Arithmetic.Model.ModelBandMoments.hitsSet, hp]

/-- Exact finite expectation after observing the cardinality of a prime subset. -/
theorem primeSubsetLaw_card_expectation (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (G : ℕ → ℝ) :
    (∑ D : Finset ↥P,
      (primeSubsetLaw P (fun p => (hP p.val p.property).pos)).mass D * G D.card) =
      ∑ κ ∈ range (P.card + 1), LambertDigits.Digits.Foundation.Resonant.bernoulliAtom P κ * G κ := by
  have hm (κ : ℕ) : LambertDigits.Digits.Foundation.Resonant.bernoulliAtom P κ =
      ∑ D : Finset ↥P, if D.card = κ then
        (primeSubsetLaw P (fun p => (hP p.val p.property).pos)).mass D else 0 := by
    rw [← prime_bernoulli_count_law_mass_eq_bernoulli_atom P hP κ,
      ← primeSubsetLaw_card_law P hP, image_mass, tsum_fintype]
    apply sum_congr rfl
    intro D hD
    split_ifs <;> rfl
  simp_rw [hm, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  have hcard : D.card < P.card + 1 := by
    have hle := Finset.card_le_univ D
    simpa only [Fintype.card_coe] using Nat.lt_succ_of_le hle
  simp [ite_mul, mem_range, hcard, eq_comm]

/-- Every selected site receives its literal local factor. -/
def familyTest (T P : Finset ℕ) (F : ℕ → Finset ↥P → ℝ)
    (v : ↥P → Offset T → ℕ) : ℝ :=
  ∏ j : Offset T, F j.val (patternsPrimeFiber T P v j)

theorem familyTest_bounds (T P : Finset ℕ) (F : ℕ → Finset ↥P → ℝ)
    (hF : ∀ j ∈ T, ∀ D, 0 ≤ F j D ∧ F j D ≤ 1)
    (v : ↥P → Offset T → ℕ) :
    0 ≤ familyTest T P F v ∧ familyTest T P F v ≤ 1 := by
  constructor
  · exact prod_nonneg (fun j _ => (hF j.val j.property _).1)
  · exact prod_le_one₀ (fun j _ => (hF j.val j.property _).1)
      (fun j _ => (hF j.val j.property _).2)

/-- Exact multiplication of the complete single-site expectations. -/
theorem familyTest_model_mean (T P : Finset ℕ)
    (hpos : ∀ p : P, 0 < p.val) (F : ℕ → Finset ↥P → ℝ) :
    (primeIndependentBernoulli T P hpos).mean (familyTest T P F) =
      ∏ j ∈ T, ∑ D : Finset ↥P, (primeSubsetLaw P hpos).mass D * F j D := by
  have h := mean_image_fintype (primeIndependentBernoulli T P hpos)
    (fun v t => patternsPrimeFiber T P v t)
    (fun z => ∏ j : Offset T, F j.val (z j))
  rw [primeSubsetLaw_independent] at h
  change _ = (primeIndependentBernoulli T P hpos).mean (familyTest T P F) at h
  rw [← h]
  calc
    _ = ∑ z : Offset T → Finset ↥P,
        ∏ j : Offset T, (primeSubsetLaw P hpos).mass (z j) * F j.val (z j) := by
      apply sum_congr rfl
      intro z hz
      exact (prod_mul_distrib).symm
    _ = ∏ j : Offset T,
        ∑ D : Finset ↥P, (primeSubsetLaw P hpos).mass D * F j.val D :=
      (Fintype.prod_sum (fun (j : Offset T) (D : Finset ↥P) =>
        (primeSubsetLaw P hpos).mass D * F j.val D)).symm
    _ = _ := Finset.prod_coe_sort T (fun j =>
      ∑ D : Finset ↥P, (primeSubsetLaw P hpos).mass D * F j D)

/-- An arithmetic pattern mean is exactly the uniform mean on its actual class. -/
theorem familyTest_arithmetic_mean (N : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hSample : (probe N Q s).Nonempty)
    (F : ℕ → Finset ↥P → ℝ) :
    (arithmeticPrimePatternsLaw N Q T P s hSample).mean (familyTest T P F) =
      ∑ n ∈ probe N Q s,
        (1 / ((probe N Q s).card : ℝ)) * familyTest T P F (primePatterns T P n) := by
  let obs := fun v : ↥P → Offset T → ℕ => fun j => patternsPrimeFiber T P v j
  let g := fun z : Offset T → Finset ↥P => ∏ j : Offset T, F j.val (z j)
  have h₁ := mean_image_fintype
    (arithmeticPrimePatternsLaw N Q T P s hSample) obs g
  have h₂ := mean_image_fintype (uniformFinsetLaw (probe N Q s) hSample)
    (fun n => obs (primePatterns T P n)) g
  rw [arithmeticPrimePatternsLaw, image_composition] at h₁
  have heq :
      (arithmeticPrimePatternsLaw N Q T P s hSample).mean (familyTest T P F) =
        (uniformFinsetLaw (probe N Q s) hSample).mean
          (fun n => familyTest T P F (primePatterns T P n)) := h₁.symm.trans h₂
  rw [heq]
  unfold DiscreteDistribution.mean
  rw [tsum_eq_sum (s := probe N Q s)]
  · apply sum_congr rfl
    intro n hn
    simp only [uniform_finset_law_mass, if_pos hn]
  · intro n hn
    simp only [uniform_finset_law_mass, if_neg hn, zero_mul]

/-- The per-site cutoff implies the product cutoff used by the relative sieve.
The premise is required only on its actual zero/unit-row support. -/
theorem familyTest_cut (N θ : ℝ) (T P : Finset ℕ) (hN : 1 ≤ N)
    (F : ℕ → Finset ↥P → ℝ)
    (hcut : ∀ j ∈ T, ∀ D, F j D ≠ 0 → (siteCore P D : ℝ) ≤ N ^ θ)
    (hdegree : (T.card : ℝ) * θ ≤ 1 / 2)
    (v : ↥P → Offset T → ℕ) (hv : v ∈ patternsSupport)
    (hbig : N ^ (1 / 2 : ℝ) < core (fun p : ↥P => (p.val : ℝ)) v) :
    familyTest T P F v = 0 := by
  by_contra hne
  have hsite (j : Offset T) : (patternsProduct T P v j : ℝ) ≤ N ^ θ := by
    apply hcut j.val j.property (patternsPrimeFiber T P v j)
    intro hz
    exact hne (Finset.prod_eq_zero (mem_univ j) hz)
  exact (not_le_of_gt hbig)
    (rad_core_le_of_site_le N θ T P hN v (mem_patterns_support_iff v |>.mp hv)
      hsite hdegree)

/-- Common finite tuple comparison, retaining the complete Bernoulli expectation. -/
theorem familyTest_relative
    (N z θ : ℝ) (w Q k u S : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hSample : (probe N Q s).Nonempty)
    (hQ : 0 < Q) (hk : 1 ≤ k) (hu : 480 * k + 16 ≤ u)
    (hN : Real.exp 6 ≤ N) (hNQ : 2 * (Q : ℝ) ≤ N) (hz : 1 ≤ z)
    (hlevel : z ≤ N ^ ((u : ℝ)⁻¹))
    (hw : max (4 * (k : ℝ)) LambertDigits.Sieve.RelativeSieve.sieveThreshold ≤ (w : ℝ)) (hSw : S < w)
    (hT : 0 < T.card) (hTk : T.card ≤ 2 * k) (hTS : ∀ j ∈ T, j ≤ S)
    (hP : ∀ p ∈ P, p.Prime ∧ w < p ∧ (p : ℝ) ≤ z ∧ p.Coprime Q)
    (F : ℕ → Finset ↥P → ℝ)
    (hF : ∀ j ∈ T, ∀ D, 0 ≤ F j D ∧ F j D ≤ 1)
    (hcut : ∀ j ∈ T, ∀ D, F j D ≠ 0 → (siteCore P D : ℝ) ≤ N ^ θ)
    (hdegree : (T.card : ℝ) * θ ≤ 1 / 2) :
    |(∑ n ∈ probe N Q s,
        (1 / ((probe N Q s).card : ℝ)) * familyTest T P F (primePatterns T P n)) -
      ∏ j ∈ T, ∑ D : Finset ↥P,
        (primeSubsetLaw P (fun p => (hP p.val p.property).1.pos)).mass D * F j D| ≤
      Real.exp (-100 * (k : ℝ)) *
        (∏ j ∈ T, ∑ D : Finset ↥P,
          (primeSubsetLaw P (fun p => (hP p.val p.property).1.pos)).mass D * F j D) +
        8 * (k : ℝ) ^ 2 / (w : ℝ) +
        3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * Real.log N) ^ (2 * T.card + 1) := by
  have hN1 : 1 ≤ N := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 6)).trans hN
  have h := rad_bernoulli_test_relative N z w Q k u S T P s hSample
    hQ hk hu hN hNQ hz hlevel hw hSw hT hTk hTS hP (familyTest T P F)
    (familyTest_bounds T P F hF)
    (familyTest_cut N θ T P hN1 F hcut hdegree)
  rw [familyTest_arithmetic_mean, familyTest_model_mean] at h
  exact h

/-- The rank-zero comparison is exact and never invokes A.6. -/
theorem familyTest_empty (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hSample : (probe N Q s).Nonempty) (hpos : ∀ p : P, 0 < p.val)
    (hT : T.card = 0) (F : ℕ → Finset ↥P → ℝ) :
    (∑ n ∈ probe N Q s,
      (1 / ((probe N Q s).card : ℝ)) * familyTest T P F (primePatterns T P n)) =
      ∏ j ∈ T, ∑ D : Finset ↥P, (primeSubsetLaw P hpos).mass D * F j D := by
  have h := rad_bernoulli_test_empty N Q T P s hSample hpos hT (familyTest T P F)
  rw [familyTest_arithmetic_mean, familyTest_model_mean] at h
  exact h

/-- The exact selected-prime cardinality on an arithmetic sample. -/
theorem patterns_prime_fiber_arithmetic_card (T P : Finset ℕ) (n : ℕ) (j : Offset T) :
    (patternsPrimeFiber T P (primePatterns T P n) j).card =
      (P.filter (fun p => p ∣ n + j.val)).card := by
  have hD : patternsPrimeFiber T P (primePatterns T P n) j =
      univ.filter (fun p : P => p.val ∣ n + j.val) := by
    ext p
    simp [patternsPrimeFiber, primePatterns]
  rw [hD]
  have h := Finset.sum_coe_sort P (fun p : ℕ => if p ∣ n + j.val then (1 : ℕ) else 0)
  simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using h

/-- The exact selected-prime product on an arithmetic sample. -/
theorem siteCore_arithmetic (T P : Finset ℕ) (n : ℕ) (j : Offset T) :
    siteCore P (patternsPrimeFiber T P (primePatterns T P n) j) =
      ∏ p ∈ P.filter (fun p => p ∣ n + j.val), p := by
  have hD : patternsPrimeFiber T P (primePatterns T P n) j =
      univ.filter (fun p : P => p.val ∣ n + j.val) := by
    ext p
    simp [patternsPrimeFiber, primePatterns]
  unfold siteCore
  rw [hD, prod_filter, prod_filter]
  exact Finset.prod_coe_sort P (fun p : ℕ => if p ∣ n + j.val then p else 1)

namespace Window

/-- The actual finite active prime window, with the same natural endpoint as the core. -/
def primeWindow {a : ℕ} (f : Window) (d : MStarData a) : Finset ℕ :=
  f.z.primesLE.filter (fun p => p ∈ d.P₀ ∧ f.w < p)

lemma primeWindow_prime {a : ℕ} (f : Window) (d : MStarData a)
    (p : ℕ) (hp : p ∈ f.primeWindow d) : p.Prime :=
  (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

/-- Literal local hit factor, including support and the small-core cutoff. -/
def hitFactor {a : ℕ} (f : Window) (d : MStarData a) (c r t s j : ℕ)
    {P : Finset ℕ} (D : Finset ↥P) : ℝ :=
  if f.coreHit d c r t (s + j) j D.card ∧ (siteCore P D : ℝ) ≤ f.cut then 1 else 0

/-- Literal local tail factor, using exactly the same retained core cutoff. -/
def tailFactor {a : ℕ} (f : Window) (d : MStarData a) (c r t s j : ℕ)
    {P : Finset ℕ} (D : Finset ↥P) : ℝ :=
  if (siteCore P D : ℝ) ≤ f.cut then f.phi d c r t (s + j) j D.card else 0

def modelHit {a : ℕ} (f : Window) (d : MStarData a) (c r t s j : ℕ) : ℝ :=
  ∑ D : Finset ↥(f.primeWindow d),
    (primeSubsetLaw (f.primeWindow d)
      (fun p => (f.primeWindow_prime d p.val p.property).pos)).mass D *
        f.hitFactor d c r t s j D

def modelTail {a : ℕ} (f : Window) (d : MStarData a) (c r t s j : ℕ) : ℝ :=
  ∑ D : Finset ↥(f.primeWindow d),
    (primeSubsetLaw (f.primeWindow d)
      (fun p => (f.primeWindow_prime d p.val p.property).pos)).mass D *
        f.tailFactor d c r t s j D

lemma hitFactor_bounds {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) {P : Finset ℕ} (D : Finset ↥P) :
    0 ≤ f.hitFactor d c r t s j D ∧ f.hitFactor d c r t s j D ≤ 1 := by
  unfold hitFactor
  split_ifs <;> norm_num

lemma tailFactor_bounds {a c : ℕ} (f : Window) (d : MStarData a)
    (hc : 1 ≤ c) (r t s j : ℕ) {P : Finset ℕ} (D : Finset ↥P) :
    0 ≤ f.tailFactor d c r t s j D ∧ f.tailFactor d c r t s j D ≤ 1 := by
  unfold tailFactor
  split_ifs
  · exact ⟨f.phi_nonneg d c r t (s + j) j D.card,
      f.phi_le_one d hc r t (s + j) j D.card⟩
  · norm_num

lemma hitFactor_cut {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) {P : Finset ℕ} (D : Finset ↥P)
    (hne : f.hitFactor d c r t s j D ≠ 0) : (siteCore P D : ℝ) ≤ f.cut := by
  by_contra h
  exact hne (by simp [hitFactor, h])

lemma tailFactor_cut {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) {P : Finset ℕ} (D : Finset ↥P)
    (hne : f.tailFactor d c r t s j D ≠ 0) : (siteCore P D : ℝ) ≤ f.cut := by
  by_contra h
  exact hne (by simp [tailFactor, h])

lemma modelHit_nonneg {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) : 0 ≤ f.modelHit d c r t s j := by
  apply sum_nonneg
  intro D hD
  exact mul_nonneg ((primeSubsetLaw _ _).nonneg D)
    (f.hitFactor_bounds d c r t s j D).1

lemma modelTail_nonneg {a c : ℕ} (f : Window) (d : MStarData a)
    (hc : 1 ≤ c) (r t s j : ℕ) : 0 ≤ f.modelTail d c r t s j := by
  apply sum_nonneg
  intro D hD
  exact mul_nonneg ((primeSubsetLaw _ _).nonneg D)
    (f.tailFactor_bounds d hc r t s j D).1

lemma arithmetic_card {a : ℕ} (f : Window) (d : MStarData a)
    (T : Finset ℕ) (n : ℕ) (j : Offset T) (hn : 0 < n + j.val) :
    (patternsPrimeFiber T (f.primeWindow d)
      (primePatterns T (f.primeWindow d) n) j).card =
        d.activeCoreCount f.w f.z (n + j.val) := by
  rw [patterns_prime_fiber_arithmetic_card]
  unfold MStarData.activeCoreCount
  rw [d.activeCorePrimes_eq_window_filter hn]
  rfl

lemma arithmetic_core {a : ℕ} (f : Window) (d : MStarData a)
    (T : Finset ℕ) (n : ℕ) (j : Offset T) (hn : 0 < n + j.val) :
    siteCore (f.primeWindow d) (patternsPrimeFiber T (f.primeWindow d)
      (primePatterns T (f.primeWindow d) n) j) =
        d.activeCore f.w f.z (n + j.val) := by
  rw [siteCore_arithmetic]
  unfold MStarData.activeCore
  rw [d.activeCorePrimes_eq_window_filter hn]
  rfl

/-- On the actual progression, the complete local test equals H. -/
lemma hitFactor_arithmetic {a : ℕ} (f : Window) (d : MStarData a)
    (c r t : ℕ) (N : ℝ) (s : Fin (supportModulus f.w)) (T : Finset ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (n : ℕ)
    (hn : n ∈ probe N (supportModulus f.w) s) (j : Offset T) :
    f.hitFactor d c r t s.val j.val
      (patternsPrimeFiber T (f.primeWindow d)
        (primePatterns T (f.primeWindow d) n) j) =
      if f.H d c r t n j.val then 1 else 0 := by
  have hn' : n ∈ LambertDigits.Arithmetic.Model.initialClass N (supportModulus f.w) s.val := hn
  have hm : Nat.ModEq (supportModulus f.w) n s.val := (mem_filter.mp hn').2
  have hnpos : 0 < n := (Nat.zero_le _).trans_lt
    (mem_Ioc.mp (mem_filter.mp hn').1).1
  have hnj : 0 < n + j.val := by omega
  unfold hitFactor
  rw [f.arithmetic_card d T n j hnj, f.arithmetic_core d T n j hnj]
  have hh := f.coreHit_congr_modEq d c r t (n + j.val) (s.val + j.val)
    j.val (d.activeCoreCount f.w f.z (n + j.val)) hS (hm.add_right j.val)
  simp only [← hh, H]
  split_ifs <;> rfl

/-- On the actual progression, the retained tail test equals V. -/
lemma tailFactor_arithmetic {a : ℕ} (f : Window) (d : MStarData a)
    (c r t : ℕ) (N : ℝ) (s : Fin (supportModulus f.w)) (T : Finset ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (n : ℕ)
    (hn : n ∈ probe N (supportModulus f.w) s) (j : Offset T) :
    f.tailFactor d c r t s.val j.val
      (patternsPrimeFiber T (f.primeWindow d)
        (primePatterns T (f.primeWindow d) n) j) = f.V d c r t n j.val := by
  have hn' : n ∈ LambertDigits.Arithmetic.Model.initialClass N (supportModulus f.w) s.val := hn
  have hm : Nat.ModEq (supportModulus f.w) n s.val := (mem_filter.mp hn').2
  have hnpos : 0 < n := (Nat.zero_le _).trans_lt
    (mem_Ioc.mp (mem_filter.mp hn').1).1
  have hnj : 0 < n + j.val := by omega
  unfold tailFactor
  rw [f.arithmetic_card d T n j hnj, f.arithmetic_core d T n j hnj]
  have hh := f.phi_congr_modEq d c r t (n + j.val) (s.val + j.val)
    j.val (d.activeCoreCount f.w f.z (n + j.val)) hS (hm.add_right j.val)
  simp only [← hh, V]

/-- The unmarked local factor product is precisely the joint hit indicator. -/
lemma hitFamily_arithmetic {a : ℕ} (f : Window) (d : MStarData a)
    (c r t : ℕ) (N : ℝ) (s : Fin (supportModulus f.w)) (T : Finset ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (n : ℕ)
    (hn : n ∈ probe N (supportModulus f.w) s) :
    familyTest T (f.primeWindow d) (fun j D => f.hitFactor d c r t s.val j D)
      (primePatterns T (f.primeWindow d) n) =
        if ∀ j ∈ T, f.H d c r t n j then 1 else 0 := by
  unfold familyTest
  simp_rw [f.hitFactor_arithmetic d c r t N s T hS n hn]
  rw [Fintype.prod_ite_zero]
  simp only [prod_const_one]
  congr 1
  exact propext (by simp)

/-- Only the explicit size inequalities needed by the corresponding statement at a fixed scale.
This is a collection of numerical side conditions, not a probabilistic input.
-/
structure SieveSetup (f : Window) (N : ℝ) (k u : ℕ) : Prop where
  k_pos : 1 ≤ k
  u_large : 480 * k + 16 ≤ u
  N_large : Real.exp 6 ≤ N
  class_size : 2 * (supportModulus f.w : ℝ) ≤ N
  z_pos : 1 ≤ f.z
  level : (f.z : ℝ) ≤ N ^ ((u : ℝ)⁻¹)
  w_large : max (4 * (k : ℝ)) LambertDigits.Sieve.RelativeSieve.sieveThreshold ≤ (f.w : ℝ)
  offset_size : f.S < f.w
  cut_eq : f.cut = N ^ (1 / (4 * (k : ℝ)))

/-- One absolute remainder valid at every tuple rank at most 2k. -/
def tupleRemainder (f : Window) (N : ℝ) (k : ℕ) : ℝ :=
  8 * (k : ℝ) ^ 2 / (f.w : ℝ) +
    3 * (supportModulus f.w : ℝ) * N ^ (-1 / 4 : ℝ) *
      (2 * Real.log N) ^ (4 * k + 1)

lemma SieveSetup.sample_nonempty {f : Window} {N : ℝ} {k u : ℕ}
    (h : f.SieveSetup N k u) (s : Fin (supportModulus f.w)) :
    (probe N (supportModulus f.w) s).Nonempty :=
  initial_class_nonempty (supportModulus_pos f.w) h.class_size

lemma SieveSetup.prime_conditions {a : ℕ} {f : Window} {N : ℝ} {k u : ℕ}
    (_h : f.SieveSetup N k u) (d : MStarData a) :
    ∀ p ∈ f.primeWindow d,
      p.Prime ∧ f.w < p ∧ (p : ℝ) ≤ f.z ∧ p.Coprime (supportModulus f.w) := by
  intro p hp
  have hpp := f.primeWindow_prime d p hp
  have hpw : f.w < p := (mem_filter.mp hp).2.2
  refine ⟨hpp, hpw, ?_, prime_coprime_supportModulus hpp hpw⟩
  exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1

lemma SieveSetup.log_bound {f : Window} {N : ℝ} {k u : ℕ}
    (h : f.SieveSetup N k u) : 1 ≤ 2 * Real.log N := by
  have hh := Real.log_le_log (Real.exp_pos 6) h.N_large
  rw [Real.log_exp] at hh
  linarith

lemma tupleRemainder_nonneg {f : Window} {N : ℝ} {k u : ℕ}
    (h : f.SieveSetup N k u) : 0 ≤ f.tupleRemainder N k := by
  unfold tupleRemainder
  have hNpos : 0 < N := (Real.exp_pos 6).trans_le h.N_large
  have hlog : 0 ≤ 2 * Real.log N := (by norm_num : (0 : ℝ) ≤ 1).trans h.log_bound
  positivity

/-- All ranks up to 2k use the same explicit remainder; rank zero is exact. -/
theorem family_relative_uniform {a : ℕ} (f : Window) (d : MStarData a)
    (N : ℝ) (k u : ℕ) (hsieve : f.SieveSetup N k u)
    (s : Fin (supportModulus f.w)) (T : Finset ℕ)
    (hTS : T ⊆ Ioc 0 f.S) (hTk : T.card ≤ 2 * k)
    (F : ℕ → Finset ↥(f.primeWindow d) → ℝ)
    (hF : ∀ j ∈ T, ∀ D, 0 ≤ F j D ∧ F j D ≤ 1)
    (hcut : ∀ j ∈ T, ∀ D, F j D ≠ 0 →
      (siteCore (f.primeWindow d) D : ℝ) ≤ f.cut) :
    |(∑ n ∈ probe N (supportModulus f.w) s,
        (1 / ((probe N (supportModulus f.w) s).card : ℝ)) *
          familyTest T (f.primeWindow d) F (primePatterns T (f.primeWindow d) n)) -
      ∏ j ∈ T, ∑ D : Finset ↥(f.primeWindow d),
        (primeSubsetLaw (f.primeWindow d)
          (fun p => (f.primeWindow_prime d p.val p.property).pos)).mass D * F j D| ≤
      Real.exp (-100 * (k : ℝ)) *
        (∏ j ∈ T, ∑ D : Finset ↥(f.primeWindow d),
          (primeSubsetLaw (f.primeWindow d)
            (fun p => (f.primeWindow_prime d p.val p.property).pos)).mass D * F j D) +
        f.tupleRemainder N k := by
  have hsample := hsieve.sample_nonempty s
  have hNpos : 0 < N := (Real.exp_pos 6).trans_le hsieve.N_large
  by_cases hT0 : T.card = 0
  · rw [familyTest_empty N (supportModulus f.w) T (f.primeWindow d) s hsample
      (fun p => (f.primeWindow_prime d p.val p.property).pos) hT0 F, sub_self, abs_zero]
    have hmain : 0 ≤ ∏ j ∈ T, ∑ D : Finset ↥(f.primeWindow d),
        (primeSubsetLaw (f.primeWindow d)
          (fun p => (f.primeWindow_prime d p.val p.property).pos)).mass D * F j D := by
      apply prod_nonneg
      intro j hj
      exact sum_nonneg (fun D _ => mul_nonneg ((primeSubsetLaw _ _).nonneg D) (hF j hj D).1)
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le hmain) (tupleRemainder_nonneg hsieve)
  · have hdegree : (T.card : ℝ) * (1 / (4 * (k : ℝ))) ≤ 1 / 2 := by
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hsieve.k_pos)
      have hcard : (T.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hTk
      rw [mul_one_div]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))).mpr
      nlinarith
    have hh := familyTest_relative N f.z (1 / (4 * (k : ℝ))) f.w
      (supportModulus f.w) k u f.S T (f.primeWindow d) s hsample
      (supportModulus_pos f.w) hsieve.k_pos hsieve.u_large hsieve.N_large
      hsieve.class_size (by exact_mod_cast hsieve.z_pos) hsieve.level
      hsieve.w_large hsieve.offset_size (Nat.pos_of_ne_zero hT0) hTk
      (fun j hj => (mem_Ioc.mp (hTS hj)).2) (hsieve.prime_conditions d) F hF
      (by intro j hj D hD; rw [← hsieve.cut_eq]; exact hcut j hj D hD) hdegree
    have hpow := pow_le_pow_right₀ hsieve.log_bound (by omega : 2 * T.card + 1 ≤ 4 * k + 1)
    have hmul := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ 3 * (supportModulus f.w : ℝ) * N ^ (-1 / 4 : ℝ) by positivity)
    exact hh.trans (by unfold tupleRemainder; linarith)

/-- The raw tuple input of Bonferroni for the actual H of the paper. -/
theorem hit_tuple_relative {a : ℕ} (f : Window) (d : MStarData a)
    (c r t : ℕ) (N : ℝ) (k u : ℕ) (hsieve : f.SieveSetup N k u)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (s : Fin (supportModulus f.w))
    (T : Finset ℕ) (hTS : T ⊆ Ioc 0 f.S) (hTk : T.card ≤ 2 * k) :
    |classJointHitMass (probe N (supportModulus f.w) s)
        (fun _ => 1 / ((probe N (supportModulus f.w) s).card : ℝ))
        (f.H d c r t) T - ∏ j ∈ T, f.modelHit d c r t s.val j| ≤
      Real.exp (-100 * (k : ℝ)) * (∏ j ∈ T, f.modelHit d c r t s.val j) +
        f.tupleRemainder N k := by
  have h := f.family_relative_uniform d N k u hsieve s T hTS hTk
    (fun j D => f.hitFactor d c r t s.val j D)
    (fun j _ D => f.hitFactor_bounds d c r t s.val j D)
    (fun j _ D hD => f.hitFactor_cut d c r t s.val j D hD)
  have heq : (∑ n ∈ probe N (supportModulus f.w) s,
      (1 / ((probe N (supportModulus f.w) s).card : ℝ)) *
        familyTest T (f.primeWindow d) (fun j D => f.hitFactor d c r t s.val j D)
          (primePatterns T (f.primeWindow d) n)) =
      classJointHitMass (probe N (supportModulus f.w) s)
        (fun _ => 1 / ((probe N (supportModulus f.w) s).card : ℝ)) (f.H d c r t) T := by
    apply sum_congr rfl
    intro n hn
    rw [f.hitFamily_arithmetic d c r t N s T hS n hn]
  simpa only [heq, modelHit] using h

/-- One tail mark and hit factors on all other selected sites. -/
def markedFactor {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s mark j : ℕ) {P : Finset ℕ} (D : Finset ↥P) : ℝ :=
  if j = mark then f.tailFactor d c r t s j D else f.hitFactor d c r t s j D

lemma markedFamily_arithmetic {a : ℕ} (f : Window) (d : MStarData a)
    (c r t : ℕ) (N : ℝ) (s : Fin (supportModulus f.w)) (T : Finset ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (n : ℕ)
    (hn : n ∈ probe N (supportModulus f.w) s) (j : ℕ) (hj : j ∉ T) :
    familyTest (insert j T) (f.primeWindow d)
      (fun i D => f.markedFactor d c r t s.val j i D)
      (primePatterns (insert j T) (f.primeWindow d) n) =
      f.V d c r t n j * (if ∀ i ∈ T, f.H d c r t n i then 1 else 0) := by
  calc
    _ = ∏ i : Offset (insert j T),
        if i.val = j then f.V d c r t n i.val
        else if f.H d c r t n i.val then 1 else 0 := by
      apply prod_congr rfl
      intro i hi
      by_cases hij : i.val = j
      · simp only [markedFactor, if_pos hij]
        exact f.tailFactor_arithmetic d c r t N s (insert j T) hS n hn i
      · simp only [markedFactor, if_neg hij]
        exact f.hitFactor_arithmetic d c r t N s (insert j T) hS n hn i
    _ = ∏ i ∈ insert j T,
        if i = j then f.V d c r t n i else if f.H d c r t n i then 1 else 0 :=
      Finset.prod_coe_sort (insert j T) (fun i =>
        if i = j then f.V d c r t n i else if f.H d c r t n i then (1 : ℝ) else 0)
    _ = _ := by
      rw [prod_insert hj]
      simp only [if_pos rfl]
      congr 1
      calc
        _ = ∏ i ∈ T, if f.H d c r t n i then (1 : ℝ) else 0 := by
          apply prod_congr rfl
          intro i hi
          have hij : i ≠ j := by intro he; subst i; exact hj hi
          rw [if_neg hij]
        _ = _ := Finset.prod_boole

lemma markedFamily_model {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) (T : Finset ℕ) (hj : j ∉ T) :
    (∏ i ∈ insert j T, ∑ D : Finset ↥(f.primeWindow d),
      (primeSubsetLaw (f.primeWindow d)
        (fun p => (f.primeWindow_prime d p.val p.property).pos)).mass D *
          f.markedFactor d c r t s j i D) =
      f.modelTail d c r t s j * ∏ i ∈ T, f.modelHit d c r t s i := by
  have hfac (i : ℕ) :
      (∑ D : Finset ↥(f.primeWindow d),
        (primeSubsetLaw (f.primeWindow d)
          (fun p => (f.primeWindow_prime d p.val p.property).pos)).mass D *
            f.markedFactor d c r t s j i D) =
        if i = j then f.modelTail d c r t s i else f.modelHit d c r t s i := by
    by_cases hi : i = j <;> simp [markedFactor, hi, modelTail, modelHit]
  simp_rw [hfac]
  rw [prod_insert hj]
  simp only [if_pos rfl]
  congr 1
  apply prod_congr rfl
  intro i hi
  have hij : i ≠ j := by intro he; subst i; exact hj hi
  rw [if_neg hij]

/-- The marked tuple input of Bonferroni uses the actual V and the same H. -/
theorem marked_tuple_relative {a c : ℕ} (f : Window) (d : MStarData a)
    (hc : 1 ≤ c) (r t : ℕ) (N : ℝ) (k u : ℕ) (hsieve : f.SieveSetup N k u)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (s : Fin (supportModulus f.w))
    (j : ℕ) (hj : j ∈ Ioc 0 f.S) (T : Finset ℕ)
    (hTS : T ⊆ (Ioc 0 f.S).erase j) (hTk : T.card + 1 ≤ 2 * k) :
    |classJointHitMass (probe N (supportModulus f.w) s)
        (fun n => (1 / ((probe N (supportModulus f.w) s).card : ℝ)) * f.V d c r t n j)
        (f.H d c r t) T - f.modelTail d c r t s.val j *
          ∏ i ∈ T, f.modelHit d c r t s.val i| ≤
      Real.exp (-100 * (k : ℝ)) * f.modelTail d c r t s.val j *
        (∏ i ∈ T, f.modelHit d c r t s.val i) + f.tupleRemainder N k := by
  have hjT : j ∉ T := by
    intro hj'
    exact (mem_erase.mp (hTS hj')).1 rfl
  have hU : insert j T ⊆ Ioc 0 f.S := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hj
    · exact mem_of_mem_erase (hTS hi)
  have hUk : (insert j T).card ≤ 2 * k := by
    rw [card_insert_of_notMem hjT]
    exact hTk
  have hb (i : ℕ) (hi : i ∈ insert j T) (D : Finset ↥(f.primeWindow d)) :
      0 ≤ f.markedFactor d c r t s.val j i D ∧
        f.markedFactor d c r t s.val j i D ≤ 1 := by
    unfold markedFactor
    split_ifs
    · exact f.tailFactor_bounds d hc r t s.val i D
    · exact f.hitFactor_bounds d c r t s.val i D
  have hcut (i : ℕ) (hi : i ∈ insert j T) (D : Finset ↥(f.primeWindow d))
      (hD : f.markedFactor d c r t s.val j i D ≠ 0) :
      (siteCore (f.primeWindow d) D : ℝ) ≤ f.cut := by
    unfold markedFactor at hD
    split_ifs at hD
    · exact f.tailFactor_cut d c r t s.val i D hD
    · exact f.hitFactor_cut d c r t s.val i D hD
  have h := f.family_relative_uniform d N k u hsieve s (insert j T) hU hUk
    (fun i D => f.markedFactor d c r t s.val j i D) hb hcut
  rw [f.markedFamily_model d c r t s.val j T hjT] at h
  have heq : (∑ n ∈ probe N (supportModulus f.w) s,
      (1 / ((probe N (supportModulus f.w) s).card : ℝ)) *
        familyTest (insert j T) (f.primeWindow d)
          (fun i D => f.markedFactor d c r t s.val j i D)
          (primePatterns (insert j T) (f.primeWindow d) n)) =
      classJointHitMass (probe N (supportModulus f.w) s)
        (fun n => (1 / ((probe N (supportModulus f.w) s).card : ℝ)) * f.V d c r t n j)
        (f.H d c r t) T := by
    apply sum_congr rfl
    intro n hn
    rw [f.markedFamily_arithmetic d c r t N s T hS n hn j hjT]
    ring
  rw [heq] at h
  simpa only [mul_assoc] using h

/-- Removing only the single-core cutoff gives exactly the finite hit kernel
already used by the support-sensitive residue average. -/
theorem modelHit_le_finiteHitKernel {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) :
    f.modelHit d c r t s j ≤
      supportedFiniteHitKernel (range ((f.primeWindow d).card + 1))
        (LambertDigits.Digits.Foundation.Resonant.bernoulliAtom (f.primeWindow d))
        t r (f.width t) f.Δ (fun b => d.residueUnit f.w b ≠ 0)
        (fun b => r * d.residueGamma f.w b) (d.residueHeight c f.w) j (s + j) := by
  calc
    _ ≤ ∑ D : Finset ↥(f.primeWindow d),
        (primeSubsetLaw (f.primeWindow d)
          (fun p => (f.primeWindow_prime d p.val p.property).pos)).mass D *
          (if f.coreHit d c r t (s + j) j D.card then 1 else 0) := by
      apply sum_le_sum
      intro D hD
      apply mul_le_mul_of_nonneg_left _ ((primeSubsetLaw _ _).nonneg D)
      unfold hitFactor
      split_ifs <;> simp_all
    _ = ∑ κ ∈ range ((f.primeWindow d).card + 1),
        LambertDigits.Digits.Foundation.Resonant.bernoulliAtom (f.primeWindow d) κ *
          (if f.coreHit d c r t (s + j) j κ then 1 else 0) :=
      primeSubsetLaw_card_expectation (f.primeWindow d) (f.primeWindow_prime d)
        (fun κ => if f.coreHit d c r t (s + j) j κ then (1 : ℝ) else 0)
    _ = _ := by
      unfold supportedFiniteHitKernel finiteHitKernel coreHit
      by_cases ha : d.residueUnit f.w (s + j) ≠ 0
      · simp [ha, mul_ite, sum_filter]
      · simp [ha]

/-- Removing the same single-core cutoff gives exactly the finite tail kernel.
No independence of the support and the height is introduced. -/
theorem modelTail_le_finiteTailKernel {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s j : ℕ) :
    f.modelTail d c r t s j ≤
      supportedFiniteTailKernel (range ((f.primeWindow d).card + 1))
        (LambertDigits.Digits.Foundation.Resonant.bernoulliAtom (f.primeWindow d)) (c : ℝ)
        t r (f.width t) f.Δ (fun b => d.residueUnit f.w b ≠ 0)
        (fun b => r * d.residueGamma f.w b) (d.residueHeight c f.w) j (s + j) := by
  calc
    _ ≤ ∑ D : Finset ↥(f.primeWindow d),
        (primeSubsetLaw (f.primeWindow d)
          (fun p => (f.primeWindow_prime d p.val p.property).pos)).mass D *
          f.phi d c r t (s + j) j D.card := by
      apply sum_le_sum
      intro D hD
      apply mul_le_mul_of_nonneg_left _ ((primeSubsetLaw _ _).nonneg D)
      unfold tailFactor
      split_ifs
      · rfl
      · exact f.phi_nonneg d c r t (s + j) j D.card
    _ = ∑ κ ∈ range ((f.primeWindow d).card + 1),
        LambertDigits.Digits.Foundation.Resonant.bernoulliAtom (f.primeWindow d) κ *
          f.phi d c r t (s + j) j κ :=
      primeSubsetLaw_card_expectation (f.primeWindow d) (f.primeWindow_prime d) _
    _ = _ := by
      unfold supportedFiniteTailKernel finiteTailKernel phi positiveTailWeight
      by_cases ha : d.residueUnit f.w (s + j) ≠ 0
      · simp [ha, mul_comm]
      · simp [ha]

end Window

#print axioms primeSubsetLaw_independent
#print axioms familyTest_model_mean
#print axioms familyTest_relative
#print axioms primeSubsetLaw_card_expectation
#print axioms Window.hit_tuple_relative
#print axioms Window.marked_tuple_relative
#print axioms Window.modelHit_le_finiteHitKernel
#print axioms Window.modelTail_le_finiteTailKernel

end LambertDigits.Resonance.Geometry
