import LambertDigits.Normality.Divergence.ZeroEvents
import LambertDigits.Foundations.Canonical.Resonance_Geometry.ModelTests

/-! # The actual finite comparisons for the divergence class -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Arithmetic.Model.ModelLargeAtoms LambertDigits.Arithmetic.Model.ModelOnePrime

namespace ZeroWindow

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
def primeWindow {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a) : Finset ℕ :=
  f.z.primesLE.filter (fun p => p ∈ d.P₀ ∧ f.w < p)

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma primeWindow_prime {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (p : ℕ) (hp : p ∈ f.primeWindow d) : p.Prime :=
  (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
def hitFactor {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a) (c r t s j : ℕ)
    {P : Finset ℕ} (D : Finset ↥P) : ℝ :=
  if f.coreHit d c r t (s + j) j D.card ∧ (siteCore P D : ℝ) ≤ f.cut then 1 else 0

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
def tailFactor {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a) (c r t s j : ℕ)
    {P : Finset ℕ} (D : Finset ↥P) : ℝ :=
  if (siteCore P D : ℝ) ≤ f.cut then f.phi d c r t (s + j) j D.card else 0

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
def modelHit {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a) (c r t s j : ℕ) : ℝ :=
  ∑ D : Finset ↥(f.primeWindow d),
    (primeSubsetLaw (f.primeWindow d)
      (fun p => (f.primeWindow_prime d p.val p.property).pos)).mass D *
        f.hitFactor d c r t s j D

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
def modelTail {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a) (c r t s j : ℕ) : ℝ :=
  ∑ D : Finset ↥(f.primeWindow d),
    (primeSubsetLaw (f.primeWindow d)
      (fun p => (f.primeWindow_prime d p.val p.property).pos)).mass D *
        f.tailFactor d c r t s j D

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma hitFactor_bounds {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s j : ℕ) {P : Finset ℕ} (D : Finset ↥P) :
    0 ≤ f.hitFactor d c r t s j D ∧ f.hitFactor d c r t s j D ≤ 1 := by
  unfold hitFactor
  split_ifs <;> norm_num

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma tailFactor_bounds {a c : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (hc : 1 ≤ c) (r t s j : ℕ) {P : Finset ℕ} (D : Finset ↥P) :
    0 ≤ f.tailFactor d c r t s j D ∧ f.tailFactor d c r t s j D ≤ 1 := by
  unfold tailFactor
  split_ifs
  · exact ⟨f.phi_nonneg d c r t (s + j) j D.card,
      f.phi_le_one d hc r t (s + j) j D.card⟩
  · norm_num

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma hitFactor_cut {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s j : ℕ) {P : Finset ℕ} (D : Finset ↥P)
    (hne : f.hitFactor d c r t s j D ≠ 0) : (siteCore P D : ℝ) ≤ f.cut := by
  by_contra h
  exact hne (by simp [hitFactor, h])

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma tailFactor_cut {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s j : ℕ) {P : Finset ℕ} (D : Finset ↥P)
    (hne : f.tailFactor d c r t s j D ≠ 0) : (siteCore P D : ℝ) ≤ f.cut := by
  by_contra h
  exact hne (by simp [tailFactor, h])

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma modelHit_nonneg {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s j : ℕ) : 0 ≤ f.modelHit d c r t s j := by
  apply sum_nonneg
  intro D hD
  exact mul_nonneg ((primeSubsetLaw _ _).nonneg D)
    (f.hitFactor_bounds d c r t s j D).1

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma modelTail_nonneg {a c : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (hc : 1 ≤ c) (r t s j : ℕ) : 0 ≤ f.modelTail d c r t s j := by
  apply sum_nonneg
  intro D hD
  exact mul_nonneg ((primeSubsetLaw _ _).nonneg D)
    (f.tailFactor_bounds d hc r t s j D).1

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma arithmetic_card {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (T : Finset ℕ) (n : ℕ) (j : Offset T) (hn : 0 < n + j.val) :
    (patternsPrimeFiber T (f.primeWindow d)
      (primePatterns T (f.primeWindow d) n) j).card =
        d.activeCoreCount f.w f.z (n + j.val) := by
  rw [patterns_prime_fiber_arithmetic_card]
  unfold MStarDataDiv.activeCoreCount
  rw [d.activeCorePrimes_eq_window_filter hn]
  rfl

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma arithmetic_core {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (T : Finset ℕ) (n : ℕ) (j : Offset T) (hn : 0 < n + j.val) :
    siteCore (f.primeWindow d) (patternsPrimeFiber T (f.primeWindow d)
      (primePatterns T (f.primeWindow d) n) j) =
        d.activeCore f.w f.z (n + j.val) := by
  rw [siteCore_arithmetic]
  unfold MStarDataDiv.activeCore
  rw [d.activeCorePrimes_eq_window_filter hn]
  rfl

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma hitFactor_arithmetic {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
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

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma tailFactor_arithmetic {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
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

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma hitFamily_arithmetic {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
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

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
structure SieveSetup (f : ZeroWindow) (N : ℝ) (k u : ℕ) : Prop where
  k_pos : 1 ≤ k
  u_large : 480 * k + 16 ≤ u
  N_large : Real.exp 6 ≤ N
  class_size : 2 * (supportModulus f.w : ℝ) ≤ N
  z_pos : 1 ≤ f.z
  level : (f.z : ℝ) ≤ N ^ ((u : ℝ)⁻¹)
  w_large : max (4 * (k : ℝ)) LambertDigits.Sieve.RelativeSieve.sieveThreshold ≤ (f.w : ℝ)
  offset_size : f.S < f.w
  cut_eq : f.cut = N ^ (1 / (4 * (k : ℝ)))

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
def tupleRemainder (f : ZeroWindow) (N : ℝ) (k : ℕ) : ℝ :=
  8 * (k : ℝ) ^ 2 / (f.w : ℝ) +
    3 * (supportModulus f.w : ℝ) * N ^ (-1 / 4 : ℝ) *
      (2 * Real.log N) ^ (4 * k + 1)

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma SieveSetup.sample_nonempty {f : ZeroWindow} {N : ℝ} {k u : ℕ}
    (h : f.SieveSetup N k u) (s : Fin (supportModulus f.w)) :
    (probe N (supportModulus f.w) s).Nonempty :=
  initial_class_nonempty (supportModulus_pos f.w) h.class_size

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma SieveSetup.prime_conditions {a : ℕ} {f : ZeroWindow} {N : ℝ} {k u : ℕ}
    (_h : f.SieveSetup N k u) (d : MStarDataDiv a) :
    ∀ p ∈ f.primeWindow d,
      p.Prime ∧ f.w < p ∧ (p : ℝ) ≤ f.z ∧ p.Coprime (supportModulus f.w) := by
  intro p hp
  have hpp := f.primeWindow_prime d p hp
  have hpw : f.w < p := (mem_filter.mp hp).2.2
  refine ⟨hpp, hpw, ?_, prime_coprime_supportModulus hpp hpw⟩
  exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma SieveSetup.log_bound {f : ZeroWindow} {N : ℝ} {k u : ℕ}
    (h : f.SieveSetup N k u) : 1 ≤ 2 * Real.log N := by
  have hh := Real.log_le_log (Real.exp_pos 6) h.N_large
  rw [Real.log_exp] at hh
  linarith

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma tupleRemainder_nonneg {f : ZeroWindow} {N : ℝ} {k u : ℕ}
    (h : f.SieveSetup N k u) : 0 ≤ f.tupleRemainder N k := by
  unfold tupleRemainder
  have hNpos : 0 < N := (Real.exp_pos 6).trans_le h.N_large
  have hlog : 0 ≤ 2 * Real.log N := (by norm_num : (0 : ℝ) ≤ 1).trans h.log_bound
  positivity

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
theorem family_relative_uniform {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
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

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
theorem hit_tuple_relative {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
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

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
def markedFactor {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t s mark j : ℕ) {P : Finset ℕ} (D : Finset ↥P) : ℝ :=
  if j = mark then f.tailFactor d c r t s j D else f.hitFactor d c r t s j D

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma markedFamily_arithmetic {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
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

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
lemma markedFamily_model {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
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

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
theorem marked_tuple_relative {a c : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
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

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
theorem modelHit_le_finiteHitKernel {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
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

/-- Paper: lem:zero:laws (Lemma F.23). Actual divergence-data comparison.
-/
theorem modelTail_le_finiteTailKernel {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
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

end ZeroWindow

#check @ZeroWindow.primeWindow
#print axioms ZeroWindow.primeWindow
#check @ZeroWindow.primeWindow_prime
#print axioms ZeroWindow.primeWindow_prime
#check @ZeroWindow.hitFactor
#print axioms ZeroWindow.hitFactor
#check @ZeroWindow.tailFactor
#print axioms ZeroWindow.tailFactor
#check @ZeroWindow.modelHit
#print axioms ZeroWindow.modelHit
#check @ZeroWindow.modelTail
#print axioms ZeroWindow.modelTail
#check @ZeroWindow.hitFactor_bounds
#print axioms ZeroWindow.hitFactor_bounds
#check @ZeroWindow.tailFactor_bounds
#print axioms ZeroWindow.tailFactor_bounds
#check @ZeroWindow.hitFactor_cut
#print axioms ZeroWindow.hitFactor_cut
#check @ZeroWindow.tailFactor_cut
#print axioms ZeroWindow.tailFactor_cut
#check @ZeroWindow.modelHit_nonneg
#print axioms ZeroWindow.modelHit_nonneg
#check @ZeroWindow.modelTail_nonneg
#print axioms ZeroWindow.modelTail_nonneg
#check @ZeroWindow.arithmetic_card
#print axioms ZeroWindow.arithmetic_card
#check @ZeroWindow.arithmetic_core
#print axioms ZeroWindow.arithmetic_core
#check @ZeroWindow.hitFactor_arithmetic
#print axioms ZeroWindow.hitFactor_arithmetic
#check @ZeroWindow.tailFactor_arithmetic
#print axioms ZeroWindow.tailFactor_arithmetic
#check @ZeroWindow.hitFamily_arithmetic
#print axioms ZeroWindow.hitFamily_arithmetic
#check @ZeroWindow.SieveSetup
#print axioms ZeroWindow.SieveSetup
#check @ZeroWindow.tupleRemainder
#print axioms ZeroWindow.tupleRemainder
#check @ZeroWindow.SieveSetup.sample_nonempty
#print axioms ZeroWindow.SieveSetup.sample_nonempty
#check @ZeroWindow.SieveSetup.prime_conditions
#print axioms ZeroWindow.SieveSetup.prime_conditions
#check @ZeroWindow.SieveSetup.log_bound
#print axioms ZeroWindow.SieveSetup.log_bound
#check @ZeroWindow.tupleRemainder_nonneg
#print axioms ZeroWindow.tupleRemainder_nonneg
#check @ZeroWindow.family_relative_uniform
#print axioms ZeroWindow.family_relative_uniform
#check @ZeroWindow.hit_tuple_relative
#print axioms ZeroWindow.hit_tuple_relative
#check @ZeroWindow.markedFactor
#print axioms ZeroWindow.markedFactor
#check @ZeroWindow.markedFamily_arithmetic
#print axioms ZeroWindow.markedFamily_arithmetic
#check @ZeroWindow.markedFamily_model
#print axioms ZeroWindow.markedFamily_model
#check @ZeroWindow.marked_tuple_relative
#print axioms ZeroWindow.marked_tuple_relative
#check @ZeroWindow.modelHit_le_finiteHitKernel
#print axioms ZeroWindow.modelHit_le_finiteHitKernel
#check @ZeroWindow.modelTail_le_finiteTailKernel
#print axioms ZeroWindow.modelTail_le_finiteTailKernel

end LambertDigits.Normality.Divergence
