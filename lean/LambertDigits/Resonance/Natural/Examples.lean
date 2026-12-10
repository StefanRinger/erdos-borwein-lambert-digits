import LambertDigits.Resonance.Natural.Endpoints
import LambertDigits.Binary.TypeResidues
import LambertDigits.Digits.Laws.CircleCharacteristic
import LambertDigits.Digits.Laws.CircleMeasureAdapter
import LambertDigits.Resonance.ZeroBlocks.Coefficients
import LambertDigits.Foundations.Canonical.Binary.ProxyFullSupport
import LambertDigits.Certificates.Q2Closure

/-! # Natural word laws for prime-factor powers and the plus Lambert series

The data, exact model equalities and signed Lambert-series identity
use the corresponding LambertDigits.Binary results.
-/

noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal ENNReal Classical
set_option backward.isDefEq.respectTransparency false

/-! ## Prime-factor data and exact Poisson(1) identification -/

namespace LambertDigits.Binary.PrimeFactorPowers

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
def localCount (multiplicity : Bool) (v : ℕ) : ℕ :=
  if multiplicity then v else if v = 0 then 0 else 1

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
@[simp] theorem localCount_zero (m : Bool) : localCount m 0 = 0 := by
  cases m <;> simp [localCount]

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
@[simp] theorem localCount_one (m : Bool) : localCount m 1 = 1 := by
  cases m <;> simp [localCount]

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem localCount_le (m : Bool) (v : ℕ) : localCount m v ≤ v := by
  cases m <;> simp [localCount]
  split_ifs <;> omega

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
def primeCount (multiplicity : Bool) (n : ℕ) : ℕ :=
  if multiplicity then ArithmeticFunction.cardFactors n else LambertDigits.Digits.Laws.omega n

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem sum_localCount (m : Bool) (n : ℕ) :
    (∑ p ∈ n.factorization.support, localCount m (n.factorization p)) = primeCount m n := by
  cases m
  · simp only [localCount, Bool.false_eq_true, ↓reduceIte, primeCount]
    rw [omega_eq_support_card]
    calc
      _ = ∑ _p ∈ n.factorization.support, (1 : ℕ) := by
        apply sum_congr rfl
        intro p hp
        simp only [Finsupp.mem_support_iff.mp hp, ↓reduceIte]
      _ = _ := by simp
  · simp only [localCount, ↓reduceIte, primeCount,
      ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum]

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem two_le_pow {t : ℕ} (ht : 1 ≤ t) : 2 ≤ 2 ^ t := by
  simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) ht

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
def localData (t : ℕ) (ht : 1 ≤ t) (m : Bool) : GeneralLocalData (2 ^ t) where
  two_le_a := two_le_pow ht
  S₀ := ∅
  S₀_prime := by simp
  G := fun _ v => (2 : ℤ) ^ (t * localCount m v)
  H := fun _ _ => 1
  G_zero := by intro p hp h; simp
  G_one := by intro p hp h; simp
  H_zero := by simp
  K := (2 : ℝ) ^ t
  two_le_K := by exact_mod_cast two_le_pow ht
  C := fun _ => 1
  one_le_C := by simp
  G_growth := by
    intro p hp h v
    push_cast
    rw [abs_of_nonneg (by positivity), ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.mul_le_mul_left t (localCount_le m v))
  H_growth := by simp

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem localData_coeff (t : ℕ) (ht : 1 ≤ t) (m : Bool) (n : ℕ) :
    (localData t ht m).coeff n = (2 : ℤ) ^ (t * primeCount m n) := by
  simp only [GeneralLocalData.coeff, localData, prod_empty, sdiff_empty, one_mul]
  rw [prod_pow_eq_pow_sum, ← mul_sum, sum_localCount]

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
def pureData (t : ℕ) (ht : 1 ≤ t) (m : Bool) : PureLocalData (localData t ht m) where
  e := fun _ v => t * localCount m v
  u := fun _ _ => 1
  factor := by intro p hp v; simp [GeneralLocalData.localFactor, localData]
  zero := by
    intro p hp v hz
    have h : (localData t ht m).localFactor p v ≠ 0 := by
      simp [GeneralLocalData.localFactor, localData]
    exact False.elim (h hz)
  unit := by intro p hp v h; simp
  ordinary_zero := by intro p hp h; simp
  ordinary_one := by intro p hp h; simp
  C := (t : ℝ) + 1
  one_le_C := by linarith [Nat.cast_nonneg (α := ℝ) t]
  exponent_ordinary := by
    intro p hp h v
    have hh : (localCount m v : ℝ) ≤ v := by exact_mod_cast localCount_le m v
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) v]
  exponent_exceptional := by simp [localData]
  unit_growth := by
    intro p hp v
    norm_num only [Int.cast_one, abs_one]
    have hpow : 1 ≤ (1 + (v : ℝ)) ^ ((t : ℝ) + 1) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) v]) (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) t]

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
@[simp] theorem pureData_unit (t : ℕ) (ht : 1 ≤ t) (m : Bool) (n : ℕ) :
    (pureData t ht m).unitMark n = 1 := by
  simp [PureLocalData.unitMark, pureData]

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem pureData_exponent (t : ℕ) (ht : 1 ≤ t) (m : Bool) (n : ℕ) :
    (pureData t ht m).exponent n = t * primeCount m n := by
  simp only [PureLocalData.exponent, pureData, localData, sum_empty, sdiff_empty, zero_add]
  rw [← mul_sum, sum_localCount]

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem source_phase_iff (t : ℕ) (ht : 1 ≤ t) (m : Bool) (n b : ℕ) :
    (((pureData t ht m).exponent n : ℤ) - n) % t = (-(b : ℤ)) % t ↔
      n % t = b % t := by
  rw [pureData_exponent]
  push_cast
  change Int.ModEq (t : ℤ) ((t : ℤ) * primeCount m n - n) (-(b : ℤ)) ↔
    Nat.ModEq t n b
  have hc : Int.ModEq (t : ℤ) ((t : ℤ) * primeCount m n) 0 := by
    simp [Int.ModEq]
  have he : Int.ModEq (t : ℤ) ((t : ℤ) * primeCount m n - n) (-(n : ℤ)) := by
    simpa only [zero_sub] using hc.sub (Int.ModEq.refl (n : ℤ))
  constructor
  · intro h
    exact Int.natCast_modEq_iff.mp (by simpa only [neg_neg] using (he.symm.trans h).neg)
  · intro h
    exact he.trans (Int.natCast_modEq_iff.mpr h).neg

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem pureDensity_negative (t : ℕ) (ht : 1 ≤ t) (m : Bool) (u : ℤ) (b : ℕ) :
    pureMarkDensity (pureData t ht m) 1 u (-(b : ℤ)) =
      if u = 1 then 1 / (t : ℝ) else 0 := by
  classical
  have hq : 0 < phasePeriod 1 t := by
    simpa [phasePeriod] using (show 0 < t by omega)
  have hlim := pureMarkProportion_tendsto (pureData t ht m) 1 hq u (-(b : ℤ))
  simp only [Nat.cast_one] at hlim
  have heq : (fun n => (pureData t ht m).unitMark n = u ∧
      (((pureData t ht m).exponent n : ℤ) - (1 : ℤ) * n) % t = (-(b : ℤ)) % t) =
      (fun n => u = 1 ∧ n % t = b % t) := by
    funext n
    simp only [pureData_unit, one_mul, source_phase_iff, eq_comm (a := (1 : ℤ))]
  rw [heq] at hlim
  by_cases hu : u = 1
  · rw [if_pos hu]
    have hres := LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic
      (fun n => n % t = b % t) (by omega : 0 < t)
      (fun n => by rw [Nat.add_mod_right])
    rw [residuePredicateDensity_eq (Nat.mod_lt b (by omega))] at hres
    apply tendsto_nhds_unique hlim
    simpa only [hu, true_and] using hres
  · rw [if_neg hu]
    apply tendsto_nhds_unique hlim
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) using 1
    funext N
    simp [LambertDigits.Resonance.ZeroBlocks.predicateProportion, hu]

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem pureRate_eq (t : ℕ) (ht : 1 ≤ t) (m : Bool) (ψ : ℕ) (i : PureIndex 1) :
    pureRate (pureData t ht m) ψ i = if i.2.2 = 1 then 1 else 0 := by
  have hfin : i.2.1.val = 0 := by omega
  have harg : (i.2.1.val : ℤ) - (1 : ℤ) * ((ψ : ℤ) + i.1 + 1) =
      -((ψ + i.1 + 1 : ℕ) : ℤ) := by rw [hfin]; push_cast; ring
  simp only [pureRate, harg, pureDensity_negative, Nat.cast_one, div_one]
  by_cases hu : i.2.2 = 1
  · simp [hu, (show (t : ℝ) ≠ 0 by exact_mod_cast (by omega : t ≠ 0))]
  · simp [hu]

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem pure_circle_budget (t : ℕ) (ht : 1 ≤ t) (m : Bool) (ψ : ℕ) :
    Summable (fun i : PureIndex 1 =>
      (pureRate (pureData t ht m) ψ i : ℝ) * ‖(pureJump 2 1 i : UnitAddCircle)‖) := by
  let s := pureData t ht m
  let E : Set (PureAllIndex 1) := {i | 0 < i.1}
  let e := purePositiveIndexEquiv 1
  let R : PureIndex 1 → ℝ≥0 := fun i => pureAllRate s ψ (e i).1
  have hm := pureAll_circle_budget_summable (r := 1) s (by norm_num) (by norm_num) ht ψ
  have hmE := hm.subtype (· ∈ E)
  have hmR : Summable (fun i : PureIndex 1 =>
      (R i : ℝ) * ‖(pureJump 2 1 i : UnitAddCircle)‖) := by
    simpa only [Function.comp_def, e, R, pureAllJump_positive_eq] using
      hmE.comp_injective e.injective
  apply hmR.congr
  intro i
  rcases pureAllRate_positive_compatible s (by norm_num)
      (by simpa [phasePeriod] using (show 0 < t by omega)) ψ i with h | h
  · change (pureAllRate s ψ (e i).1 : ℝ) * _ = _
    rw [h]
  · simp only [h, norm_zero, mul_zero]

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem pureCircleMeasure_eq_unmarked (t : ℕ) (ht : 1 ≤ t) (m : Bool) (ψ : ℕ) :
    pureCircleMeasure (r := 1) (pureData t ht m) ψ =
      LambertDigits.Digits.Laws.circlePush LambertDigits.Digits.Laws.unmarkedCircleLaw := by
  rw [pureCircleMeasure_eq_poissonCircleLaw]
  apply circleMeasure_eq_of_fourier
  intro h
  have hm := pure_circle_budget t ht m ψ
  rw [poissonCircleLaw_fourier _ _ hm h, LambertDigits.Digits.Laws.circleFourier_circlePush,
    LambertDigits.Digits.Laws.unmarkedCircleLaw_fourier, LambertDigits.Digits.Laws.fourierLimitMinus]
  apply congrArg Complex.exp
  have hs := poissonCircleFourierTerm_summable (pureRate (r := 1) (pureData t ht m) ψ)
    (pureJump 2 1) hm h
  rw [hs.tsum_prod' hs.prod_factor]
  apply tsum_congr
  intro n
  rw [(hs.prod_factor n).tsum_prod' (hs.prod_factor n).prod_factor]
  simp only [pureRate_eq, pureJump, LambertDigits.Digits.Laws.betaMinus, LambertDigits.Digits.Laws.binaryColumnCharacter,
    tsum_fintype, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, pow_one,
    Nat.cast_ofNat, Nat.cast_one]
  rw [tsum_eq_single (1 : ℤ)]
  · norm_num [mul_div_assoc, div_eq_mul_inv]
  · intro c hc
    simp [hc]

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem proxyCircleMeasure_eq_unmarked (t : ℕ) (ht : 1 ≤ t) (m : Bool) (ψ : ℕ) :
    proxyCircleMeasure (r := 1) (localData t ht m) ψ =
      LambertDigits.Digits.Laws.circlePush LambertDigits.Digits.Laws.unmarkedCircleLaw := by
  rw [proxyCircleMeasure_eq_pureCircleMeasure (pureData t ht m)
    (by norm_num) (by norm_num) ht ψ, pureCircleMeasure_eq_unmarked]

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem proxyCircleLaw_eq_unmarked (t : ℕ) (ht : 1 ≤ t) (m : Bool) (ψ : ℕ) :
    proxyCircleLaw (r := 1) (localData t ht m) ψ =
      LambertDigits.Digits.Laws.finiteCirclePush LambertDigits.Digits.Laws.unmarkedCircleLaw := by
  apply Subtype.ext
  exact proxyCircleMeasure_eq_unmarked t ht m ψ

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
def number (t : ℕ) (m : Bool) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.seriesValue 2 (fun n => (2 : ℤ) ^ (t * primeCount m n))

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem number_eq_series (t : ℕ) (ht : 1 ≤ t) (m : Bool) :
    number t m = LambertDigits.Resonance.ZeroBlocks.seriesValue 2 (localData t ht m).coeff := by
  unfold number
  congr 1
  funext n
  exact (localData_coeff t ht m n).symm

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem number_nonneg (t : ℕ) (m : Bool) : 0 ≤ number t m := by
  unfold number LambertDigits.Resonance.ZeroBlocks.seriesValue
  apply tsum_nonneg
  intro n
  positivity

/-- Paper: cor:res-omega-powers (Corollary 3.14), reused data/model statement.
-/
theorem number_word_probability_positive (L v : ℕ) (hv : v < 2 ^ L) :
    0 < LambertDigits.Digits.Laws.binaryWordMass LambertDigits.Digits.Laws.unmarkedCircleLaw L v :=
  (pow_pos LambertDigits.Digits.Laws.binaryParityLower_pos L).trans_le
    (LambertDigits.Digits.Laws.unmarkedCircleLaw_word_bounds L v hv).1

end LambertDigits.Binary.PrimeFactorPowers

/-! ## Signed Lambert data, series identity, and model -/

namespace LambertDigits.Binary

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
def plusLambertData : GeneralLocalData (2 ^ 1) where
  two_le_a := by norm_num
  S₀ := {2}
  S₀_prime := by intro p hp; simp only [mem_singleton] at hp; subst p; exact Nat.prime_two
  G := fun _ v => (v : ℤ) + 1
  H := fun _ v => 1 - (v : ℤ)
  G_zero := by intros; norm_num
  G_one := by intros; norm_num
  H_zero := by intros; norm_num
  K := 2
  two_le_K := le_rfl
  C := fun _ => 1
  one_le_C := by intros; rfl
  G_growth := by
    intro p hp hnot v
    have hv : (v : ℝ) + 1 ≤ (2 : ℝ) ^ v := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := v))
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (v : ℝ) + 1)] using hv
  H_growth := by
    intro p hp v
    have hv : (v : ℝ) + 1 ≤ (2 : ℝ) ^ v := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := v))
    simp only [Int.cast_sub, Int.cast_one, Int.cast_natCast, one_mul]
    exact (abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) v], by linarith⟩)

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
def plusLambertCoeff (n : ℕ) : ℤ := plusLambertData.coeff n

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
def oddDivisorProduct (n : ℕ) : ℤ :=
  ∏ p ∈ n.factorization.support.erase 2, ((n.factorization p : ℤ) + 1)

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem plusLambertCoeff_eq_local (n : ℕ) :
    plusLambertCoeff n = (1 - (n.factorization 2 : ℤ)) * oddDivisorProduct n := by
  simp [plusLambertCoeff, GeneralLocalData.coeff, plusLambertData,
    oddDivisorProduct, Finset.sdiff_singleton_eq_erase]

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
private theorem tau_eq_prod_over {n : ℕ} (hn : 0 < n) (s : Finset ℕ)
    (hs : n.factorization.support ⊆ s) :
    LambertDigits.Resonance.ZeroBlocks.tauCoefficients n =
      ∏ p ∈ s, ((n.factorization p : ℤ) + 1) := by
  rw [LambertDigits.Resonance.ZeroBlocks.tauCoefficients, LambertDigits.Digits.Foundation.BinaryObstruction.tau,
    Nat.card_divisors (by omega), Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  change (∏ p ∈ n.factorization.support, ((n.factorization p : ℤ) + 1)) = _
  apply prod_subset hs
  intro p hp hnot
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
  simp [hz]

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
private theorem support_subset_insert_erase (n : ℕ) :
    n.factorization.support ⊆ insert 2 (n.factorization.support.erase 2) := by
  intro p hp
  by_cases hp2 : p = 2
  · simp [hp2]
  · exact mem_insert_of_mem (mem_erase.mpr ⟨hp2, hp⟩)

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem tauCoefficients_eq_two_factor {n : ℕ} (hn : 0 < n) :
    LambertDigits.Resonance.ZeroBlocks.tauCoefficients n =
      ((n.factorization 2 : ℤ) + 1) * oddDivisorProduct n := by
  rw [tau_eq_prod_over hn _ (support_subset_insert_erase n), prod_insert (notMem_erase _ _)]
  rfl

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem tauCoefficients_half_eq {n : ℕ} (hn : 0 < n) (hdiv : 2 ∣ n) :
    LambertDigits.Resonance.ZeroBlocks.tauCoefficients (n / 2) =
      (n.factorization 2 : ℤ) * oddDivisorProduct n := by
  have hn2 : 2 ≤ n := Nat.le_of_dvd hn hdiv
  have hn' : 0 < n / 2 := Nat.div_pos hn2 (by decide)
  have hv : 1 ≤ n.factorization 2 := by
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdiv
  have hf (p : ℕ) : (n / 2).factorization p =
      n.factorization p - (if p = 2 then 1 else 0) := by
    rw [Nat.factorization_div hdiv, Finsupp.tsub_apply, Nat.prime_two.factorization]
    simp [Finsupp.single_apply, eq_comm]
  have hs : (n / 2).factorization.support ⊆
      insert 2 (n.factorization.support.erase 2) := by
    intro p hp
    apply support_subset_insert_erase n
    apply Finsupp.mem_support_iff.mpr
    intro hz
    have hnz := Finsupp.mem_support_iff.mp hp
    simp [hf p, hz] at hnz
  rw [tau_eq_prod_over hn' _ hs, prod_insert (notMem_erase _ _)]
  have heq : ((n / 2).factorization 2 : ℤ) + 1 = (n.factorization 2 : ℤ) := by
    have hh : (n / 2).factorization 2 + 1 = n.factorization 2 := by
      rw [hf]
      simp only [↓reduceIte]
      omega
    exact_mod_cast hh
  rw [heq]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [hf]
  simp [(mem_erase.mp hp).1]

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem plusLambertCoeff_eq_tau_difference {n : ℕ} (hn : 0 < n) :
    plusLambertCoeff n = LambertDigits.Resonance.ZeroBlocks.tauCoefficients n -
      2 * (if 2 ∣ n then LambertDigits.Resonance.ZeroBlocks.tauCoefficients (n / 2) else 0) := by
  rw [plusLambertCoeff_eq_local, tauCoefficients_eq_two_factor hn]
  by_cases hdiv : 2 ∣ n
  · rw [if_pos hdiv, tauCoefficients_half_eq hn hdiv]
    ring
  · have hv : n.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hdiv
    simp [hdiv, hv]

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
def plusLambertValue : ℝ := ∑' n : ℕ+, 1 / ((2 : ℝ) ^ (n : ℕ) + 1)

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem four_pow_eq_two_pow_squared (n : ℕ) :
    (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem plusLambert_term_identity (n : ℕ+) :
    1 / ((2 : ℝ) ^ (n : ℕ) + 1) =
      1 / ((2 : ℝ) ^ (n : ℕ) - 1) -
        2 * (1 / ((4 : ℝ) ^ (n : ℕ) - 1)) := by
  have hx : (1 : ℝ) < 2 ^ (n : ℕ) :=
    one_lt_pow₀ (by norm_num) (by exact Nat.ne_of_gt n.pos)
  have hminus : (2 : ℝ) ^ (n : ℕ) - 1 ≠ 0 := by linarith
  have hplus : (2 : ℝ) ^ (n : ℕ) + 1 ≠ 0 := by positivity
  have hsquare : ((2 : ℝ) ^ (n : ℕ)) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [four_pow_eq_two_pow_squared]
  field_simp
  <;> ring

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem summable_plusLambert_terms :
    Summable (fun n : ℕ+ => 1 / ((2 : ℝ) ^ (n : ℕ) + 1)) := by
  have h2 := LambertDigits.Digits.Foundation.BinaryObstruction.summable_erdosBorwein_terms (B := 2) (by norm_num)
  have h4 := LambertDigits.Digits.Foundation.BinaryObstruction.summable_erdosBorwein_terms (B := 4) (by norm_num)
  exact (h2.sub (h4.mul_left 2)).congr (fun n => (plusLambert_term_identity n).symm)

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem plusLambertValue_eq_difference :
    plusLambertValue = LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 -
      2 * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 4 := by
  have h2 := LambertDigits.Digits.Foundation.BinaryObstruction.summable_erdosBorwein_terms (B := 2) (by norm_num)
  have h4 := LambertDigits.Digits.Foundation.BinaryObstruction.summable_erdosBorwein_terms (B := 4) (by norm_num)
  unfold plusLambertValue LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein
  simp_rw [plusLambert_term_identity]
  simpa only [Nat.cast_ofNat, tsum_mul_left] using h2.tsum_sub (h4.mul_left 2)

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
def evenDivisorTerm (n : ℕ) : ℝ :=
  if 2 ∣ n then (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n / 2) : ℝ) / (2 : ℝ) ^ n else 0

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem evenDivisorTerm_double (n : ℕ) :
    evenDivisorTerm (2 * n) = (LambertDigits.Digits.Foundation.BinaryObstruction.tau n : ℝ) / (4 : ℝ) ^ n := by
  simp only [evenDivisorTerm, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_mul]

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem evenDivisorTerm_hasSum :
    HasSum evenDivisorTerm (LambertDigits.Digits.Foundation.BinaryObstruction.coeffValue 4) := by
  have hi : Function.Injective (fun n : ℕ => 2 * n) := by
    intro m n h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have hz : ∀ n ∉ Set.range (fun k : ℕ => 2 * k), evenDivisorTerm n = 0 := by
    intro n hn
    have hd : ¬ 2 ∣ n := by
      rintro ⟨k, hk⟩
      exact hn ⟨k, hk.symm⟩
    simp [evenDivisorTerm, hd]
  apply (hi.hasSum_iff hz).mp
  have hh := (LambertDigits.Digits.Foundation.BinaryObstruction.summable_coeffTerms (B := 4) (by norm_num)).hasSum
  exact hh.congr_fun evenDivisorTerm_double

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem plusLambert_coeff_series_eq_difference :
    LambertDigits.Resonance.ZeroBlocks.seriesValue 2 plusLambertCoeff =
      LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 - 2 * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 4 := by
  have hs := (LambertDigits.Digits.Foundation.BinaryObstruction.summable_coeffTerms (B := 2) (by norm_num)).hasSum.sub
    (evenDivisorTerm_hasSum.mul_left 2)
  have hs' : HasSum (fun n : ℕ =>
      if n = 0 then 0 else (plusLambertCoeff n : ℝ) / (2 : ℝ) ^ n)
      (LambertDigits.Digits.Foundation.BinaryObstruction.coeffValue 2 - 2 * LambertDigits.Digits.Foundation.BinaryObstruction.coeffValue 4) := by
    apply hs.congr_fun
    intro n
    by_cases hn : n = 0
    · subst n
      simp [evenDivisorTerm, LambertDigits.Digits.Foundation.BinaryObstruction.tau]
    · simp only [if_neg hn]
      rw [plusLambertCoeff_eq_tau_difference (by omega)]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_ite,
        Int.cast_zero, LambertDigits.Resonance.ZeroBlocks.tauCoefficients, Int.cast_natCast]
      by_cases hd : 2 ∣ n <;> simp [evenDivisorTerm, hd] <;> ring
  have hsum : LambertDigits.Resonance.ZeroBlocks.seriesValue 2 plusLambertCoeff =
      ∑' n : ℕ, if n = 0 then 0 else (plusLambertCoeff n : ℝ) / (2 : ℝ) ^ n := by
    rw [← tsum_pnat_eq_tsum_of_eq_zero
      (f := fun n : ℕ => if n = 0 then 0 else (plusLambertCoeff n : ℝ) / (2 : ℝ) ^ n)
      (by simp)]
    unfold LambertDigits.Resonance.ZeroBlocks.seriesValue
    apply tsum_congr
    intro n
    simp [Nat.ne_of_gt n.pos]
  rw [hsum, hs'.tsum_eq,
    LambertDigits.Digits.Foundation.BinaryObstruction.coeffValue_eq_erdosBorwein (by norm_num : 2 ≤ (2 : ℕ)),
    LambertDigits.Digits.Foundation.BinaryObstruction.coeffValue_eq_erdosBorwein (by norm_num : 2 ≤ (4 : ℕ))]

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem plusLambertValue_eq_coeff_series :
    plusLambertValue = LambertDigits.Resonance.ZeroBlocks.seriesValue 2 plusLambertCoeff := by
  rw [plusLambertValue_eq_difference, plusLambert_coeff_series_eq_difference]

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem plusLambertValue_pos : 0 < plusLambertValue := by
  exact summable_plusLambert_terms.tsum_pos
    (fun n => by positivity) (1 : ℕ+) (by norm_num)

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
def plusLambertCircleLaw : FiniteMeasure UnitAddCircle :=
  proxyCircleLaw (r := 1) plusLambertData 0

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
instance plusLambertCircleLaw_probability :
    IsProbabilityMeasure (plusLambertCircleLaw : Measure UnitAddCircle) := by
  change IsProbabilityMeasure (proxyCircleMeasure (r := 1) plusLambertData 0)
  infer_instance

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
instance plusLambertCircleLaw_atomless :
    NullSingletonClass (plusLambertCircleLaw : Measure UnitAddCircle) :=
  proxyCircleMeasure_nullSingletonClass plusLambertData
    (by norm_num) (by norm_num) (by norm_num) 0

/-- Paper: cor:res-plus-lambert (Corollary 3.15), reused data/model statement.
-/
theorem plusLambert_word_mass_pos (L v : ℕ) (hv : v < 2 ^ L) :
    0 < ((plusLambertCircleLaw
      (LambertDigits.Digits.Laws.circleCylinder ((v : ℝ) / (2 : ℝ) ^ L)
        (((v : ℝ) + 1) / (2 : ℝ) ^ L)) : ℝ≥0) : ℝ) := by
  have h := proxyCircleLaw_word_mass_pos (r := 1) plusLambertData
    (by norm_num) (by norm_num) (by norm_num) 0 L v (by simpa using hv)
  simpa only [plusLambertCircleLaw, pow_one, Nat.cast_ofNat] using h

#check tau_eq_prod_over
#print axioms tau_eq_prod_over
#check support_subset_insert_erase
#print axioms support_subset_insert_erase

end LambertDigits.Binary

namespace LambertDigits.Resonance.Natural
open LambertDigits.Binary LambertDigits.Binary.PrimeFactorPowers LambertDigits.Digits.Laws

/-- Paper: cor:res-omega-powers (Corollary 3.14), nonnormality of either series.
-/
theorem primeFactorNotNormal_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (t : ℕ) (ht : 1 ≤ t) (m : Bool) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (number t m) := by
  have h := generalNotNormal_from_AS hAS (r := 1) (localData t ht m)
    (by norm_num) (by norm_num) ht
  simpa only [pow_one, ← number_eq_series] using h

/-- Paper: cor:res-omega-powers (Corollary 3.14), every original phase.
-/
theorem primeFactorPhaseWord_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (t : ℕ) (ht : 1 ≤ t) (m : Bool) (ψ : ℕ) (hψ : ψ < t)
    (L v : ℕ) (hv : v < 2 ^ L) :
    Tendsto (phaseWordNaturalFrequency 2 t ψ (number t m) L v) atTop
      (𝓝 (binaryWordMass unmarkedCircleLaw L v)) := by
  have h := (generalNaturalConclusion_of_theoremAS hAS (r := 1)
    (localData t ht m) (by norm_num) (by norm_num) ht).2.1
      ψ (by simpa [phasePeriod] using hψ) L v
  rw [proxyCircleLaw_eq_unmarked] at h
  simp only [pow_one, phasePeriod, Nat.gcd_one_left, Nat.div_one,
    signedCircleLaw, ← number_eq_series] at h
  rw [if_pos (number_nonneg t m)] at h
  norm_num only [Nat.cast_ofNat] at h
  have hs : ∀ᵐ x ∂unmarkedCircleLaw, x ∈ Set.Ico (0 : ℝ) 1 :=
    ae_mem_unitInterval_of_measure_eq_one _ (binaryCircleLaw_Ico poissonOne)
  rw [finiteCirclePush_circleCylinder_real _ hs] at h
  simpa only [unmarkedCircleLaw, ← binaryCircleLaw_wordMass_eq_Ico] using h

/-- Paper: cor:res-omega-powers (Corollary 3.14), unrestricted natural words.
-/
theorem primeFactorWord_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (t : ℕ) (ht : 1 ≤ t) (m : Bool) (L v : ℕ) (hv : v < 2 ^ L) :
    Tendsto (wordNaturalFrequency 2 (number t m) L v) atTop
      (𝓝 (binaryWordMass unmarkedCircleLaw L v)) ∧
    0 < binaryWordMass unmarkedCircleLaw L v := by
  refine ⟨?_, number_word_probability_positive L v hv⟩
  have h := word_natural_limit_of_phase_limits (by omega : 0 < t)
    (number t m) L v (fun _ : Fin t => binaryWordMass unmarkedCircleLaw L v)
    (fun ψ => primeFactorPhaseWord_from_AS hAS t ht m ψ.val ψ.isLt L v hv)
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ ht0] using h

/-- Paper: cor:res-omega-powers (Corollary 3.14), the unchanged zero-word mass.
-/
theorem primeFactorZeroMass : binaryWordMass unmarkedCircleLaw 1 0 =
    LambertDigits.Certificates.pZeroQTwo := by
  simpa [LambertDigits.Certificates.pZeroQTwo, unmarkedCircleLaw] using
    binaryCircleLaw_wordMass_eq_Ico poissonOne 1 0

/-- Paper: cor:res-omega-powers (Corollary 3.14), the existing numerical certificate.
-/
theorem primeFactorZero_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (t : ℕ) (ht : 1 ≤ t) (m : Bool) :
    Tendsto (wordNaturalFrequency 2 (number t m) 1 0) atTop
      (𝓝 LambertDigits.Certificates.pZeroQTwo) ∧
    (5140071734829 / 10 ^ 13 : ℝ) ≤ LambertDigits.Certificates.pZeroQTwo ∧
    LambertDigits.Certificates.pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ) := by
  refine ⟨?_, LambertDigits.Certificates.qTwo_zero_probability_interval⟩
  simpa only [primeFactorZeroMass] using
    (primeFactorWord_from_AS hAS t ht m 1 0 (by decide)).1

/-- Paper: cor:res-omega-powers (Corollary 3.14), both prime-factor counts.
The boolean `false` denotes omega and `true` denotes Omega.
-/
theorem primeFactorPowers_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (t : ℕ) (ht : 1 ≤ t) :
    (∀ m : Bool, ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (number t m)) ∧
    (∀ L v : ℕ, v < 2 ^ L →
      0 < binaryWordMass unmarkedCircleLaw L v ∧
      ∀ m : Bool, Tendsto (wordNaturalFrequency 2 (number t m) L v) atTop
        (𝓝 (binaryWordMass unmarkedCircleLaw L v))) ∧
    (∀ m : Bool, Tendsto (wordNaturalFrequency 2 (number t m) 1 0) atTop
      (𝓝 LambertDigits.Certificates.pZeroQTwo)) ∧
    (5140071734829 / 10 ^ 13 : ℝ) ≤ LambertDigits.Certificates.pZeroQTwo ∧
    LambertDigits.Certificates.pZeroQTwo ≤ (5140071734830 / 10 ^ 13 : ℝ) := by
  refine ⟨fun m => primeFactorNotNormal_from_AS hAS t ht m, ?_,
    fun m => (primeFactorZero_from_AS hAS t ht m).1,
    LambertDigits.Certificates.qTwo_zero_probability_interval⟩
  intro L v hv
  exact ⟨number_word_probability_positive L v hv,
    fun m => (primeFactorWord_from_AS hAS t ht m L v hv).1⟩

/-- Paper: cor:res-plus-lambert (Corollary 3.15), the original series.
-/
theorem plusLambertNotNormal_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 plusLambertValue := by
  have h := generalNotNormal_from_AS hAS (c := 2) (r := 1) (t := 1)
    plusLambertData (by norm_num) (by norm_num) (by norm_num)
  have hcoeff : plusLambertData.coeff = plusLambertCoeff := funext fun _ => rfl
  rw [plusLambertValue_eq_coeff_series]
  simpa only [pow_one, hcoeff] using h

/-- Paper: cor:res-plus-lambert (Corollary 3.15), natural word frequencies.
-/
theorem plusLambertWord_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (L v : ℕ) (hv : v < 2 ^ L) :
    Tendsto (wordNaturalFrequency 2 plusLambertValue L v) atTop
      (𝓝 ((plusLambertCircleLaw
        (circleCylinder ((v : ℝ) / (2 : ℝ) ^ L)
          (((v : ℝ) + 1) / (2 : ℝ) ^ L)) : ℝ≥0) : ℝ)) := by
  have h := (generalNaturalConclusion_of_theoremAS hAS (c := 2) (r := 1) (t := 1)
    plusLambertData (by norm_num) (by norm_num) (by norm_num)).2.2 L v
  have hs : LambertDigits.Resonance.ZeroBlocks.seriesValue 2 plusLambertData.coeff =
      plusLambertValue := plusLambertValue_eq_coeff_series.symm
  rw [show phasePeriod 1 1 = 1 by decide] at h
  simpa only [pow_one,
    Fin.sum_univ_one, Fin.val_zero, Nat.cast_one, div_one, hs,
    signedCircleLaw, if_pos plusLambertValue_pos.le,
    plusLambertCircleLaw, Nat.cast_ofNat] using h

/-- Paper: cor:res-plus-lambert (Corollary 3.15), the full natural conclusion.
-/
theorem plusLambert_from_AS (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    (¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 plusLambertValue) ∧
    IsProbabilityMeasure (plusLambertCircleLaw : Measure UnitAddCircle) ∧
    NullSingletonClass (plusLambertCircleLaw : Measure UnitAddCircle) ∧
    ∀ L v : ℕ, v < 2 ^ L →
      Tendsto (wordNaturalFrequency 2 plusLambertValue L v) atTop
        (𝓝 ((plusLambertCircleLaw
          (circleCylinder ((v : ℝ) / (2 : ℝ) ^ L)
            (((v : ℝ) + 1) / (2 : ℝ) ^ L)) : ℝ≥0) : ℝ)) ∧
      0 < ((plusLambertCircleLaw
        (circleCylinder ((v : ℝ) / (2 : ℝ) ^ L)
          (((v : ℝ) + 1) / (2 : ℝ) ^ L)) : ℝ≥0) : ℝ) := by
  refine ⟨plusLambertNotNormal_from_AS hAS, inferInstance, inferInstance, ?_⟩
  intro L v hv
  exact ⟨plusLambertWord_from_AS hAS L v hv, plusLambert_word_mass_pos L v hv⟩

#print axioms LambertDigits.Binary.PrimeFactorPowers.localData_coeff
#print axioms LambertDigits.Binary.PrimeFactorPowers.pureCircleMeasure_eq_unmarked
#print axioms LambertDigits.Binary.PrimeFactorPowers.proxyCircleLaw_eq_unmarked
#print axioms LambertDigits.Binary.PrimeFactorPowers.number_nonneg
#print axioms LambertDigits.Binary.plusLambertValue_eq_coeff_series
#print axioms LambertDigits.Binary.plusLambertValue_pos
#print axioms LambertDigits.Binary.plusLambert_word_mass_pos
#print axioms primeFactorNotNormal_from_AS
#print axioms primeFactorPhaseWord_from_AS
#print axioms primeFactorWord_from_AS
#print axioms primeFactorZeroMass
#print axioms primeFactorZero_from_AS
#print axioms primeFactorPowers_from_AS
#print axioms plusLambertNotNormal_from_AS
#print axioms plusLambertWord_from_AS
#print axioms plusLambert_from_AS

end LambertDigits.Resonance.Natural
