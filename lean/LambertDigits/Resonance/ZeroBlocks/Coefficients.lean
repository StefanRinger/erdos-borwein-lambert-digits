import LambertDigits.Resonance.ZeroBlocks.CoefficientsFoundations
import LambertDigits.Arithmetic.Model.Mertens
import LambertDigits.Digits.Foundation.BinaryObstruction.Series

/-!
# Coefficient examples, without additional hypotheses

The inclusion `𝓜_a ⊆ 𝓜_a*` uses the already proved Mertens-II theorem.
The divisor function is then a concrete member with full support, and its
coefficient series is identified with the actual Lambert series.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Resonance.ZeroBlocks

/-- All primes satisfy the active-prime condition with parameter one. -/
theorem activeMertens_all_primes : ActiveMertens {p : ℕ | Nat.Prime p} 1 := by
  classical
  have heq (x : ℝ) :
      activePrimeReciprocalSum {p : ℕ | Nat.Prime p} x = LambertDigits.Arithmetic.Model.primeReciprocal x := by
    unfold activePrimeReciprocalSum LambertDigits.Arithmetic.Model.primeReciprocal
      PrimeGapNormality.Prime.mertensPrimeReciprocalSum
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    exact if_pos (Nat.mem_primesLE.mp hp).2
  obtain ⟨b, hb⟩ := LambertDigits.Arithmetic.Model.exists_tendsto_primeReciprocal_sub_log_log
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hb 1 (by norm_num)
  refine ⟨|b| + 1, by positivity, eventually_atTop.mpr ⟨X₀, ?_⟩⟩
  intro x hx
  rw [heq, one_mul]
  have hclose : |LambertDigits.Arithmetic.Model.primeReciprocal x - Real.log (Real.log x) - b| < 1 := by
    simpa only [Real.dist_eq] using hX₀ x hx
  calc
    |LambertDigits.Arithmetic.Model.primeReciprocal x - Real.log (Real.log x)| ≤
        |LambertDigits.Arithmetic.Model.primeReciprocal x - Real.log (Real.log x) - b| + |b| :=
      by simpa only [sub_add_cancel] using
        abs_add_le (LambertDigits.Arithmetic.Model.primeReciprocal x - Real.log (Real.log x) - b) b
    _ ≤ |b| + 1 := by linarith

/-- An ordinary class witness gives an extended witness with no exceptional
primes and with every prime active. -/
def MData.toStar {a : ℕ} (d : MData a) : MStarData a where
  two_le_a := d.two_le_a
  S₀ := ∅
  S₀_prime := by simp
  P₀ := {p : ℕ | Nat.Prime p}
  P₀_prime := fun _ hp => hp
  P₀_disjoint := by simp
  G := fun _ => d.G
  H := fun _ _ => 1
  G_zero := fun _ _ _ => d.G_zero
  G_one_active := fun _ _ => d.G_one
  G_one_inactive := by intro p hp _ hnp; exact (hnp hp).elim
  H_zero := by simp
  K := d.K
  two_le_K := d.two_le_K
  C := fun _ => 1
  one_le_C := by simp
  G_growth := fun _ _ _ => d.growth
  H_growth := by simp
  κ₀ := 1
  κ₀_pos := by norm_num
  active_mertens := activeMertens_all_primes

@[simp] theorem MData.toStar_coeff {a : ℕ} (d : MData a) (n : ℕ) :
    d.toStar.coeff n = d.coeff n := by
  simp [MStarData.coeff, MData.toStar, MData.coeff]

/-- The paper's stated inclusion of coefficient classes. -/
theorem IsM.isMStar {a : ℕ} {g : ℕ → ℤ} (hg : IsM a g) : IsMStar a g := by
  obtain ⟨d, hd⟩ := hg
  exact ⟨d.toStar, fun n hn => by simpa using hd n hn⟩

theorem IsM.nonneg {a : ℕ} {g : ℕ → ℤ} (hg : IsM a g) {n : ℕ} (hn : 0 < n) :
    0 ≤ g n := by
  obtain ⟨d, hd⟩ := hg
  rw [hd n hn]
  exact prod_nonneg (fun _ _ => Int.natCast_nonneg _)

/-- The divisor function as an integer-valued coefficient sequence. -/
def tauCoefficients (n : ℕ) : ℤ := LambertDigits.Digits.Foundation.BinaryObstruction.tau n

/-- Local divisor factors `v+1`, with the elementary bound `v+1 ≤ 2^v`. -/
def tauData : MData 2 where
  two_le_a := by decide
  G := fun v => v + 1
  G_zero := rfl
  G_one := rfl
  K := 2
  two_le_K := le_rfl
  growth := by
    intro v
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := v)))

theorem tauCoefficients_isM : IsM 2 tauCoefficients := by
  refine ⟨tauData, fun n hn => ?_⟩
  simp only [tauCoefficients, LambertDigits.Digits.Foundation.BinaryObstruction.tau, MData.coeff, tauData]
  rw [Nat.card_divisors (Nat.ne_of_gt hn), Nat.cast_prod]
  simp only [Nat.support_factorization]

theorem tauCoefficients_isMStar : IsMStar 2 tauCoefficients :=
  tauCoefficients_isM.isMStar

theorem tauCoefficients_nonneg (n : ℕ) : 0 ≤ tauCoefficients n := by
  exact Int.natCast_nonneg _

theorem tauCoefficients_ne_zero {n : ℕ} (hn : 0 < n) : tauCoefficients n ≠ 0 := by
  have ht : 0 < LambertDigits.Digits.Foundation.BinaryObstruction.tau n := by
    apply Finset.card_pos.mpr
    exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, Nat.ne_of_gt hn⟩⟩
  unfold tauCoefficients
  exact_mod_cast Nat.ne_of_gt ht

theorem tau_supportProportion {N : ℕ} (hN : 0 < N) :
    supportProportion tauCoefficients N = 1 := by
  classical
  have hf : (Ioc 0 N).filter (fun n => tauCoefficients n ≠ 0) = Ioc 0 N := by
    apply filter_eq_self.mpr
    intro n hn
    exact tauCoefficients_ne_zero (mem_Ioc.mp hn).1
  simp only [supportProportion, hf, Nat.card_Ioc, Nat.sub_zero]
  exact div_self (by exact_mod_cast Nat.ne_of_gt hN)

/-- The divisor coefficients have full natural support. -/
theorem tau_supportDensity : supportDensity tauCoefficients = 1 := by
  unfold supportDensity
  have h : (supportProportion tauCoefficients) =ᶠ[atTop] fun _ => (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact tau_supportProportion hN
  rw [liminf_congr h, liminf_const]

/-- The equality with the actual Lambert series uses the already proved
positive-divisor Lambert identity. -/
theorem seriesValue_tau_eq_erdosBorwein {B : ℕ} (hB : 2 ≤ B) :
    seriesValue B tauCoefficients = LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B := by
  rw [← LambertDigits.Digits.Foundation.BinaryObstruction.coeffValue_eq_erdosBorwein hB]
  unfold seriesValue LambertDigits.Digits.Foundation.BinaryObstruction.coeffValue
  simpa only [tauCoefficients, Int.cast_natCast] using
    (tsum_pnat_eq_tsum_of_eq_zero
      (f := fun n : ℕ => (LambertDigits.Digits.Foundation.BinaryObstruction.tau n : ℝ) / (B : ℝ) ^ n)
      (by simp [LambertDigits.Digits.Foundation.BinaryObstruction.tau]))

#print axioms IsM.isMStar
#print axioms tauCoefficients_isMStar
#print axioms tau_supportDensity
#print axioms seriesValue_tau_eq_erdosBorwein

end LambertDigits.Resonance.ZeroBlocks
