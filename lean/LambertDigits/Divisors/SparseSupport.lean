import LambertDigits.Thin.PrimePowers
import LambertDigits.Thin.Rankin

/-!
# Logarithmic slice vanishing and sparse support

The existing local Möbius inversion and Rankin estimate are applied with
an arbitrary logarithmic constant. Reduced residue classes are retained
for the periodic twist; divisors of a supported coefficient remain units.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: the logarithmic slice conclusion used by
the first comparison, restricted to the reduced residue classes of the twist. -/
def HasLogarithmicSliceVanishing (c : ℕ → ℤ) (d : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 0 < m → Nat.Coprime m d →
    ∀ p v : ℕ, p.Prime → 1 ≤ v → m.factorization p = v →
      K * Real.log (2 * (m : ℝ)) < ((p ^ v : ℕ) : ℝ) →
        LambertDigits.Thin.sliceSum c p v m = 0

/-- `eq:pisot-support-count`: local Möbius inversion transfers logarithmic
slice vanishing to every prime-power factor of a supported coefficient. -/
theorem primePower_bound_of_logarithmic_slices {c : ℕ → ℤ} {d : ℕ}
    (hunit : ∀ a : ℕ, 0 < a → c a ≠ 0 → Nat.Coprime a d)
    (hslice : HasLogarithmicSliceVanishing c d) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℕ, 0 < a → c a ≠ 0 →
      ∀ p v : ℕ, p.Prime → 1 ≤ v → a.factorization p = v →
        ((p ^ v : ℕ) : ℝ) ≤ K * Real.log (2 * (a : ℝ)) := by
  obtain ⟨K, hK, hs⟩ := hslice
  refine ⟨K, hK, ?_⟩
  intro a ha hca p v hp hv hav
  by_contra hpow
  apply hca
  apply LambertDigits.Thin.coefficient_eq_zero_of_slices ha hav
  intro m hm hma hmv
  have hmd : Nat.Coprime m d := (hunit a ha hca).of_dvd_left hma
  have hmaR : (m : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd ha hma
  have hlog : K * Real.log (2 * (m : ℝ)) ≤ K * Real.log (2 * (a : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Real.log_le_log (by positivity)
    nlinarith
  exact hs m hm hmd p v hp hv hmv (hlog.trans_lt (lt_of_not_ge hpow))

/-- `eq:pisot-support-count`: supported coefficients have only
logarithmically small prime factors. -/
theorem prime_divisor_bound_of_logarithmic_slices {c : ℕ → ℤ} {d : ℕ}
    (hunit : ∀ a : ℕ, 0 < a → c a ≠ 0 → Nat.Coprime a d)
    (hslice : HasLogarithmicSliceVanishing c d) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℕ, 0 < a → c a ≠ 0 →
      ∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ K * Real.log (2 * (a : ℝ)) := by
  obtain ⟨K, hK, hpow⟩ := primePower_bound_of_logarithmic_slices hunit hslice
  refine ⟨K, hK, ?_⟩
  intro a ha hca p hp hpa
  have hv : 0 < a.factorization p := hp.factorization_pos_of_dvd ha.ne' hpa
  have hsmall : p ≤ p ^ a.factorization p := le_self_pow hp.one_le hv.ne'
  exact (Nat.cast_le.mpr hsmall).trans (hpow a ha hca p (a.factorization p) hp hv rfl)

/-- `eq:pisot-support-count`: the existing Rankin estimate applies to
any positive logarithmic prime-factor constant, without a coefficient hypothesis. -/
theorem sparseSupport_of_logarithmic_prime_bound (S : Set ℕ) (K : ℝ) (hK : 0 < K)
    (hprime : ∀ a : ℕ, 0 < a → a ∈ S →
      ∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ K * Real.log (2 * (a : ℝ))) :
    LambertDigits.Thin.HasSparseSupport S := by
  let k := 2 * K
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨C₀, hC₀, hCe⟩ := LambertDigits.Thin.rankin_logarithmic_eventually k hk
  have hylarge : ∀ᶠ t : ℝ in atTop, 1 ≤ k * Real.log t := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 / k)] with t ht
    have hh := mul_le_mul_of_nonneg_left ht hk.le
    simpa only [mul_one_div_cancel hk.ne'] using hh
  have hevent : ∀ᶠ t : ℝ in atTop,
      2 ≤ t ∧ (LambertDigits.Thin.supportCount S t : ℝ) ≤ 1 + C₀ * t ^ ((1 : ℝ) / 10) := by
    filter_upwards [hCe, hylarge, eventually_ge_atTop (2 : ℝ)] with t hct hyt ht
    refine ⟨ht, ?_⟩
    have hpr : ∀ n : ℕ, n ∈ S → 1 ≤ n → (n : ℝ) ≤ t →
        ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ k * Real.log t := by
      intro n hn hAn hnt p hp hpn
      have hn0 : 0 < n := by omega
      have ht0 : 0 < t := by linarith
      have hlog : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log t := by
        calc
          _ ≤ Real.log (2 * t) := Real.log_le_log (by positivity) (by nlinarith)
          _ = Real.log 2 + Real.log t := Real.log_mul (by norm_num) ht0.ne'
          _ ≤ 2 * Real.log t := by
            have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) ht
            linarith
      calc
        (p : ℝ) ≤ K * Real.log (2 * (n : ℝ)) := hprime n hn0 hn p hp hpn
        _ ≤ K * (2 * Real.log t) := mul_le_mul_of_nonneg_left hlog hK.le
        _ = k * Real.log t := by dsimp [k]; ring
    have hrc := LambertDigits.Thin.supportCount_le_rankin_with_exceptions (s := (1 : ℝ) / 20)
      (by norm_num) (by norm_num) (by linarith : 1 ≤ t) hyt S 1 hpr
    exact hrc.trans (by
      simpa only [Nat.cast_one, neg_div] using (add_le_add (le_refl (1 : ℝ)) hct))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hevent
  let C := 1 + C₀ + max T 1 + 1
  have hC : 0 < C := by
    dsimp [C]
    have hm : 1 ≤ max T 1 := le_max_right _ _
    linarith
  refine ⟨C, hC, ?_⟩
  intro t ht
  have hp : 1 ≤ t ^ ((1 : ℝ) / 10) := Real.one_le_rpow ht (by norm_num)
  have hp0 : 0 ≤ t ^ ((1 : ℝ) / 10) := zero_le_one.trans hp
  have hCC : 1 + C₀ ≤ C := by
    dsimp [C]
    have hm : 1 ≤ max T 1 := le_max_right _ _
    linarith
  by_cases htT : T ≤ t
  · calc
      (LambertDigits.Thin.supportCount S t : ℝ) ≤ 1 + C₀ * t ^ ((1 : ℝ) / 10) := (hT t htT).2
      _ ≤ (1 + C₀) * t ^ ((1 : ℝ) / 10) := by nlinarith
      _ ≤ C * t ^ ((1 : ℝ) / 10) := mul_le_mul_of_nonneg_right hCC hp0
  · have htC : t ≤ C := by
      have hm : T ≤ max T 1 := le_max_left _ _
      dsimp [C]
      linarith
    exact (LambertDigits.Thin.supportCount_le (zero_le_one.trans ht)).trans
      (htC.trans (by nlinarith [mul_le_mul_of_nonneg_left hp hC.le]))

/-- `eq:pisot-support-count`: the first comparison implies the printed
one-tenth power counting bound for the actual coefficient support. -/
theorem sparse_support_of_logarithmic_slices {c : ℕ → ℤ} {d : ℕ}
    (hunit : ∀ a : ℕ, 0 < a → c a ≠ 0 → Nat.Coprime a d)
    (hslice : HasLogarithmicSliceVanishing c d) :
    LambertDigits.Thin.HasSparseSupport (Function.support c) := by
  obtain ⟨K, hK, hp⟩ := prime_divisor_bound_of_logarithmic_slices hunit hslice
  exact sparseSupport_of_logarithmic_prime_bound (Function.support c) K hK hp

#print axioms primePower_bound_of_logarithmic_slices
#print axioms prime_divisor_bound_of_logarithmic_slices
#print axioms sparseSupport_of_logarithmic_prime_bound
#print axioms sparse_support_of_logarithmic_slices

end LambertDigits.Divisors
