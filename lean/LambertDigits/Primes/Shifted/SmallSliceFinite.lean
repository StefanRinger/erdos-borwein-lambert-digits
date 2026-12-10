import LambertDigits.Divisors.SparseSupport
import LambertDigits.Rates.ChebyshevSharp

/-! # Arbitrarily small logarithmic slices force finite unit support -/

noncomputable section
open Filter Finset Real
open scoped Classical BigOperators Topology
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false

/-- The subpolynomial window conclusion, with its threshold permitted
to depend on the requested positive logarithmic constant. -/
def HasEventuallySmallLogSlices (c : ℕ → ℤ) (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ m : ℕ in atTop,
    0<m → Nat.Coprime m d → ∀ p v : ℕ, p.Prime → 1≤v → m.factorization p=v →
      ε*log (2*(m : ℝ))<((p^v : ℕ) : ℝ) → LambertDigits.Thin.sliceSum c p v m=0

/-- Local inversion retains every arbitrarily small logarithmic
constant, although the original slice assertion is only eventual. -/
theorem eventually_primePower_bound_of_small_slices {c : ℕ → ℤ} {d : ℕ}
    (hunit : ∀ a : ℕ, 0<a → c a≠0 → Nat.Coprime a d)
    (hs : HasEventuallySmallLogSlices c d) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ a : ℕ in atTop, 0<a → c a≠0 → ∀ p v : ℕ,
      p.Prime → 1≤v → a.factorization p=v →
        ((p^v : ℕ) : ℝ)≤ε*log (2*(a : ℝ)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hs ε hε)
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually_ge_atTop ((M : ℝ)/ε),
    eventually_ge_atTop (1 : ℕ)] with a haL ha1
  intro ha hca p v hp hv hav
  by_contra hpow
  have hlarge : ε*log (2*(a : ℝ))<((p^v : ℕ) : ℝ) := lt_of_not_ge hpow
  have hMa : (M : ℝ)≤ε*log (2*(a : ℝ)) := by
    have hl := Real.log_le_log (show (0 : ℝ)<a by exact_mod_cast ha)
      (show (a : ℝ)≤2*a by nlinarith [Nat.cast_nonneg (α := ℝ) a])
    have hh := (div_le_iff₀ hε).mp (haL.trans hl)
    nlinarith
  apply hca
  apply LambertDigits.Thin.coefficient_eq_zero_of_slices ha hav
  intro m hm hma hmv
  have hpvm : p^v∣m := by
    rw [← hmv]
    exact Nat.ordProj_dvd m p
  have hMle : M≤m := by
    have hh : (M : ℝ)<m := hMa.trans_lt (hlarge.trans_le
      (by exact_mod_cast Nat.le_of_dvd hm hpvm))
    exact_mod_cast hh.le
  have hlog : ε*log (2*(m : ℝ))≤ε*log (2*(a : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hε.le
    apply Real.log_le_log (by positivity)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_dvd ha hma)) (by norm_num)
  exact hM m hMle hm ((hunit a ha hca).of_dvd_left hma) p v hp hv hmv
    (hlog.trans_lt hlarge)

/-- Bounding every full prime power bounds the integer by the least
common multiple of the corresponding initial interval. -/
theorem dvd_lcmUpto_of_primePower_bound {a N : ℕ} (ha : 0<a)
    (hbound : ∀ p : ℕ, p.Prime → 0<a.factorization p →
      p^(a.factorization p)≤N) : a∣Nat.lcmUpto N := by
  apply (Nat.factorization_le_iff_dvd ha.ne' (Nat.lcmUpto_ne_zero N)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hv : 0<a.factorization p
    · have hmem : p^(a.factorization p)∈Icc 1 N :=
        mem_Icc.mpr ⟨one_le_pow₀ hp.one_le, hbound p hp hv⟩
      have hdvd : p^(a.factorization p)∣Nat.lcmUpto N :=
        Finset.dvd_lcm hmem
      exact (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero N)).mp hdvd
    · simp only [Nat.eq_zero_of_not_pos hv, zero_le]
  · simp only [Nat.factorization_eq_zero_of_not_prime a hp, zero_le]

/-- Fibonacci subsums: an integer support with arbitrarily small
logarithmic prime-power bounds is finite, by the elementary global
Chebyshev bound for the least common multiple.
-/
theorem finite_support_of_small_slices {c : ℕ → ℤ} {d : ℕ}
    (hunit : ∀ a : ℕ, 0<a → c a≠0 → Nat.Coprime a d)
    (hs : HasEventuallySmallLogSlices c d) : (Function.support c).Finite := by
  let ε : ℝ := 1/(4*log 4)
  have hlog4 : 0<log (4 : ℝ) := Real.log_pos (by norm_num)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hevent : ∀ᶠ a : ℕ in atTop, c a=0 := by
    filter_upwards [eventually_primePower_bound_of_small_slices hunit hs hε,
      eventually_ge_atTop (2 : ℕ)] with a hb ha2
    by_contra hca
    have ha : 0<a := by omega
    have hlog : 0<log (a : ℝ) := Real.log_pos (by exact_mod_cast ha2)
    let N := ⌊ε*log (2*(a : ℝ))⌋₊
    have haR : (2 : ℝ)≤a := by exact_mod_cast ha2
    have hNl : (N : ℝ)≤ε*log (2*(a : ℝ)) :=
      Nat.floor_le (mul_nonneg hε.le (Real.log_nonneg (by linarith)))
    have hdvd : a∣Nat.lcmUpto N := dvd_lcmUpto_of_primePower_bound ha (by
      intro p hp hv
      exact Nat.le_floor (hb ha hca p (a.factorization p) hp hv rfl))
    have hsize : log (a : ℝ)≤log (Nat.lcmUpto N : ℝ) :=
      Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.lcmUpto_pos N) hdvd))
    rw [← Chebyshev.psi_eq_log_lcmUpto] at hsize
    have hpsi := LambertDigits.Rates.psi_nat_le_mul_log_four N
    have hmul := mul_le_mul_of_nonneg_right hNl hlog4.le
    have hlog2 : log (2*(a : ℝ))≤2*log (a : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have hh := Real.log_le_log (by norm_num : (0 : ℝ)<2) (show (2 : ℝ)≤a by exact_mod_cast ha2)
      linarith
    have heps : ε*log (4 : ℝ)=1/4 := by dsimp [ε]; field_simp
    have hsmall : ε*log (2*(a : ℝ))*log 4≤(1/2)*log (a : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hlog2 (mul_nonneg hε.le hlog4.le)
      nlinarith [heps]
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
  apply (Finset.finite_toSet (range N)).subset
  intro a ha
  simp only [Finset.mem_coe, mem_range]
  by_contra hn
  exact ha (hN a (Nat.le_of_not_gt hn))

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.eventually_primePower_bound_of_small_slices
#print axioms LambertDigits.Primes.Shifted.dvd_lcmUpto_of_primePower_bound
#print axioms LambertDigits.Primes.Shifted.finite_support_of_small_slices
