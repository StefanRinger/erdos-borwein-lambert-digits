import LambertDigits.Primes.ShortSums.LogTaylorPhase
import LambertDigits.Primes.ShortSums.Shift
import LambertDigits.Primes.ShortSums.WeightedSums

/-! # Complete finite shift and Taylor reduction to double sums -/

noncomputable section
open Complex Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

def bilinearTaylorPhase (k : ℕ) (t v : ℝ) (x y : ℕ) : ℂ :=
  Complex.exp (Complex.I *
    ((∑ j ∈ Finset.range k,
      logTaylorCoeff t v j * (x : ℝ) ^ (j + 1) * (y : ℝ) ^ (j + 1) : ℝ) : ℂ))

def bilinearTaylorSum (k : ℕ) (t v : ℝ) (m : ℕ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 m, ∑ y ∈ Finset.Icc 1 m, bilinearTaylorPhase k t v x y

theorem norm_logPhase (u t : ℝ) (n : ℕ) : ‖logPhase u t n‖ = 1 := by
  unfold logPhase
  rw [Complex.norm_exp]
  simp

theorem taylor_translation_error {N R m : ℕ} (hN : 1 ≤ N) (hNR : N ≤ R) (hR : R ≤ 2 * N)
    (k : ℕ) (t : ℝ) {u : ℝ} (hu : 0 < u) {x y : ℕ}
    (hx : x ≤ m) (hy : y ≤ m) :
    ‖(∑ n ∈ Finset.Ioc N R, logPhase u t (n + x * y)) -
      (∑ n ∈ Finset.Ioc N R, logPhase u t n *
        bilinearTaylorPhase k t ((n : ℝ) + u) x y)‖ ≤
      (N : ℝ) * |t| * ((m : ℝ) ^ (2 : ℕ) / (N : ℝ)) ^ (k + 1) := by
  have hNP : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hxy : (x : ℝ) * (y : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by
    have hnat : x * y ≤ m ^ (2 : ℕ) := by simpa only [pow_two] using Nat.mul_le_mul hx hy
    exact_mod_cast hnat
  have hv (n : ℕ) (hn : n ∈ Finset.Ioc N R) : (N : ℝ) ≤ (n : ℝ) + u := by
    have hnn : N < n := (Finset.mem_Ioc.mp hn).1
    have hnR : (N : ℝ) < n := by exact_mod_cast hnn
    linarith
  have h := norm_sum_logPhase_sub_logTaylor_le (Finset.Ioc N R) k t
    (fun n => (n : ℝ) + u) hNP
    (mul_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg y)) hv
  have hleft :
      (∑ n ∈ Finset.Ioc N R, Complex.exp (-Complex.I * (t : ℂ) *
        (Real.log ((n : ℝ) + u + (x : ℝ) * (y : ℝ)) : ℂ))) =
      ∑ n ∈ Finset.Ioc N R, logPhase u t (n + x * y) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [logPhase, Nat.cast_add, Nat.cast_mul, add_assoc, add_comm, add_left_comm]
  have hright :
      (∑ n ∈ Finset.Ioc N R, Complex.exp (-Complex.I * (t : ℂ) *
        ((Real.log ((n : ℝ) + u) + logTaylor k ((x : ℝ) * (y : ℝ) / ((n : ℝ) + u)) : ℝ) : ℂ))) =
      ∑ n ∈ Finset.Ioc N R, logPhase u t n * bilinearTaylorPhase k t ((n : ℝ) + u) x y := by
    apply Finset.sum_congr rfl
    intro n hn
    exact exp_logTaylorCoeff_sum k t ((n : ℝ) + u) (x : ℝ) (y : ℝ)
  rw [hleft, hright] at h
  apply h.trans
  have hcard : ((Finset.Ioc N R).card : ℝ) ≤ (N : ℝ) := by
    rw [Nat.card_Ioc]
    exact_mod_cast (show R - N ≤ N by omega)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right hcard (abs_nonneg t)
  · exact pow_le_pow_left₀ (div_nonneg (by positivity) hNP.le)
      (div_le_div_of_nonneg_right hxy hNP.le) _
  · positivity
  · positivity

def taylorPairs (m : ℕ) : Finset (ℕ × ℕ) := Finset.Icc 1 m ×ˢ Finset.Icc 1 m

theorem card_taylor_pairs (m : ℕ) : (taylorPairs m).card = m ^ (2 : ℕ) := by
  simp [taylorPairs, Nat.card_Icc, pow_two]

theorem taylor_pairs_nonempty {m : ℕ} (hm : 1 ≤ m) : (taylorPairs m).Nonempty := by
  exact ⟨(1, 1), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩⟩

theorem norm_taylor_mean_le {N R m : ℕ} (hR : R ≤ 2 * N)
    (k : ℕ) (t : ℝ) {u T : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (hT₀ : 0 ≤ T)
    (hT : ∀ v : ℝ, (N : ℝ) ≤ v → v ≤ 2 * (N : ℝ) + 1 →
      ‖bilinearTaylorSum k t v m‖ ≤ T) :
    ‖(∑ xy ∈ taylorPairs m, ∑ n ∈ Finset.Ioc N R,
      logPhase u t n * bilinearTaylorPhase k t ((n : ℝ) + u) xy.1 xy.2) /
        ((taylorPairs m).card : ℂ)‖ ≤ (N : ℝ) * T / (m : ℝ) ^ (2 : ℕ) := by
  have hexchange :
      (∑ xy ∈ taylorPairs m, ∑ n ∈ Finset.Ioc N R,
        logPhase u t n * bilinearTaylorPhase k t ((n : ℝ) + u) xy.1 xy.2) =
      ∑ n ∈ Finset.Ioc N R, logPhase u t n * bilinearTaylorSum k t ((n : ℝ) + u) m := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    rw [← Finset.mul_sum]
    congr 1
    exact Finset.sum_product _ _ _
  have hnorm :
      ‖∑ n ∈ Finset.Ioc N R, logPhase u t n * bilinearTaylorSum k t ((n : ℝ) + u) m‖ ≤
        (N : ℝ) * T := by
    calc
      _ ≤ ∑ _n ∈ Finset.Ioc N R, T := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro n hn
        rw [norm_mul, norm_logPhase, one_mul]
        have hNn : (N : ℝ) < n := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
        have hnN : (n : ℝ) ≤ 2 * (N : ℝ) := by
          exact_mod_cast ((Finset.mem_Ioc.mp hn).2.trans hR)
        apply hT <;> linarith
      _ = ((Finset.Ioc N R).card : ℝ) * T := by simp
      _ ≤ (N : ℝ) * T := by
        apply mul_le_mul_of_nonneg_right _ hT₀
        rw [Nat.card_Ioc]
        exact_mod_cast (show R - N ≤ N by omega)
  rw [hexchange, norm_div, Complex.norm_natCast, card_taylor_pairs, Nat.cast_pow]
  exact div_le_div_of_nonneg_right hnorm (sq_nonneg _)

/-- The entire finite preparation before the Korobov double-sum
estimate. The remainder is explicit; no exponential-sum assumption is introduced. -/
theorem logarithmic_sum_of_bilinear_bound {N R m : ℕ}
    (hN : 1 ≤ N) (hNR : N ≤ R) (hR : R ≤ 2 * N) (hm : 1 ≤ m)
    (k : ℕ) (t : ℝ) {u T : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (hT₀ : 0 ≤ T)
    (hT : ∀ v : ℝ, (N : ℝ) ≤ v → v ≤ 2 * (N : ℝ) + 1 →
      ‖bilinearTaylorSum k t v m‖ ≤ T) :
    ‖∑ n ∈ Finset.Ioc N R, logPhase u t n‖ ≤
      (N : ℝ) * T / (m : ℝ) ^ (2 : ℕ) + 2 * (m : ℝ) ^ (2 : ℕ) +
        (N : ℝ) * |t| * ((m : ℝ) ^ (2 : ℕ) / (N : ℝ)) ^ (k + 1) := by
  have hshift := norm_sum_le_shift_model (taylorPairs m) (taylor_pairs_nonempty hm)
    (fun xy => xy.1 * xy.2) (logPhase u t)
    (fun xy n => logPhase u t n * bilinearTaylorPhase k t ((n : ℝ) + u) xy.1 xy.2)
    N R (H := (m : ℝ) ^ (2 : ℕ))
    (E := (N : ℝ) * |t| * ((m : ℝ) ^ (2 : ℕ) / (N : ℝ)) ^ (k + 1))
    (by
      intro xy hxy
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      have hh : xy.1 * xy.2 ≤ m ^ (2 : ℕ) := by
        simpa only [pow_two] using Nat.mul_le_mul (Finset.mem_Icc.mp hx).2 (Finset.mem_Icc.mp hy).2
      exact_mod_cast hh)
    (fun n => (norm_logPhase u t n).le)
    (by
      intro xy hxy
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      exact taylor_translation_error hN hNR hR k t hu (Finset.mem_Icc.mp hx).2 (Finset.mem_Icc.mp hy).2)
  have hnorm := norm_taylor_mean_le hR k t hu hu₁ hT₀ hT
  linarith

#print axioms taylor_translation_error
#print axioms logarithmic_sum_of_bilinear_bound

end LambertDigits.Primes.ShortSums
