import LambertDigits.Binary.ProxyWindowSources
import LambertDigits.Binary.TruncatedData

/-!
# Exact weights of the finite proxy source windows

The retained rational weight and its subcell factor give the original
truncated coefficient exactly. Bounds and a common base-power denominator
are uniform in the positive source integer at each fixed finite cutoff.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary
open FiniteEncoding

def finiteProxySourceWeight {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k n : ℕ) : ℝ :=
  (c : ℝ)^proxySubcell r t n * (retainedWeight d sites k n : ℝ)

theorem exists_finiteProxySourceWeight_bound {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (sites : Finset ℕ) (k : ℕ)
    (hc : 2 ≤ c) (hr : 1 ≤ r) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, |finiteProxySourceWeight (r := r) d sites k n| ≤ A := by
  obtain ⟨M, hM, hbound⟩ := retainedWeight_bounded d sites k
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
  refine ⟨(c : ℝ)^r * (M : ℝ), by positivity, ?_⟩
  intro n
  have hw : |(retainedWeight d sites k n : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hbound n
  have hpow : (c : ℝ)^proxySubcell r t n ≤ (c : ℝ)^r :=
    pow_le_pow_right₀ hc1 (Nat.le_of_lt (proxySubcell_lt (by omega) t n))
  rw [finiteProxySourceWeight, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) _)]
  exact mul_le_mul hpow hw (abs_nonneg _) (by positivity)

theorem exists_finiteProxySourceWeight_denominator {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (sites : Finset ℕ) (k : ℕ) (hr : 1 ≤ r) :
    ∃ b : ℕ, ∀ n : ℕ, ∃ z : ℤ,
      ((c^r : ℕ) : ℝ)^b * finiteProxySourceWeight (r := r) d sites k n = z := by
  obtain ⟨b, numerator, hden⟩ := retainedWeight_base_denominator d sites k hr
  refine ⟨b, ?_⟩
  intro n
  refine ⟨(c : ℤ)^proxySubcell r t n * numerator n, ?_⟩
  have hd : ((c^r : ℕ) : ℝ)^b * (retainedWeight d sites k n : ℝ) = (numerator n : ℝ) := by
    exact_mod_cast hden n
  unfold finiteProxySourceWeight
  calc
    _ = (c : ℝ)^proxySubcell r t n *
        (((c^r : ℕ) : ℝ)^b * (retainedWeight d sites k n : ℝ)) := by ring
    _ = _ := by rw [hd]; push_cast; rfl

theorem cut_scaled_source_eq_proxy {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) (hc : 2 ≤ c) (hS : d.S₀ ⊆ sites) (m n : ℕ) :
    ((c^r : ℕ) : ℝ)^m * (((d.cut sites k).coeff n : ℝ) / ((c^r : ℕ) : ℝ)^n) =
      ((c^r : ℕ) : ℝ)^((m : ℤ) - proxyHeight r t n) *
        finiteProxySourceWeight (r := r) d sites k n := by
  have hB0 : ((c^r : ℕ) : ℝ) ≠ 0 := by positivity
  rw [proxy_identity hc (d.cut sites k) n, sourceType_cut,
    typeWeight_cut_source d sites k (phasePeriod r t) n hS]
  unfold finiteProxySourceWeight
  rw [zpow_sub₀ hB0, zpow_natCast, zpow_neg]
  ring

def finiteProxyFourierWeight {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) (h : ℤ) (j : ℤ) (ρ : Fin r)
    (γ : FiniteProxyLabel d sites k (phasePeriod r t)) : ℝ :=
  (h : ℝ) * (c : ℝ)^ρ.val * (finiteProxyWeight d sites k (phasePeriod r t) γ : ℝ) *
    ((c^r : ℕ) : ℝ)^(-j)

def finiteProxyFourierWindowMean {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k ψ : ℕ) (h : ℤ) (J : ℕ) : ℝ → ℂ :=
  finiteProxyWindowMean (r := r) d sites k ψ (Ioc (-(J : ℤ)) (J : ℤ))
    (fun j => finiteProxyFourierWeight (r := r) d sites k h j.val)

def finiteProxyFourierWindowLimit {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k ψ : ℕ) (h : ℤ) (J : ℕ) : ℂ :=
  finiteProxyWindowLimit (r := r) d sites k ψ (Ioc (-(J : ℤ)) (J : ℤ))
    (fun j => finiteProxyFourierWeight (r := r) d sites k h j.val)

/-- The actual finite-dimensional test is precisely the Fourier phase of
its complete weighted source window. -/
theorem finiteProxyFourierArgument_eq_source_window {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (sites : Finset ℕ) (k : ℕ)
    (hr : 0 < r) (hq : 0 < phasePeriod r t) (m N : ℕ) (h : ℤ) (J : Finset ℤ)
    (hN : ∀ j ∈ J, ∀ n : ℕ, 0 < n → proxyHeight r t n = (m : ℤ) + j → n ≤ N) :
    finiteProxyWindowArgument (r := r) d sites k J (fun j => finiteProxyFourierWeight (r := r) d sites k h j.val) m =
      (h : ℝ) * ∑ n ∈ (Ioc 0 N).filter (fun n => proxyHeight r t n - (m : ℤ) ∈ J),
        ((c^r : ℕ) : ℝ)^((m : ℤ) - proxyHeight r t n) *
          finiteProxySourceWeight (r := r) d sites k n := by
  rw [finiteProxyWindowArgument_eq_source_sum d sites k hr hq m N J
    (finiteProxyFourierWeight (r := r) d sites k h) hN, mul_sum]
  apply sum_congr rfl
  intro n hn
  unfold finiteProxyFourierWeight
  rw [finiteProxyWeight_source d sites k hq n]
  dsimp only [finiteProxySourceSubcell]
  rw [neg_sub]
  unfold finiteProxySourceWeight
  ring

#print axioms exists_finiteProxySourceWeight_bound
#print axioms exists_finiteProxySourceWeight_denominator
#print axioms cut_scaled_source_eq_proxy
#print axioms finiteProxyFourierArgument_eq_source_window

end LambertDigits.Binary
