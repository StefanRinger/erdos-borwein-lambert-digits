import LambertDigits.Probability.PermutationsCountermodelBalances
import LambertDigits.Probability.PermutationBudget
import LambertDigits.Probability.CountermodelPrimeSequence

/-!
# An array counterexample for arbitrarily thin window families

All global smallness conditions, the affine hypothetical geometry and
the weighted moment conditions hold. The window family fixed in advance
has density 1/q→0 and absolute Poisson error 1+exp(−2) for every array.
-/
noncomputable section
open scoped BigOperators Classical Topology
open Filter
namespace LambertDigits.Probability

/-- The same concrete prime sequence as in the affine counterexample. -/
def thinWindowArray (n : ℕ) :
    ReadField Unit (countermodelPrime n * countermodelPrime n) (countermodelPrime n) :=
  thinWindowField (countermodelPrime n)

def thinWindowArraySchema (n : ℕ) :
    WindowScheme (thinWindowArray n) 1 (1 / (countermodelPrime n : ℝ)) 1 :=
  thinWindowSchema (countermodelPrime n)

theorem thin_window_array_geometry (n : ℕ) :
    Geometry (thinWindowArray n) (countermodelPrime n * countermodelPrime n) 1
      (countermodelPrime n) (fun _ _ => countermodelPrime n) :=
  thin_window_geometry (countermodelPrime n)

/-- Since c=1, this is already the required small quantity c*K/J. -/
theorem thin_window_array_k_zero :
    Tendsto (fun n => (thinWindowArray n).Kbar /
      (countermodelPrime n * countermodelPrime n : ℕ)) atTop (𝓝 0) := by
  have h := (permutation_budget_div_one.comp countermodel_prime_tendsto).mul countermodel_prime_inv_zero
  simp only [mul_zero] at h
  apply h.congr
  intro n
  dsimp only [Function.comp_apply]
  rw [show (thinWindowArray n).Kbar = permutationBudget (countermodelPrime n) from
    thin_window_kbar (countermodelPrime n)]
  have hq : (countermodelPrime n : ℝ) ≠ 0 := by exact_mod_cast (countermodel_prime_pos n).ne'
  push_cast
  field_simp

/-- The actual conditional square sum is separately small. -/
theorem thin_window_array_s2_zero :
    Tendsto (fun n => (thinWindowArray n).S2 /
      (countermodelPrime n * countermodelPrime n : ℕ)) atTop (𝓝 0) := by
  have h := harmonic_sum_div_zero.comp countermodel_prime_tendsto
  apply h.congr
  intro n
  exact (thin_window_s2_normalized (countermodelPrime n)).symm

theorem thin_window_array_flambda_one (n : ℕ) :
    (thinWindowArray n).Flambda (fun _ _ => 1) =
      (countermodelPrime n * countermodelPrime n : ℕ) :=
  thin_window_flambda_one (countermodelPrime n)

theorem thin_window_array_qlambda_one (n : ℕ) :
    (thinWindowArray n).Qlambda (fun _ _ => 1) =
      (countermodelPrime n * countermodelPrime n : ℕ) :=
  thin_window_qlambda_one (countermodelPrime n)

/-- The required weighted first-moment balance even holds without error. -/
theorem thin_window_array_first_identity (n : ℕ) :
    (thinWindowArray n).Flambda (fun _ _ => 1) =
      (thinWindowArray n).Qlambda (fun _ _ => 1) := by
  rw [thin_window_array_flambda_one, thin_window_array_qlambda_one]

/-- The normalized pair count tends to the target square sum per cell, namely one. -/
theorem thin_window_array_p2_one :
    Tendsto (fun n => (thinWindowArray n).P2 /
      (countermodelPrime n * countermodelPrime n : ℕ)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub countermodel_prime_inv_zero
  simp only [sub_zero] at h
  apply h.congr
  intro n
  rw [show (thinWindowArray n).P2 =
      (countermodelPrime n : ℝ) * ((countermodelPrime n : ℝ) - 1) from
    thin_window_p2 (countermodelPrime n)]
  have hq : (countermodelPrime n : ℝ) ≠ 0 := by exact_mod_cast (countermodel_prime_pos n).ne'
  push_cast
  field_simp

/-- The window family becomes arbitrarily thin relative to the entire cell field. -/
theorem thin_window_array_density_zero :
    Tendsto (fun n => (((thinWindowArraySchema n).window ()).card : ℝ) /
      (countermodelPrime n * countermodelPrime n : ℕ)) atTop (𝓝 0) := by
  have h := countermodel_prime_inv_zero
  apply h.congr
  intro n
  exact (thin_window_density_exact (countermodelPrime n)).symm

/-- No fixed positive density lower bound can hold even eventually. -/
theorem thin_window_array_no_fixed_density :
    ¬ ∃ kap : ℝ, 0 < kap ∧ ∀ᶠ n in atTop,
      kap * (countermodelPrime n * countermodelPrime n : ℕ) ≤
        (((thinWindowArraySchema n).window ()).card : ℝ) := by
  rintro ⟨kap, hkap, hbound⟩
  have hsmall := countermodel_prime_inv_zero.eventually_lt_const hkap
  obtain ⟨n, hn, hs⟩ := (hbound.and hsmall).exists
  have hJ : (0 : ℝ) < (countermodelPrime n * countermodelPrime n : ℕ) := by
    exact_mod_cast Nat.mul_pos (countermodel_prime_pos n) (countermodel_prime_pos n)
  have hr := (le_div_iff₀ hJ).mpr hn
  rw [show (((thinWindowArraySchema n).window ()).card : ℝ) /
      (countermodelPrime n * countermodelPrime n : ℕ) = 1 / (countermodelPrime n : ℝ) from
    thin_window_density_exact (countermodelPrime n)] at hr
  exact (not_lt_of_ge hr) hs

/-- The absolute error is exactly the same positive value for every array. -/
theorem thin_window_array_error_pi (n : ℕ) :
    (thinWindowArray n).windowError (thinWindowArraySchema n)
      (fun _ _ => 1) (fun _ => Real.pi) = 1 + Real.exp (-2) :=
  thin_window_error_pi (countermodelPrime n)

/-- Hence the extension to arbitrarily thin windows already fails at θ=π. -/
theorem thin_window_array_error_non_zero :
    ¬ Tendsto (fun n => (thinWindowArray n).windowError (thinWindowArraySchema n)
      (fun _ _ => 1) (fun _ => Real.pi)) atTop (𝓝 0) := by
  intro h
  have hc : Tendsto (fun n => (thinWindowArray n).windowError (thinWindowArraySchema n)
      (fun _ _ => 1) (fun _ => Real.pi)) atTop (𝓝 (1 + Real.exp (-2))) := by
    simpa only [thin_window_array_error_pi] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => 1 + Real.exp (-2)) atTop
        (𝓝 (1 + Real.exp (-2))))
  have he := tendsto_nhds_unique hc h
  linarith [Real.exp_pos (-2)]

#print axioms thin_window_array_k_zero
#print axioms thin_window_array_s2_zero
#print axioms thin_window_array_no_fixed_density
#print axioms thin_window_array_error_non_zero
end LambertDigits.Probability
