import LambertDigits.Foundations.Canonical.Binary.ProxyWindowApproximation
import LambertDigits.Binary.ProxyWindowModel
import LambertDigits.Binary.PoissonWindow
import LambertDigits.Binary.LimitPassage
import LambertDigits.Foundations.Canonical.Binary.Assumptions

/-!
# From actual finite marked hitting laws to the cutoff circle laws

The input records only finite joint characteristic statistics of literal
source counts. Their finite Poisson exponents converge to the actual
cutoff model. Exact integer left cancellation and geometric right-tail
control connect those counts to the original series orbit on the same
logarithmically full set of scales.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary

theorem finiteProxyFourierWindowLimit_eq_model_window {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (sites : Finset ℕ) (k ψ : ℕ) (h : ℤ) (J : ℕ) :
    finiteProxyFourierWindowLimit (r := r) d sites k ψ h J =
      Complex.exp (∑ i ∈ poissonColumnWindow
          (Fin r × FiniteProxyLabel d sites k (phasePeriod r t)) J,
        (finiteProxyModelRate (r := r) d sites k ψ i : ℂ) *
          (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * finiteProxyModelJump (r := r) d sites k i) - 1)) := by
  unfold finiteProxyFourierWindowLimit finiteProxyWindowLimit
  congr 1
  calc
    _ = ∑ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∑ ρ : Fin r,
        ∑ γ : FiniteProxyLabel d sites k (phasePeriod r t),
          (finiteProxyRate d sites k ψ j ρ γ : ℂ) *
            (LambertDigits.Digits.Laws.phaseChar (finiteProxyFourierWeight d sites k h j ρ γ) - 1) :=
      Finset.sum_coe_sort _ (fun j : ℤ => ∑ ρ : Fin r,
        ∑ γ : FiniteProxyLabel d sites k (phasePeriod r t),
          (finiteProxyRate d sites k ψ j ρ γ : ℂ) *
            (LambertDigits.Digits.Laws.phaseChar (finiteProxyFourierWeight d sites k h j ρ γ) - 1))
    _ = _ := by
      simp only [poissonColumnWindow, sum_product, Fintype.sum_prod_type,
        finiteProxyModelRate, finiteProxyModelJump, finiteProxyFourierWeight, mul_assoc]

theorem finiteProxyFourierWindowLimit_tendsto {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    {sites : Finset ℕ} (hprime : ∀ p ∈ sites, Nat.Prime p) (hS : d.S₀ ⊆ sites)
    (k ψ : ℕ) (h : ℤ) :
    Tendsto (finiteProxyFourierWindowLimit (r := r) d sites k ψ h) atTop
      (𝓝 (LambertDigits.Digits.Laws.circleFourier (proxyCircleMeasure (r := r) (d.cut sites k) ψ) h)) := by
  rw [proxyCircleMeasure_cut_eq_finiteProxyModel d hc hr ht hprime hS k ψ]
  have hh := poissonColumnWindow_fourier_tendsto
    (finiteProxyModelRate (r := r) d sites k ψ) (finiteProxyModelJump (r := r) d sites k)
    (finiteProxyModel_circle_budget_summable d hc hr ht hprime hS k ψ) h
  apply hh.congr
  intro J
  exact (finiteProxyFourierWindowLimit_eq_model_window d sites k ψ h J).symm

/-- The finite-dimensional hitting input gives the actual cutoff circle law;
no circle convergence or normality statement is part of that input. -/
theorem generalScaleLaw_cut_of_finiteProxyHittingLaw {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    {sites : Finset ℕ} (hprime : ∀ p ∈ sites, Nat.Prime p) (hS : d.S₀ ⊆ sites)
    (k : ℕ) (hfinite : FiniteProxyHittingLaw (r := r) d sites k) :
    generalScaleLaw (r := r) (d.cut sites k) := by
  obtain ⟨𝒴, h𝒴, hhit⟩ := hfinite
  refine ⟨𝒴, h𝒴, ?_⟩
  intro ψ hψ
  apply LambertDigits.Digits.Laws.finiteMeasure_tendsto_of_circleFourier
  intro h
  obtain ⟨b, K, hK, happ⟩ := exists_finiteProxyWindow_approximation d sites k hc hr ht hS h
  have hB : 2 ≤ c^r := hc.trans (Nat.le_self_pow (by omega) c)
  have hBr : (1 : ℝ) < (c^r : ℕ) := by exact_mod_cast (by omega : 1 < c^r)
  have hpow : Tendsto (fun J : ℕ => (((c^r : ℕ) : ℝ)⁻¹)^J) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hBr)
  have herr : Tendsto (fun n : ℕ => K * (((c^r : ℕ) : ℝ)⁻¹)^(n+b)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (hpow.comp (tendsto_add_atTop_nat b)).const_mul K
  have hlim : Tendsto (phaseFourierScaleMean (c^r) (phasePeriod r t) ψ
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c^r) (d.cut sites k).coeff) h)
      (atTop ⊓ 𝓟 𝒴)
      (𝓝 (LambertDigits.Digits.Laws.circleFourier (proxyCircleMeasure (r := r) (d.cut sites k) ψ) h)) := by
    apply tendsto_of_cutoff_approximation
      _ (fun n => finiteProxyFourierWindowMean (r := r) d sites k ψ h (n+b))
      (fun n => finiteProxyFourierWindowLimit (r := r) d sites k ψ h (n+b)) _
      (fun n => K * (((c^r : ℕ) : ℝ)⁻¹)^(n+b)) (finiteProxyFarTailBound (r := r) d h)
    · intro n
      exact hhit ψ hψ (Ioc (-((n+b : ℕ) : ℤ)) ((n+b : ℕ) : ℤ))
        (fun j => finiteProxyFourierWeight (r := r) d sites k h j.val)
    · exact (finiteProxyFourierWindowLimit_tendsto d hc hr ht hprime hS k ψ h).comp
        (tendsto_add_atTop_nat b)
    · exact herr
    · exact (finiteProxyFarTailBound_tendsto (r := r) d h).mono_left inf_le_left
    · intro n
      exact (happ (n+b) (by omega) ψ).filter_mono inf_le_left
  apply hlim.congr'
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono
    (inf_le_left : atTop ⊓ 𝓟 𝒴 ≤ atTop)] with Y hY
  exact (circleFourier_phaseEmpirical (c^r) (phasePeriod r t) ψ
    (LambertDigits.Resonance.ZeroBlocks.seriesValue (c^r) (d.cut sites k).coeff) hY h).symm

/-- The cutoff contract reduces to the exact marked hitting laws. -/
theorem finiteCodeCircleLaws_of_hitting_laws {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hfinite : ∀ P k : ℕ, 2 ≤ P → 2 ≤ k → (∀ p ∈ d.S₀, p ≤ P) →
      FiniteProxyHittingLaw (r := r) d P.primesLE k) : FiniteCodeCircleLaws (r := r) d := by
  intro P k hP hk hS
  apply generalScaleLaw_cut_of_finiteProxyHittingLaw d hc hr ht
    (fun p hp => Nat.prime_of_mem_primesLE hp)
    (fun p hp => Nat.mem_primesLE.mpr ⟨hS p hp, d.S₀_prime p hp⟩) k
  exact hfinite P k hP hk hS

#print axioms finiteProxyFourierWindowLimit_tendsto
#print axioms generalScaleLaw_cut_of_finiteProxyHittingLaw
#print axioms finiteCodeCircleLaws_of_hitting_laws

end LambertDigits.Binary
