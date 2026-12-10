import LambertDigits.Additive.PowerPoissonMeans
import LambertDigits.Sieve.Endpoints

/-! # The unconditional two-site model with polynomially large gaps -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Collision
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
product-Poisson mean, for a general test of the two coordinates. -/
def poissonPairMean (μ : ℝ) (F : ℕ×ℕ → ℂ) : ℂ :=
  ∑' z : ℕ×ℕ, ((PaperParameter.poissonMass μ z.1*
    PaperParameter.poissonMass μ z.2 : ℝ) : ℂ)*F z

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
source mean of the two actual middle-prime counts. -/
def twoSiteMiddleMean (X u : ℝ) (b : ℕ) (F : ℕ×ℕ → ℂ) : ℂ :=
  (∑n∈LambertDigits.Arithmetic.Model.sample u,F (meanCount X u n,meanCount X u (n+b)))/(u : ℂ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the closed
sieve coupling works for every positive gap strictly below λ^12. -/
theorem wideTwoSiteCouplingEventually :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X, ∀b : ℕ, 0<b →
      (b : ℝ)<lambda X^12 → Nonempty (CountCoupling u (lambda X) 1
        (twoShiftSet b) (twoShiftPrimeWindow X u) 0) := by
  obtain ⟨N₀,ξ₀,_hN₀,_hξ₀,hUniform⟩ := LambertDigits.Sieve.model_lemma26_uniform
  filter_upwards [tendsto_sqrt_atTop.eventually_ge_atTop (max N₀ 2),
    lambda_tendsto.eventually_ge_atTop (max ξ₀ 2),
    eventually_lambda_le_two_loglog_u] with X hsqrt hlam hlog
  intro u hu b hb hbR
  have huN : N₀≤u := (le_max_left N₀ 2).trans (hsqrt.trans hu.1)
  have hu2 : 2≤u := (le_max_right N₀ 2).trans (hsqrt.trans hu.1)
  have hξ : ξ₀≤lambda X := (le_max_left ξ₀ 2).trans hlam
  have hlam2 : 2≤lambda X := (le_max_right ξ₀ 2).trans hlam
  have hT : ((twoShiftSet b).card : ℝ)≤lambda X^3 := by
    rw [two_shift_set_card hb.ne']
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) hlam2 3
    norm_num at hh ⊢
    linarith
  have hdiam : ∀t∈twoShiftSet b,∀v∈twoShiftSet b,
      |(t : ℝ)-v|<lambda X^12 := by
    intro t ht v hv
    have htN : t≤b := by rcases mem_two_shift_set.mp ht with h | h <;> omega
    have hvN : v≤b := by rcases mem_two_shift_set.mp hv with h | h <;> omega
    have htR : (t : ℝ)≤b := by exact_mod_cast htN
    have hvR : (v : ℝ)≤b := by exact_mod_cast hvN
    apply lt_of_le_of_lt (abs_le.mpr ⟨?_,?_⟩) hbR <;>
      linarith [Nat.cast_nonneg (α := ℝ) t,Nat.cast_nonneg (α := ℝ) v]
  exact hUniform u (lambda X) huN hξ (hlog u hu.1) 1 (by decide)
    (by simpa using Real.one_le_rpow (by linarith : 1≤u) (by norm_num : (0 : ℝ)≤1/8))
    (twoShiftSet b) (twoShiftPrimeWindow X u) hT hdiam
    (fun p hp => two_shift_prime_window_mem (by linarith) hp) 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the two
Poisson coordinates have the actual product law for every bounded test. -/
theorem twoSitePoissonMeanEq {b : ℕ} (hb : b≠0) (ps : Finset ℕ) (F : ℕ×ℕ → ℂ) :
    poissonVectorMean (twoShiftSet b) ps
      (fun z => F (z (twoShiftZero b),z (twoShiftRight b))) =
      poissonPairMean (mean ps) F := by
  unfold poissonVectorMean poissonPairMean
  simp_rw [two_shift_prod hb]
  exact (twoShiftVectorEquiv hb).tsum_eq (fun z : ℕ×ℕ =>
    ((PaperParameter.poissonMass (mean ps) z.1*
      PaperParameter.poissonMass (mean ps) z.2 : ℝ) : ℂ)*F z)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
arithmetic coordinate test reads the two genuine middle-prime counts. -/
theorem twoSiteSourceMeanEq {X u : ℝ} (hu : 0≤u) (b : ℕ) (F : ℕ×ℕ → ℂ) :
    uVectorMean u (twoShiftSet b) (twoShiftPrimeWindow X u)
      (fun z => F (z (twoShiftZero b),z (twoShiftRight b))) =
      twoSiteMiddleMean X u b F := by
  unfold uVectorMean twoSiteMiddleMean
  congr 1
  apply sum_congr rfl
  intro n hn
  have hn0 : n≠0 := by have hi := (mem_Ioc.mp hn).1; omega
  dsimp only
  rw [count_eq_mean_count (twoShiftZero b) hu (by simpa [twoShiftZero] using hn0),
    count_eq_mean_count (twoShiftRight b) hu (by
      change n+b≠0
      omega)]
  simp only [twoShiftZero,twoShiftRight,Nat.add_zero]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every pair
expectation is coupled separately before the exponent pairs are summed. -/
theorem wideTwoSiteTestUniform :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X, ∀b : ℕ, 0<b →
      (b : ℝ)<lambda X^12 → ∀F : ℕ×ℕ → ℂ, ∀M : ℝ,
      (∀z,‖F z‖≤M) →
      ‖twoSiteMiddleMean X u b F-poissonPairMean (mean (twoShiftPrimeWindow X u)) F‖≤
        16*M/lambda X^4+M/u := by
  filter_upwards [wideTwoSiteCouplingEventually,tendsto_sqrt_atTop.eventually_ge_atTop 2]
    with X hC hsqrt
  intro u hu b hb hbR F M hF
  obtain ⟨C⟩ := hC u hu b hb hbR
  have hh := model_test_error_u C (hsqrt.trans hu.1)
    (fun z => F (z (twoShiftZero b),z (twoShiftRight b))) (fun z => hF _)
  rw [twoSiteSourceMeanEq ((sqrt_nonneg X).trans hu.1),twoSitePoissonMeanEq hb.ne'] at hh
  exact hh

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), independent
Poisson coordinates factor a product test, after both series are summable. -/
theorem poissonPairProduct {μ : ℝ} (hμ : 0≤μ) (F G : ℕ → ℂ)
    {M N : ℝ} (hF : ∀z,‖F z‖≤M) (hG : ∀z,‖G z‖≤N) :
    poissonPairMean μ (fun z => F z.1*G z.2)=
      singlePoissonMean μ F*singlePoissonMean μ G := by
  have hsF := singlePoissonMeanSummable hμ F hF
  have hsG := singlePoissonMeanSummable hμ G hG
  unfold poissonPairMean singlePoissonMean
  rw [tsum_mul_tsum_of_summable_norm hsF.norm hsG.norm]
  apply tsum_congr
  intro z
  push_cast
  ring

end LambertDigits.Additive
