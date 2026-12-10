import LambertDigits.Rates.Effective.MeanEntropyExact
import LambertDigits.Rates.Effective.MeanWordThreshold
import LambertDigits.Rates.Effective.CoverageSmallErrors
import LambertDigits.Rates.Effective.ArithmeticTests

/-! # Explicit finite transfer to the printed short-word entropy rate

`thm:rate`, `eq:rate-deficit`.
Every constant and threshold is a literal term in the finite mean bound.
The whole printed range `2*r ≤ ell` is preserved.
-/
noncomputable section
open Filter Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical Topology
namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- An exposed enlargement of the supplied mean entropy coefficient. -/
def entropyBudgetConstant (B : ℕ) (C : ℝ) : ℝ := max (2*logb 2 (B:ℝ)) C

/-- Direct logarithmic-mass threshold for the finite entropy transfer. -/
def entropyNuThreshold (B : ℕ) (C : ℝ) : ℝ :=
  max (wordNuThreshold C)
    (weightedBudgetThreshold (18*entropyBudgetConstant B C/logb 2 (B:ℝ)))

/-- Explicit entropy coefficient at natural scales, written using powers. -/
def naturalEntropyConstant (B : ℕ) (C : ℝ) : ℝ :=
  12*(entropyBudgetConstant B C/logb 2 (B:ℝ))^(1/2:ℝ)+
    2/logb 2 (B:ℝ)+4+4*(2:ℝ)^(1/2:ℝ)/(log 2*logb 2 (B:ℝ))

/-- Explicit entropy coefficient at real scales. -/
def effectiveEntropyConstant (B : ℕ) (C : ℝ) : ℝ :=
  naturalEntropyConstant B C+2/(log 2*logb 2 (B:ℝ))+1

/-- One mass threshold for every later entropy-transfer scale. -/
def entropyMassThreshold (d : MStarDataDiv a) (B : ℕ) (C mass : ℝ) : ℝ :=
  max mass (max (arithmeticMassThreshold d B) (exp (entropyNuThreshold B C)))

theorem naturalEntropyConstant_pos {B : ℕ} (hB : 2 ≤ B) (C : ℝ) :
    0 < naturalEntropyConstant B C := by
  have hh := digit_entropy_pos hB
  have hM : 0 < entropyBudgetConstant B C :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  unfold naturalEntropyConstant
  positivity

theorem effectiveEntropyConstant_pos {B : ℕ} (hB : 2 ≤ B) (C : ℝ) :
    0 < effectiveEntropyConstant B C := by
  have hh := digit_entropy_pos hB
  have hlog : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hC := naturalEntropyConstant_pos hB C
  unfold effectiveEntropyConstant
  positivity

theorem entropy_budget_small_at {B : ℕ} (hB : 2 ≤ B) {C x : ℝ}
    (hx : entropyNuThreshold B C ≤ x) :
    entropyBudgetConstant B C * budgetWeight x ≤ logb 2 (B:ℝ)/36 ∧
      budgetWeight x ≤ (1/4:ℝ) := by
  have hh := digit_entropy_pos hB
  have hweighted := (weighted_budget_le_half_at ((le_max_right _ _).trans hx)).2
  have hbound : entropyBudgetConstant B C * budgetWeight x ≤ logb 2 (B:ℝ)/36 := by
    have h := (div_le_iff₀ hh).mp
      (show 18*entropyBudgetConstant B C*budgetWeight x/logb 2 (B:ℝ) ≤ (1/2:ℝ) by
        convert hweighted using 1 <;> ring)
    linarith
  exact ⟨hbound, (word_budget_small_at ((le_max_left _ _).trans hx)).2⟩

/-- The finite deterministic entropy transfer with the entire printed
short-word range and an explicit coefficient. -/
theorem nat_entropy_rate_of_mean_budget_at (d : MStarDataDiv a)
    (seq : ℕ → ℕ) {B : ℕ} (hB : 2 ≤ B) (hseq : ∀ n, seq n < B)
    (C₀ : ℝ) (Y : ℕ) (hY : 1 ≤ Y)
    (hthreshold : entropyNuThreshold B C₀ ≤ nu d Y)
    (hsmall : 1/(ell d Y:ℝ) ≤ budgetWeight (nu d Y) ∧
      (ell d Y:ℝ)/Y ≤ budgetWeight (nu d Y))
    (hmean : meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤
      C₀*budgetWeight (nu d Y)) :
    ∀ r : ℕ, 0 < r → 2*r ≤ ell d Y →
      entropyDeficit seq B r Y ≤ naturalEntropyConstant B C₀*entropyRate (nu d Y) := by
  let h : ℝ := logb 2 (B:ℝ)
  let M : ℝ := entropyBudgetConstant B C₀
  have hh : 0 < h := digit_entropy_pos hB
  have hlog2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hM2 : 2*h ≤ M := le_max_left _ _
  have hM : 0 < M := by linarith
  obtain ⟨hEs, hWsmall⟩ := entropy_budget_small_at hB hthreshold
  change M*budgetWeight (nu d Y) ≤ h/36 at hEs
  obtain ⟨hinv, hboundary⟩ := hsmall
  have hnu : 1 < nu d Y :=
    (one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le
      ((wordNuThreshold_ge_exp_one C₀).trans ((le_max_left _ _).trans hthreshold))
  have hell : 0 < ell d Y := by have h := word_length_ge_two d Y; omega
  have hY0 : (0:ℝ)<Y := Nat.cast_pos.mpr hY
  have hW : 0<budgetWeight (nu d Y) :=
    mul_pos (rpow_pos_of_pos (activeNu_pos d (Y:ℝ)) _) (log_pos hnu)
  change budgetWeight (nu d Y)≤1/4 at hWsmall
  have hE : 0<M*budgetWeight (nu d Y) := mul_pos hM hW
  have hlo : 2*h/(ell d Y:ℝ)≤M*budgetWeight (nu d Y) := by
    have h1 := mul_le_mul_of_nonneg_left hinv (show 0≤2*h by positivity)
    have h2 := mul_le_mul_of_nonneg_right hM2 hW.le
    have h1' : 2*h/(ell d Y:ℝ)≤2*h*budgetWeight (nu d Y) := by
      simpa only [mul_one_div] using h1
    exact h1'.trans h2
  have hYell : 4*(ell d Y:ℝ)≤Y := by
    have hb := (div_le_iff₀ hY0).mp (hboundary.trans hWsmall)
    linarith
  have hYsqrt : 2*sqrt (h/(M*budgetWeight (nu d Y)))≤Y := by
    have hs := entropySqrt_le_block hE hh hell hlo
    linarith
  have hmean' : meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y≤M*budgetWeight (nu d Y) :=
    hmean.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hW.le)
  have hroot : sqrt (M*budgetWeight (nu d Y)/h) =
      sqrt (M/h)*entropyRate (nu d Y) := by
    rw [entropyRate_eq_sqrt hnu.le]
    rw [show M*budgetWeight (nu d Y)/h=(M/h)*budgetWeight (nu d Y) by ring]
    exact sqrt_mul (div_nonneg hM.le hh.le) _
  have hWrate : budgetWeight (nu d Y)≤entropyRate (nu d Y) := by
    rw [entropyRate_eq_budget_root hnu.le]
    exact self_le_rpow_of_le_one hW.le (by linarith) (by norm_num)
  have hsmall0 : 0≤2*(ell d Y:ℝ)/(Y:ℝ) := by positivity
  have hsmall1 : 2*(ell d Y:ℝ)/(Y:ℝ)≤1 := (div_le_one hY0).mpr (by linarith)
  have hbin := binaryEntropy_le_two_sqrt hsmall0 hsmall1
  have hsqrt : sqrt (2*(ell d Y:ℝ)/(Y:ℝ))≤sqrt 2*entropyRate (nu d Y) := by
    have hs := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hboundary (by norm_num : (0:ℝ)≤2))
    calc
      _ = sqrt (2*((ell d Y:ℝ)/(Y:ℝ))) := by congr 1; ring
      _ ≤ sqrt (2*budgetWeight (nu d Y)) := hs
      _ = _ := by rw [sqrt_mul (by norm_num : (0:ℝ)≤2),←entropyRate_eq_sqrt hnu.le]
  have hbin' : 2*binEntropy (2*(ell d Y:ℝ)/(Y:ℝ))/(log 2*h) ≤
      (4*sqrt 2/(log 2*h))*entropyRate (nu d Y) := by
    apply (div_le_iff₀ (mul_pos hlog2 hh)).mpr
    have hb := hbin.trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0:ℝ)≤2))
    have he : ((4*sqrt 2/(log 2*h))*entropyRate (nu d Y))*(log 2*h) =
      4*sqrt 2*entropyRate (nu d Y) := by field_simp [hlog2.ne',hh.ne']
    rw [he]
    linarith
  have hinv' : 2/((ell d Y:ℝ)*h)≤(2/h)*entropyRate (nu d Y) := by
    have hi := mul_le_mul_of_nonneg_left (hinv.trans hWrate) (show 0≤2/h by positivity)
    convert hi using 1 <;> ring
  have hboundary' : 4*(ell d Y:ℝ)/(Y:ℝ)≤4*entropyRate (nu d Y) := by
    have hi := mul_le_mul_of_nonneg_left (hboundary.trans hWrate) (by norm_num : (0:ℝ)≤4)
    convert hi using 1 <;> ring
  intro r hr hfit
  have hdef := short_deficit_of_mean_exact_uniform hB hseq (D_pos d Y) hell hr hfit hE hEs hYell hYsqrt hmean'
  change entropyDeficit seq B r (Y:ℝ)≤12*sqrt (M*budgetWeight (nu d Y)/h)+
    2/((ell d Y:ℝ)*h)+4*(ell d Y:ℝ)/(Y:ℝ)+
    2*binEntropy (2*(ell d Y:ℝ)/(Y:ℝ))/(log 2*h) at hdef
  rw [hroot] at hdef
  change entropyDeficit seq B r Y ≤ naturalEntropyConstant B C₀ * entropyRate (nu d Y)
  dsimp only [naturalEntropyConstant]
  rw [← sqrt_eq_rpow, ← sqrt_eq_rpow]
  nlinarith

/-- All finite entropy tests follow from the literal mass threshold. -/
theorem nat_entropy_rate_of_mean_mass_at (d : MStarDataDiv a)
    (seq : ℕ → ℕ) {B : ℕ} (hB : 2 ≤ B) (hseq : ∀ n, seq n < B)
    (C mass : ℝ) (Y : ℕ)
    (hmass : entropyMassThreshold d B C mass ≤ lambda d Y)
    (hmean : meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤
      C*budgetWeight (nu d Y)) :
    ∀ r : ℕ, 0 < r → 2*r ≤ ell d Y →
      entropyDeficit seq B r Y ≤ naturalEntropyConstant B C*entropyRate (nu d Y) := by
  have har : arithmeticMassThreshold d B ≤ lambda d Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hmass)
  have hE : exp (entropyNuThreshold B C) ≤ lambda d Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hmass)
  have hthreshold : entropyNuThreshold B C ≤ nu d Y := by
    simpa only [log_exp, nu, activeNu] using log_le_log (exp_pos _) hE
  have hnu : exp 1 ≤ nu d Y :=
    (wordNuThreshold_ge_exp_one C).trans ((le_max_left _ _).trans hthreshold)
  have hY := (lambda_large_scale d Y (mass_ge_4096 d B Y har)).1
  exact nat_entropy_rate_of_mean_budget_at d seq hB hseq C Y (by omega) hthreshold
    ⟨inverse_ell_le_budget_at d Y hnu, wordBoundary_le_budget_of_mass d B Y har⟩ hmean

#print axioms nat_entropy_rate_of_mean_budget_at
#print axioms nat_entropy_rate_of_mean_mass_at
end LambertDigits.Rates.Effective
