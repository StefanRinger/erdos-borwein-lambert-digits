import LambertDigits.Rates.BinaryEntropyBound
import LambertDigits.Rates.MeanRate
import LambertDigits.Rates.BasicRates

/-! The quantitative short-word entropy deficit from the genuine mean budget. -/
namespace LambertDigits.Rates.Arithmetic
open Filter Real
open scoped Classical Topology
noncomputable section
variable {a : ℕ}

theorem entropyRate_eq_sqrt {ν : ℝ} (hν : 1≤ν) :
    entropyRate ν = sqrt (budgetWeight ν) := by
  rw [entropyRate_eq_budget_root hν,sqrt_eq_rpow]

theorem entropySqrt_le_block {E h : ℝ} {ell : ℕ} (hE : 0<E) (hh : 0<h)
    (hell : 0<ell) (hlo : 2*h/(ell:ℝ)≤E) : sqrt (h/E)≤ell := by
  have hell0 : (0:ℝ)<ell := Nat.cast_pos.mpr hell
  have hell1 : (1:ℝ)≤ell := by exact_mod_cast hell
  have hm := (div_le_iff₀ hell0).mp hlo
  have hd : h/E≤(ell:ℝ)/2 := (div_le_div_iff₀ hE (by norm_num)).mpr (by nlinarith)
  apply sqrt_le_iff.mpr ⟨hell0.le,?_⟩
  exact hd.trans (by nlinarith)

/-- Optimized: every actual short-word deficit
has the square-root budget rate, uniformly in its positive word length. -/
theorem nat_entropy_rate_of_mean_budget (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (seq : ℕ→ℕ) {B : ℕ} (hB : 2≤B) (hseq : ∀ n,seq n<B)
    {C₀ : ℝ} (hC₀ : 0≤C₀)
    (hmean : ∀ᶠ Y : ℕ in atTop,
      meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤ C₀*budgetWeight (nu d Y)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop, ∀ r : ℕ, 0<r →
      entropyDeficit seq B r Y ≤ C*entropyRate (nu d Y)+2*(r:ℝ)/(ell d Y:ℝ) := by
  let h : ℝ := logb 2 (B:ℝ)
  let M : ℝ := max (2*h) C₀
  have hh : 0<h := digit_entropy_pos hB
  have hlog2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have hM2 : 2*h≤M := le_max_left _ _
  have hM : 0<M := by linarith
  let C : ℝ := 12*sqrt (M/h)+2/h+4+4*sqrt 2/(log 2*h)
  refine ⟨C, by dsimp [C]; positivity,?_⟩
  have hEsmall : ∀ᶠ Y : ℕ in atTop, M*budgetWeight (nu d Y)≤h/36 := by
    have hl := (budgetWeight_tendsto_zero.comp (nu_tendsto d)).const_mul M
    simpa only [mul_zero,Function.comp_apply] using
      hl.eventually_le_const (by nlinarith : M*0<h/36)
  filter_upwards [hmean,hEsmall,inverse_ell_le_budget_eventually d,wordBoundary_le_budget_eventually d,
    (budgetWeight_tendsto_zero.comp (nu_tendsto d)).eventually_le_const (by norm_num : (0:ℝ)<1/4),
    (nu_tendsto d).eventually_gt_atTop 1,d.wordLengthNat_tendsto.eventually_gt_atTop 0,
    eventually_ge_atTop (1:ℕ)] with Y hmean hEs hinv hboundary hWsmall hnu hell hY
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
  intro r hr
  have hdef := short_deficit_of_mean hB hseq (D_pos d Y) hell hr hE hEs hYell hYsqrt hmean'
  change entropyDeficit seq B r (Y:ℝ)≤12*sqrt (M*budgetWeight (nu d Y)/h)+
    2*(r:ℝ)/(ell d Y:ℝ)+2/((ell d Y:ℝ)*h)+4*(ell d Y:ℝ)/(Y:ℝ)+
    2*binEntropy (2*(ell d Y:ℝ)/(Y:ℝ))/(log 2*h) at hdef
  rw [hroot] at hdef
  dsimp only [C]
  nlinarith

#print axioms nat_entropy_rate_of_mean_budget
end
end LambertDigits.Rates.Arithmetic
