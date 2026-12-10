import LambertDigits.Rates.Pisot.NormalizedDigitEntropyRate
import LambertDigits.Rates.Definitions
import LambertDigits.Rates.MeanEntropyRate

/-! Entropy rate of the actual normalized greedy expansion at every natural scale. -/
noncomputable section
open Filter Real LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence MeasureTheory
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot
variable {a : ℕ} {β : ℝ}
set_option backward.isDefEq.respectTransparency false

/-- The actual long-word greedy entropy approaches the Parry entropy with
square-root budget rate, at the original natural reading scales. -/
theorem normalized_digit_entropy_rate (d : MStarDataDiv a) (hβ : IsPisot β)
    (hq : 2≤pisotDegree β) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℕ in atTop,
      logb 2 β-
        empiricalNamesEntropy (greedyDigit β (normalizedValue β (betaSeries β d.coeff)))
          (LambertDigits.Rates.Arithmetic.ell d Y) Y/(LambertDigits.Rates.Arithmetic.ell d Y:ℝ)≤
      C*entropyRate (LambertDigits.Rates.Arithmetic.nu d Y) := by
  obtain ⟨J,hJ,hgrid⟩:=LambertDigits.Normality.Divergence.Pisot.exists_admissible_grid (companionMatrix (minpoly ℤ β))
  obtain ⟨C,hC,hmain⟩:=normalized_near_scale_digit_entropy_rate d hβ hq J hJ hgrid
  let Bd : ℕ:=⌊β⌋₊+1
  let hd : ℝ:=logb 2 Bd
  have hhd : 0≤hd:=logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤Bd by dsimp [Bd]; omega))
  refine ⟨C+1+3*hd,by positivity,?_⟩
  have hseq : ∀n,greedyDigit β (normalizedValue β (betaSeries β d.coeff)) n<Bd:=by
    intro n
    have hx:=normalizedValue_mem_Ico hβ.1 (betaSeries β d.coeff)
    exact Nat.lt_succ_of_le (LambertDigits.Pisot.Parry.greedyDigit_le_floor (zero_le_one.trans hβ.1.le) ⟨hx.1,hx.2.le⟩ n)
  filter_upwards [hmain,(LambertDigits.Rates.Arithmetic.nu_tendsto d).eventually_gt_atTop 1,
    (entropyRate_tendsto_zero.comp (LambertDigits.Rates.Arithmetic.nu_tendsto d)).eventually_le_const
      (by norm_num : (0:ℝ)<1/6),
    (budgetWeight_tendsto_zero.comp (LambertDigits.Rates.Arithmetic.nu_tendsto d)).eventually_le_const
      (by norm_num : (0:ℝ)<1/4),
    LambertDigits.Rates.Arithmetic.inverse_ell_le_budget_eventually d,
    LambertDigits.Rates.Arithmetic.wordBoundary_le_budget_eventually d,eventually_ge_atTop (2:ℕ)]
      with Y hm hnu hsmall hWsmall hinv hboundary hY
  change budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)≤1/4 at hWsmall
  let theta:=entropyRate (LambertDigits.Rates.Arithmetic.nu d Y)
  have hW : 0<budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y):=
    mul_pos (rpow_pos_of_pos (activeNu_pos d (Y:ℝ)) _) (log_pos hnu)
  have htheta : theta=sqrt (budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)):=
    LambertDigits.Rates.Arithmetic.entropyRate_eq_sqrt hnu.le
  have ht : 0<theta:=by rw [htheta]; exact sqrt_pos.2 hW
  have htm : theta≤1/6:=hsmall
  have hWtheta : budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)≤theta:=by
    change budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)≤entropyRate (LambertDigits.Rates.Arithmetic.nu d Y)
    rw [entropyRate_eq_budget_root hnu.le]
    exact self_le_rpow_of_le_one hW.le (by linarith) (by norm_num)
  have he : (0:ℝ)<LambertDigits.Rates.Arithmetic.ell d Y:=
    (d.activeScale_pos (Y:ℝ)).trans_le (LambertDigits.Rates.Arithmetic.lambda_le_ell d Y)
  have hy : (0:ℝ)<Y:=by exact_mod_cast (show 0<Y by omega)
  have hlo : 1≤theta*(LambertDigits.Rates.Arithmetic.ell d Y:ℝ):=(div_le_iff₀ he).mp (hinv.trans hWtheta)
  have hYell : 4*(LambertDigits.Rates.Arithmetic.ell d Y:ℝ)≤Y:=by
    have hb:=(div_le_iff₀ hy).mp (hboundary.trans hWsmall)
    linarith
  have hsize : 2/theta≤(Y:ℝ):=by
    apply (div_le_iff₀ ht).mpr
    have hh:=mul_le_mul_of_nonneg_right hYell ht.le
    nlinarith
  obtain ⟨V,hV,hV',hH⟩:=hm theta ht htm hsize
  have hcomp:=LambertDigits.Rates.empirical_entropy_near_scale
    (greedyDigit β (normalizedValue β (betaSeries β d.coeff))) (LambertDigits.Rates.Arithmetic.ell d Y)
    (digitsAlphabet Bd (LambertDigits.Rates.Arithmetic.ell d Y))
    (name_mem_digitsAlphabet hseq (LambertDigits.Rates.Arithmetic.ell d Y))
    (le_of_eq (digits_alphabet_card Bd (LambertDigits.Rates.Arithmetic.ell d Y))) ht htm hsize hV hV'
  rw [word_log_capacity] at hcomp
  have hbalance : budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)/theta=theta:=by
    apply (div_eq_iff ht.ne').mpr
    rw [htheta]
    nlinarith [sq_sqrt hW.le]
  have heq : C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)/theta=C*theta:=by rw [mul_div_assoc,hbalance]
  rw [heq] at hH
  have hlower : (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*logb 2 β-
      (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*((C+1+3*hd)*theta)≤
      empiricalNamesEntropy (greedyDigit β (normalizedValue β (betaSeries β d.coeff)))
        (LambertDigits.Rates.Arithmetic.ell d Y) Y:=by
    have hc:=(abs_le.mp hcomp).1
    change _≤1+3*theta*((LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*hd) at hcomp
    nlinarith [hc]
  have hdiv : logb 2 β-(C+1+3*hd)*theta≤
      empiricalNamesEntropy (greedyDigit β (normalizedValue β (betaSeries β d.coeff)))
        (LambertDigits.Rates.Arithmetic.ell d Y) Y/(LambertDigits.Rates.Arithmetic.ell d Y:ℝ):=by
    apply (le_div_iff₀ he).2
    nlinarith [hlower]
  change logb 2 β-_≤(C+1+3*hd)*theta
  linarith

end LambertDigits.Rates.Pisot
