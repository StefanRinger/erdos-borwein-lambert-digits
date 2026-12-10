import LambertDigits.Rates.EntropyEndpoints
import LambertDigits.Rates.RealPositions

/-! Entropy rates at every real scale, with the exact floor-invariant active mass. -/
namespace LambertDigits.Rates
open Finset Filter Real LambertDigits.Foundations.Entropy LambertDigits.Averages LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
noncomputable section

theorem entropyDeficit_natFloor_le (seq : ℕ→ℕ) {B r : ℕ}
    (hB : 2≤B) (hseq : ∀ n,seq n<B) (hr : 0<r) {Y : ℝ} (hY : 2≤Y) :
    entropyDeficit seq B r Y ≤ entropyDeficit seq B r (⌊Y⌋₊:ℝ)+
      (2/(log 2*logb 2 (B:ℝ)))*sqrt (1/(⌊Y⌋₊:ℝ))+1/(⌊Y⌋₊:ℝ) := by
  have hn : 2≤⌊Y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hY
  have hnR : (2:ℝ)≤⌊Y⌋₊ := by exact_mod_cast hn
  have hn0 : (0:ℝ)<⌊Y⌋₊ := by linarith
  have hr0 : (0:ℝ)<r := Nat.cast_pos.mpr hr
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  have hh := digit_entropy_pos hB
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hp0 : 0≤1/(⌊Y⌋₊:ℝ) := by positivity
  have hpHalf : 1/(⌊Y⌋₊:ℝ)≤1/2 := one_div_le_one_div_of_le (by norm_num) hnR
  have hp1 : 1/(⌊Y⌋₊:ℝ)≤1 := by linarith
  have he : |empiricalNamesEntropy seq r Y-empiricalNamesEntropy seq r (⌊Y⌋₊:ℝ)| ≤
      binEntropy (1/(⌊Y⌋₊:ℝ))/log 2+(1/(⌊Y⌋₊:ℝ))*((r:ℝ)*logb 2 (B:ℝ)) := by
    rw [empirical_names_entropy_eq_dyadic_sample seq r Y (by linarith),
      empirical_names_entropy_eq_dyadic_sample seq r (⌊Y⌋₊:ℝ) (by linarith)]
    have he := samples_entropy_sharp_finite_alphabet
      (dyadicSample Y (by linarith)) (dyadicSample (⌊Y⌋₊:ℝ) (by linarith))
      (name seq r) (name seq r) (digitsAlphabet B r)
      (name_mem_digitsAlphabet hseq r) (name_mem_digitsAlphabet hseq r)
      (le_of_eq (digits_alphabet_card B r)) hpHalf
      (fun F => dyadic_law_natFloor_abs_le (fun n=>F (name seq r n)) (by linarith) true)
    simpa only [word_log_capacity] using he
  have hdiff : empiricalNamesEntropy seq r (⌊Y⌋₊:ℝ)-empiricalNamesEntropy seq r Y ≤
      binEntropy (1/(⌊Y⌋₊:ℝ))/log 2+(1/(⌊Y⌋₊:ℝ))*((r:ℝ)*logb 2 (B:ℝ)) := by
    linarith [(abs_le.mp he).1]
  have hd := div_le_div_of_nonneg_right hdiff (mul_pos hr0 hh).le
  have hnorm : entropyDeficit seq B r Y-entropyDeficit seq B r (⌊Y⌋₊:ℝ) ≤
      binEntropy (1/(⌊Y⌋₊:ℝ))/((r:ℝ)*log 2*logb 2 (B:ℝ))+1/(⌊Y⌋₊:ℝ) := by
    unfold entropyDeficit
    convert hd using 1
    · ring
    · field_simp [hr0.ne',hh.ne',hl.ne']
      <;> ring
  have hb0 := binEntropy_nonneg hp0 hp1
  have hden : log 2*logb 2 (B:ℝ)≤(r:ℝ)*log 2*logb 2 (B:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hr1 (mul_pos hl hh).le]
  have hb := (div_le_div_of_nonneg_left hb0 (mul_pos hl hh) hden).trans
    (div_le_div_of_nonneg_right (binaryEntropy_le_two_sqrt hp0 hp1) (mul_pos hl hh).le)
  have heq : (2*sqrt (1/(⌊Y⌋₊:ℝ)))/(log 2*logb 2 (B:ℝ)) =
      (2/(log 2*logb 2 (B:ℝ)))*sqrt (1/(⌊Y⌋₊:ℝ)) := by ring
  rw [heq] at hb
  linarith

namespace Arithmetic
variable {a : ℕ}

theorem activeNu_natFloor (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℝ) :
    activeNu d (⌊Y⌋₊:ℝ)=activeNu d Y := by
  change log (LambertDigits.Normality.Divergence.activeMass d.P₀ (⌊Y⌋₊:ℝ))=log (LambertDigits.Normality.Divergence.activeMass d.P₀ Y)
  rw [activeMass_natFloor]

theorem ell_natFloor (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℝ) :
    ell d ⌊Y⌋₊=optimizedWordLength d Y := by
  change ⌊LambertDigits.Normality.Divergence.activeMass d.P₀ (⌊Y⌋₊:ℝ)^2⌋₊=⌊LambertDigits.Normality.Divergence.activeMass d.P₀ Y^2⌋₊
  rw [activeMass_natFloor]

/-- The entropy endpoint at natural scales extends to every real scale
with the same active mass and a fixed additive coefficient. -/
theorem real_entropy_rate_of_nat_entropy_rate (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (seq : ℕ→ℕ) {B : ℕ} (hB : 2≤B) (hseq : ∀ n,seq n<B) {C : ℝ}
    (hnat : ∀ᶠ Y : ℕ in atTop, ∀ r : ℕ, 0<r →
      entropyDeficit seq B r Y ≤ C*entropyRate (nu d Y)+2*(r:ℝ)/(ell d Y:ℝ)) :
    ∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0<r →
      entropyDeficit seq B r Y ≤
        (C+2/(log 2*logb 2 (B:ℝ))+1)*entropyRate (activeNu d Y)+
          2*(r:ℝ)/(optimizedWordLength d Y:ℝ) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, 1/(n:ℝ)≤budgetWeight (nu d n) := by
    filter_upwards [wordBoundary_le_budget_eventually d,d.wordLengthNat_tendsto.eventually_ge_atTop 1,
      eventually_ge_atTop (1:ℕ)] with n hb hell hn
    have hl : (1:ℝ)≤ell d n := by exact_mod_cast hell
    exact (div_le_div_of_nonneg_right hl (Nat.cast_nonneg n)).trans hb
  filter_upwards [tendsto_nat_floor_atTop.eventually hnat,
    tendsto_nat_floor_atTop.eventually hsmall,eventually_ge_atTop (2:ℝ),
    (activeNu_tendsto d).eventually_ge_atTop 1,
    (budgetWeight_tendsto_zero.comp (activeNu_tendsto d)).eventually_le_const
      (by norm_num : (0:ℝ)<1)] with Y hnat hsmall hY hnu hW1
  change 1/(⌊Y⌋₊:ℝ)≤budgetWeight (activeNu d (⌊Y⌋₊:ℝ)) at hsmall
  rw [activeNu_natFloor] at hsmall
  change budgetWeight (activeNu d Y)≤1 at hW1
  have hW0 := budgetWeight_nonneg hnu
  have hr : 1/(⌊Y⌋₊:ℝ)≤entropyRate (activeNu d Y) := by
    apply hsmall.trans
    rw [entropyRate_eq_budget_root hnu]
    exact self_le_rpow_of_le_one hW0 hW1 (by norm_num)
  have hs : sqrt (1/(⌊Y⌋₊:ℝ))≤entropyRate (activeNu d Y) := by
    rw [entropyRate_eq_sqrt hnu]
    exact sqrt_le_sqrt hsmall
  have hc : 0≤2/(log 2*logb 2 (B:ℝ)) := by
    have hh := digit_entropy_pos hB
    have hl := log_pos (by norm_num : (1:ℝ)<2)
    positivity
  intro r hrr
  have hn := hnat r hrr
  change entropyDeficit seq B r (⌊Y⌋₊:ℝ)≤C*entropyRate (activeNu d (⌊Y⌋₊:ℝ))+
    2*(r:ℝ)/(ell d ⌊Y⌋₊:ℝ) at hn
  rw [activeNu_natFloor,ell_natFloor] at hn
  have he := entropyDeficit_natFloor_le seq hB hseq hrr hY
  have hm := mul_le_mul_of_nonneg_left hs hc
  nlinarith

/-- Optimized, at every real scale with all arithmetic inputs discharged. -/
theorem real_digit_entropy_rate (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2≤B) (hind : MultiplicativelyIndependent a B) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0<r →
      entropyDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B (LambertDigits.Digits.Foundation.EntropyTransfer.integerCoefficientSeries d.coeff B)) B r Y ≤
        C*entropyRate (activeNu d Y)+2*(r:ℝ)/(optimizedWordLength d Y:ℝ) := by
  obtain ⟨C,hC,hnat⟩ := nat_digit_entropy_rate d hB hind
  have hh := digit_entropy_pos hB
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨C+2/(log 2*logb 2 (B:ℝ))+1,by positivity,?_⟩
  exact real_entropy_rate_of_nat_entropy_rate d _ hB
    (fun n=>LambertDigits.Digits.Foundation.BinaryObstruction.digitAt_lt (by omega : 0<B) _ n) hnat

#print axioms real_digit_entropy_rate
end Arithmetic
end
end LambertDigits.Rates
