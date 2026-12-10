import LambertDigits.Rates.ArithmeticMembers
import LambertDigits.Normality.Divergence.Exponential.EntropyConnection

/-! Sharp read-mask capacity at the actual optimized scales. -/
namespace LambertDigits.Rates.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology
noncomputable section
variable {a : ℕ} (d : MStarDataDiv a)

theorem J_add_one_le_three_halves_ell_eventually {B : ℕ} (hB : 2≤B) :
    ∀ᶠ Y in atTop, ((J d B Y+1:ℕ):ℝ) ≤ (3/2:ℝ)*(ell d Y:ℝ) := by
  let C : ℝ := 4/(d.tailExponent*log (B:ℝ))
  have hlog : 0<log (B:ℝ) := log_pos (by exact_mod_cast (show 1<B by omega))
  have hC : 0<C := div_pos (by norm_num) (mul_pos d.tailExponent_pos hlog)
  filter_upwards [(lambda_tendsto d).eventually_ge_atTop (2*C+6),
    (lambda_tendsto d).eventually_ge_atTop 1] with Y hY hY1
  have hL := Nat.lt_floor_add_one (lambda d Y^2)
  change lambda d Y^2<(ell d Y:ℝ)+1 at hL
  have hpad : (d.tailPaddingNat B Y:ℝ)<C*lambda d Y+1 := by
    change (⌈4*lambda d Y/(d.tailExponent*log (B:ℝ))⌉₊:ℝ)<_
    have he : 4*lambda d Y/(d.tailExponent*log (B:ℝ))=C*lambda d Y := by dsimp [C]; ring
    rw [he]
    exact Nat.ceil_lt_add_one (mul_nonneg hC.le (d.activeScale_pos _).le)
  change (((d.wordLengthNat Y+d.tailPaddingNat B Y)+1:ℕ):ℝ)≤_
  push_cast
  change (ell d Y:ℝ)+(d.tailPaddingNat B Y:ℝ)+1≤_
  nlinarith [mul_nonneg (sub_nonneg.mpr hY) (by linarith : 0≤lambda d Y)]

variable {d}
theorem optimized_ambient_capacity_bound_eventually (C : ModelData d) {B : ℕ}
    (h : HasOptimizedParameters C B) (hB : 2≤B) :
    ∀ᶠ Y in atTop, 0<C.capacity B Y ∧
      (((C.D Y*(C.J Y+1)+1:ℕ):ℝ)/C.capacity B Y)≤4/log (B:ℝ) := by
  filter_upwards [d.wordLengthNat_tendsto.eventually_ge_atTop 2,
    J_add_one_le_three_halves_ell_eventually d hB] with Y hL hJ
  have hL' : 2≤C.L Y := by simpa only [h.L_eq] using hL
  have hD' : 1≤C.D Y := by rw [h.D_eq]; exact D_pos d Y
  have hcap := C.capacity_pos hB (by omega) hD'
  refine ⟨hcap,?_⟩
  have hJ' : ((C.J Y+1:ℕ):ℝ)≤(3/2:ℝ)*(C.L Y:ℝ) := by simpa only [h.J_eq,h.L_eq] using hJ
  have hDreal : (1:ℝ)≤C.D Y := by exact_mod_cast hD'
  have hLreal : (2:ℝ)≤C.L Y := by exact_mod_cast hL'
  have hc : C.D Y≤2*(Ioc (C.D Y/2) (C.D Y)).card := by rw [Nat.card_Ioc]; omega
  have hc' : (C.D Y:ℝ)≤2*((Ioc (C.D Y/2) (C.D Y)).card:ℝ) := by exact_mod_cast hc
  have hnum : ((C.D Y*(C.J Y+1)+1:ℕ):ℝ)≤
      4*((Ioc (C.D Y/2) (C.D Y)).card:ℝ)*(C.L Y:ℝ) := by
    have hjmul := mul_le_mul_of_nonneg_left hJ' (Nat.cast_nonneg (C.D Y): (0:ℝ)≤C.D Y)
    have hcmul := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (C.L Y): (0:ℝ)≤C.L Y)
    have hdl := mul_le_mul hDreal hLreal (by norm_num : (0:ℝ)≤2) (by positivity : (0:ℝ)≤C.D Y)
    push_cast at hjmul ⊢
    nlinarith
  apply (div_le_iff₀ hcap).mpr
  have hl : log (B:ℝ)≠0 := (log_pos (by exact_mod_cast (show 1<B by omega))).ne'
  exact hnum.trans_eq (by unfold ModelData.capacity; field_simp [hl])

end
end LambertDigits.Rates.Arithmetic
