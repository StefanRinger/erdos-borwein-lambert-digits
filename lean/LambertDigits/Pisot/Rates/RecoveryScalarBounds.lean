import LambertDigits.Rates.Pisot.Arithmetic.RecoveryFarTail
import LambertDigits.Rates.Pisot.Arithmetic.RecoveryCost

/-! # Closed numerical absorption bounds for bilateral recovery -/

noncomputable section
open Real LambertDigits.Pisot.Transfer LambertDigits.Rates.Pisot.Arithmetic

namespace LambertDigits.Pisot.Rates

theorem quadratic_le_exp {x : ℝ} (hx : 0≤x) : x^2/4≤exp x := by
  have h : x/2≤exp (x/2) := by linarith [add_one_le_exp (x/2)]
  have hs := mul_self_le_mul_self (by linarith : 0≤x/2) h
  have he : exp (x/2)*exp (x/2)=exp x := by rw [← exp_add]; congr 1; ring
  rw [he] at hs
  nlinarith

theorem near_absorption_of_mass {K L : ℝ} (hK : 0≤K) (hL : 0<L)
    (hlarge : 32*K≤L) : K*L*exp (-L/2)≤1/2 := by
  have hq := quadratic_le_exp (show 0≤L/2 by linarith)
  have hm := mul_le_mul_of_nonneg_right hlarge hL.le
  have he : -L/2=-(L/2) := by ring
  rw [he,exp_neg]
  change K*L/exp (L/2) ≤ 1/2
  apply (div_le_iff₀ (exp_pos (L/2))).mpr
  nlinarith

theorem far_absorption_of_mass {F L : ℝ} (hF : 0≤F) (hL : 0<L)
    (hlarge : 2*F≤L) : F*exp (-L)≤1/2 := by
  rw [exp_neg]
  change F/exp L ≤ 1/2
  apply (div_le_iff₀ (exp_pos L)).mpr
  linarith [add_one_le_exp L]

theorem linear_geometric_sum_closed {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    (∑' j:ℕ, ((j:ℝ)+1)*r^j)=1/(1-r)^2 := by
  have hr : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr0] using hr1
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hr).add
    (hasSum_geometric_of_norm_lt_one hr)
  have he : (fun j:ℕ => (j:ℝ)*r^j+r^j)=
      (fun j:ℕ => ((j:ℝ)+1)*r^j) := by funext j; ring
  rw [he] at hs
  rw [hs.tsum_eq]
  field_simp
  ring

theorem linear_tail_closed_bound {r : ℝ} (hr0 : 0<r) (hr1 : r<1) (N : ℕ) :
    natTail (fun j:ℕ => ((j:ℝ)+1)*r^j) N ≤
      (sqrt r)^N/(1-sqrt r)^3 := by
  have hq0 : 0≤sqrt r := sqrt_nonneg _
  have hq1 : sqrt r<1 := by simpa using sqrt_lt_sqrt hr0.le hr1
  have hh := linear_tail_sqrt_bound hr0 hr1 N
  rw [linear_geometric_sum_closed hq0 hq1] at hh
  apply hh.trans_eq
  field_simp

theorem far_power_scaled_of_mass {r L : ℝ} (hr0 : 0<r) (hr1 : r<1)
    (hL : 0≤L) (N : ℕ) (hN : L^2≤N)
    (hlarge : 4/(-log r)≤L) :
    r^N*exp (3*L)≤exp (-L) := by
  have hδ : 0 < -log r := neg_pos.mpr (log_neg hr0 hr1)
  have hcut : 4≤L*(-log r) := (div_le_iff₀ hδ).mp hlarge
  have hmul := mul_le_mul_of_nonneg_right hcut hL
  have hN' := mul_le_mul_of_nonneg_right hN hδ.le
  rw [show r^N=exp ((N:ℝ)*log r) by rw [exp_nat_mul,exp_log hr0],← exp_add]
  apply exp_le_exp.mpr
  nlinarith

/-- A finite numerical Fano test, without an eventual threshold. -/
theorem perturbation_cost_of_mass (A : ℕ) (hA : 0<A) {L p : ℝ}
    (hL : 1≤L) (hlarge : 4*(3/log 2+logb 2 A)≤L)
    (hp0 : 0≤p) (hp : p≤exp (-2*L)) :
    perturbationEntropyCost A p≤3*exp (-L) := by
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hhalf : exp (-2*L)≤1/2 := by
    rw [show -2*L=-(2*L) by ring,exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
      (show 2≤exp (2*L) by linarith [add_one_le_exp (2*L)])
  have hm := perturbationEntropyCost_mono_half hA hp0 hp hhalf
  have hlog : 0<log 2 := log_pos one_lt_two
  have hlogA : 0≤logb 2 A := by
    unfold logb
    exact div_nonneg (log_nonneg (by exact_mod_cast hA)) hlog.le
  have hcost : perturbationEntropyCost A (exp (-2*L))≤
      ((2*L+1)/log 2+logb 2 A)*exp (-2*L) := by
    unfold perturbationEntropyCost
    have hb := div_le_div_of_nonneg_right (binEntropy_exp_neg_two_le hL0) hlog.le
    calc
      _ ≤ ((2*L+1)*exp (-2*L))/log 2+exp (-2*L)*logb 2 A := add_le_add hb le_rfl
      _ = _ := by ring
  let C := 3/log 2+logb 2 A
  have hC : 0≤C := by dsimp [C]; positivity
  have hlin : (2*L+1)/log 2+logb 2 A≤C*L := by
    have hh := mul_le_mul_of_nonneg_right hL hlogA
    have hfrac : (2*L+1)/log 2≤3*L/log 2 := by
      apply div_le_div_of_nonneg_right _ hlog.le
      linarith
    calc
      _ ≤ 3*L/log 2+L*logb 2 A := add_le_add hfrac (by simpa using hh)
      _ = C*L := by dsimp [C]; ring
  have hq := quadratic_le_exp hL0.le
  have hmul := mul_le_mul_of_nonneg_right hlarge hL0.le
  have habs : C*L*exp (-L)≤1 := by
    rw [exp_neg]
    change C*L/exp L ≤ 1
    apply (div_le_iff₀ (exp_pos L)).mpr
    change 4*C≤L at hlarge
    nlinarith
  have he : exp (-2*L)=exp (-L)*exp (-L) := by rw [← exp_add]; congr 1; ring
  apply hm.trans (hcost.trans _)
  rw [he]
  calc
    _ ≤ (C*L)*(exp (-L)*exp (-L)) :=
      mul_le_mul_of_nonneg_right hlin (by positivity)
    _ = (C*L*exp (-L))*exp (-L) := by ring
    _ ≤ 1*exp (-L) := mul_le_mul_of_nonneg_right habs (exp_pos (-L)).le
    _ ≤ _ := by nlinarith [exp_pos (-L)]

#print axioms quadratic_le_exp
#print axioms near_absorption_of_mass
#print axioms far_absorption_of_mass
#print axioms linear_geometric_sum_closed
#print axioms linear_tail_closed_bound
#print axioms far_power_scaled_of_mass
#print axioms perturbation_cost_of_mass

end LambertDigits.Pisot.Rates
