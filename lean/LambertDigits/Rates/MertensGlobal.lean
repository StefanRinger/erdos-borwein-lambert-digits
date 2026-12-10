import LambertDigits.Rates.MangoldtSharp
import LambertDigits.Rates.MertensExplicit
import LambertDigits.Rates.FactorWeight
import LambertDigits.Rates.ErdosNumerics
import LambertDigits.Arithmetic.Model.MertensRate

/-! Explicit global control of the proper-prime-power weighted remainder. -/
namespace LambertDigits.Rates
open Finset Filter Real PrimeGapNormality.Prime
open scoped Classical Topology
noncomputable section

theorem log_le_sqrt {x : ℝ} (hx : 0<x) : log x≤sqrt x := by
  have hs := sqrt_pos.mpr hx
  have h := log_le_div_exp_one hs
  rw [log_sqrt hx.le] at h
  have he : (2:ℝ)≤exp 1 := by linarith [erdos_exp_one_lower]
  have hd := div_le_div_of_nonneg_left (sqrt_nonneg x) (by norm_num : (0:ℝ)<2) he
  linarith

theorem log_prime_square_majorant {x : ℝ} (hx : 2≤x) :
    log x/(x*(x-1))≤2*x^(-(3/2:ℝ)) := by
  have hx0 : 0<x := by linarith
  have hxm : 0<x-1 := by linarith
  have hden : 0<x*(x-1) := mul_pos hx0 hxm
  have hs := sqrt_nonneg x
  have hden' : x^2/2≤x*(x-1) := by nlinarith
  calc
    _ ≤ sqrt x/(x*(x-1)) := div_le_div_of_nonneg_right (log_le_sqrt hx0) hden.le
    _ ≤ sqrt x/(x^2/2) := div_le_div_of_nonneg_left hs (by positivity) hden'
    _ = 2*(x^(1/2:ℝ)/x^(2:ℝ)) := by rw [rpow_two,sqrt_eq_rpow]; ring
    _ = 2*x^((1/2:ℝ)-2) := by rw [←rpow_sub hx0]
    _ = _ := by norm_num

theorem prime_power_geometric_upper {p : ℕ} (hp : p.Prime) (L : ℕ) :
    (∑k∈Icc 1 L,log (p:ℝ)/(p:ℝ)^k)≤log (p:ℝ)/(p-1:ℝ) := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hg := geometric_reciprocal_Icc hp1 L
  have hi : 0≤((p:ℝ)^L)⁻¹ := by positivity
  have hsum : (∑k∈Icc 1 L,((p:ℝ)^k)⁻¹)≤1/(p-1:ℝ) :=
    (le_div_iff₀ (by linarith : 0<(p:ℝ)-1)).mpr (by linarith)
  have hl := log_nonneg hp1.le
  have hm := mul_le_mul_of_nonneg_left hsum hl
  simpa only [div_eq_mul_inv,mul_sum,one_mul] using hm

/-- The weighted contribution of all proper prime powers is at most six,
for every cutoff, with no numerical prime data. -/
theorem primePowerWeightedRemainder_le_six (N : ℕ) :
    mertensPrimePowerWeightedRemainder N≤6 := by
  have hupper : mertensMangoldtWeightedSum N≤∑p∈N.primesLE,log (p:ℝ)/(p-1:ℝ) := by
    rw [mangoldtWeightedSum_eq_prime_powers]
    exact sum_le_sum (fun p hp=>prime_power_geometric_upper (Nat.prime_of_mem_primesLE hp) _)
  have hrem : mertensPrimePowerWeightedRemainder N≤
      ∑p∈N.primesLE,log (p:ℝ)/((p:ℝ)*(p-1)) := by
    unfold mertensPrimePowerWeightedRemainder mertensPrimeLogOverSum
    apply (sub_le_sub_right hupper _).trans_eq
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    have hp2 : (2:ℝ)≤p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have hp0 : (p:ℝ)≠0 := by linarith
    have hp1 : (p:ℝ)-1≠0 := by linarith
    field_simp
    ring
  have hpoints := sum_le_sum (fun p (hp:p∈N.primesLE)=>
    log_prime_square_majorant (x := (p:ℝ)) (by exact_mod_cast Nat.two_le_of_mem_primesLE hp))
  have hsub : N.primesLE⊆Icc 2 N := by
    intro p hp
    exact mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp,Nat.le_of_mem_primesLE hp⟩
  have hsum := sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _=>show 0≤2*(p:ℝ)^(-(3/2:ℝ)) by positivity)
  have hsumm : Summable (fun n:ℕ=>(n:ℝ)^(-(3/2:ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hfinite := hsumm.sum_le_tsum (Icc 2 N) (fun n _=>by positivity)
  have hseries := nat_rpow_sum_le (by norm_num : (1:ℝ)<3/2)
  norm_num only [show (1:ℝ)+1/((3/2)-1)=3 by norm_num] at hseries
  simp only [←mul_sum] at hsum hpoints
  have hsmall : (∑n∈Icc 2 N,(n:ℝ)^(-(3/2:ℝ)))≤3 := hfinite.trans hseries
  linarith

/-- A global, explicitly certified weighted-prime Mertens error. -/
theorem mertensPrimeWeightedError_abs_le_seven {N : ℕ} (hN : 0<N) :
    |mertensPrimeWeightedError N|≤7 := by
  have hlo := log_sub_one_le_mertensMangoldtWeightedSum hN
  have hr := primePowerWeightedRemainder_le_six N
  have hup := (mertensPrimeLogOverSum_le_mangoldt N).trans
    (mangoldtWeightedSum_le_log_add_log_four hN)
  have hlog : log (4:ℝ)≤7 := by rw [log_four_eq_two_log_two]; linarith [erdos_log_two_upper]
  unfold mertensPrimeWeightedError
  unfold mertensPrimePowerWeightedRemainder at hr
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A fully explicit prime-counting bound at every real scale above one. -/
theorem primeCounting_le_four_div_log {x : ℝ} (hx : 1<x) :
    (Nat.primeCounting ⌊x⌋₊:ℝ)≤4*x/log x := by
  have hx0 : 0<x := by linarith
  have hl : 0<log x := log_pos hx
  have hpi := Chebyshev.pi_le_log4_mul_div hx
  rw [log_sqrt hx0.le] at hpi
  have hlog := log_le_sqrt hx0
  have hs : sqrt x≤x/log x := (le_div_iff₀ hl).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hlog (sqrt_nonneg x),sq_sqrt hx0.le])
  have hc : 2*log (4:ℝ)+1≤4 := by
    rw [log_four_eq_two_log_two]
    linarith [erdos_log_two_upper]
  have hm := mul_le_mul_of_nonneg_right hc (div_nonneg hx0.le hl.le)
  have he : log 4*x/(log x/2)+x/log x=(2*log 4+1)*(x/log x) := by ring
  simpa only [mul_div_assoc] using hpi.trans ((add_le_add le_rfl hs).trans (he.le.trans hm))

end
end LambertDigits.Rates
