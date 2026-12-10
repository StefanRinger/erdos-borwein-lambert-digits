import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.PrimeCounting

noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.Foundations.Analytic
set_option maxHeartbeats 800000

/-- Paper: zero:onepoint, a finite full weighted
prime-power tail, with every exponent carrying its printed coefficient.
-/
theorem literalPrimePowerMassLocal {p : ℕ} (hp : 2≤p) (E : ℕ) :
    (∑v∈Icc 2 (E-1),(v:ℝ)/(p:ℝ)^v) ≤3/((p:ℝ)*((p:ℝ)-1)) := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have hp0 : (0:ℝ)<p := by linarith
  have hpn : (p:ℝ)≠0 := hp0.ne'
  have hpm : (p:ℝ)-1≠0 := by linarith
  have hr : ‖(p:ℝ)⁻¹‖<1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp0.le)]
    exact inv_lt_one_of_one_lt₀ hp1
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have hh := hs.summable.sum_le_tsum (insert 1 (Icc 2 (E-1)))
    (fun n _ => by positivity)
  have hn : (1:ℕ)∉Icc 2 (E-1) := by simp
  rw [sum_insert hn,hs.tsum_eq] at hh
  simp only [Nat.cast_one,pow_one,one_mul] at hh
  have hid : (∑v∈Icc 2 (E-1),(v:ℝ)/(p:ℝ)^v) =
      ∑v∈Icc 2 (E-1),(v:ℝ)*((p:ℝ)⁻¹)^v := by
    simp only [div_eq_mul_inv,inv_pow]
  rw [hid]
  have htail : (p:ℝ)⁻¹/(1-(p:ℝ)⁻¹)^2-(p:ℝ)⁻¹ ≤
      3/((p:ℝ)*((p:ℝ)-1)) := by
    have hden : 0<(p:ℝ)*((p:ℝ)-1)^2 := by positivity
    have heq : (p:ℝ)⁻¹/(1-(p:ℝ)⁻¹)^2-(p:ℝ)⁻¹ =
        (2*(p:ℝ)-1)/((p:ℝ)*((p:ℝ)-1)^2) := by
      field_simp
      <;> ring
    rw [heq]
    apply (div_le_iff₀ hden).mpr
    have heq' : 3/((p:ℝ)*((p:ℝ)-1))*((p:ℝ)*((p:ℝ)-1)^2)=
        3*((p:ℝ)-1) := by field_simp <;> ring
    rw [heq']
    have hp2 : (2:ℝ)≤p := by exact_mod_cast hp
    linarith
  linarith

/-- Paper: zero:onepoint, the full ordinary-prime
divisor weight has total coefficient mass at most the printed constant3.
-/
theorem literalOrdinaryPrimePowerMass (w E : ℕ) :
    (∑p∈w.primesLE,∑v∈Icc 2 (E-1),(v:ℝ)/(p:ℝ)^v) ≤3 := by
  have hlocal := sum_le_sum (s:=w.primesLE) (fun p hp =>
    literalPrimePowerMassLocal (Nat.prime_of_mem_primesLE hp).two_le E)
  apply hlocal.trans
  have hshift : (∑p∈w.primesLE,3/((p:ℝ)*((p:ℝ)-1))) =
      ∑p∈w.primesLE,3/((((p-2:ℕ):ℝ)+2)*(((p-2:ℕ):ℝ)+1)) := by
    apply sum_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primesLE hp).two_le]
    norm_num
    ring
  rw [hshift]
  apply (LambertDigits.Digits.Foundation.Resonant.sum_shifted_subset_le_range
    w.primesLE w (fun k => 3/(((k:ℝ)+2)*((k:ℝ)+1)))
    (fun p hp => ⟨(Nat.prime_of_mem_primesLE hp).two_le,(Nat.mem_primesLE.mp hp).1⟩)
    (fun k => by positivity)).trans
  have he (k:ℕ) : 3/(((k:ℝ)+2)*((k:ℝ)+1)) =
      3/((k:ℝ)+1)-3/(((k+1:ℕ):ℝ)+1) := by
    push_cast
    field_simp
    <;> ring
  simp_rw [he]
  rw [sum_range_sub']
  norm_num
  positivity

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalPrimePowerMassLocal
#print axioms LambertDigits.Foundations.Analytic.literalOrdinaryPrimePowerMass
