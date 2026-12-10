import LambertDigits.Rates.Pisot.RateTransfer
import LambertDigits.Rates.Parry.ComplexRealPositions

/-! Uniform real-scale transfer for families of bounded complex torus tests. -/
noncomputable section
open Filter Real LambertDigits.Averages LambertDigits.Rates.Parry
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot

/-- All natural-scale complex bounds transfer with one common threshold
and one common constant, including a separate Lipschitz contribution. -/
theorem real_complex_torus_rate_of_nat {ι : Type*}
    (f : ι→ℕ→ℂ) (reference : ι→ℂ) (L : ι→ℝ)
    (hf : ∀ i n,‖f i n‖≤1) (hL : ∀ i,0≤L i)
    {P : Set ℕ} (hP : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) {C : ℝ}
    (hnat : ∀ᶠ n:ℕ in atTop,∀ hn:2≤(n:ℝ),∀ i,
      ‖(dyadicSample (n:ℝ) (by linarith)).complexMean (f i)-reference i‖≤
        C*(L i/log (LambertDigits.Normality.Divergence.activeMass P n)+pisotWordRate (log (LambertDigits.Normality.Divergence.activeMass P n)))) :
    ∀ᶠ Y:ℝ in atTop,∀ hY:2≤Y,∀ i,
      ‖(dyadicSample Y (by linarith)).complexMean (f i)-reference i‖≤
        (C+4)*(L i/log (LambertDigits.Normality.Divergence.activeMass P Y)+pisotWordRate (log (LambertDigits.Normality.Divergence.activeMass P Y))) := by
  have hmass:=tendsto_log_atTop.comp (LambertDigits.Normality.Divergence.activeMass_tendsto_atTop hP)
  filter_upwards [tendsto_nat_floor_atTop.eventually hnat,eventually_ge_atTop (2:ℝ),
    floor_rounding_le_wordRate hP,hmass.eventually_ge_atTop (exp 1)] with Y hnat hY hround hν
  intro hY' i
  have hn : 2≤(⌊Y⌋₊:ℝ) := by exact_mod_cast (Nat.le_floor_iff (by linarith : 0≤Y)).mpr hY
  have hh:=hnat hn i
  rw [activeMass_natFloor] at hh
  have hsmall : 2/(⌊Y⌋₊:ℝ)≤4*pisotWordRate (log (LambertDigits.Normality.Divergence.activeMass P Y)) := by
    have hm:=wordRate_le_pisotWordRate hν
    have hb : 2/(⌊Y⌋₊:ℝ)≤4*wordRate (log (LambertDigits.Normality.Divergence.activeMass P Y)) := by
      convert mul_le_mul_of_nonneg_left hround (by norm_num : (0:ℝ)≤2) using 1 <;> ring
    exact hb.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  have hd:=dyadic_complexMean_natFloor_le (by linarith : 1≤Y) (f i) (hf i)
  have ht:=dist_triangle ((dyadicSample Y (by linarith)).complexMean (f i))
    ((dyadicSample (⌊Y⌋₊:ℝ) (by linarith)).complexMean (f i)) (reference i)
  simp only [dist_eq_norm] at ht
  have hnupos : 0<log (LambertDigits.Normality.Divergence.activeMass P Y):=(exp_pos 1).trans_le hν
  have hpos:=div_nonneg (hL i) hnupos.le
  linarith

#print axioms real_complex_torus_rate_of_nat
end LambertDigits.Rates.Pisot
