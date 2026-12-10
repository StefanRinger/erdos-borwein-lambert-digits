import LambertDigits.Rates.Parry.ComplexTests
import LambertDigits.Rates.Parry.SampleVariation
import LambertDigits.Rates.RealPositions

/-! Exact real-scale rounding for arbitrary bounded complex observations. -/
noncomputable section
open Finset Real LambertDigits.Probability LambertDigits.Averages
open scoped Classical
namespace LambertDigits.Rates.Parry
set_option backward.isDefEq.respectTransparency false

/-- The actual complex mean loses at most twice the one-endpoint mass. -/
theorem dyadic_complexMean_natFloor_le {Y : ℝ} (hY : 1≤Y)
    (a : ℕ→ℂ) (ha : ∀ n,‖a n‖≤1) :
    ‖(dyadicSample Y hY).complexMean a-
      (dyadicSample (⌊Y⌋₊:ℝ) (by exact_mod_cast (Nat.one_le_floor_iff Y).mpr hY)).complexMean a‖≤
      2/(⌊Y⌋₊:ℝ) := by
  have hn : 1≤(⌊Y⌋₊:ℝ):=by exact_mod_cast (Nat.one_le_floor_iff Y).mpr hY
  let S:=dyadicSample Y hY
  let T:=dyadicSample (⌊Y⌋₊:ℝ) hn
  let M:=⌊2*Y⌋₊+1
  have hM : 0<M:=Nat.zero_lt_succ _
  let X : ℕ→Fin M := fun n=>⟨n%M,Nat.mod_lt _ hM⟩
  let F : Fin M→ℂ := fun j=>a j.val
  have hXS : ∀ n∈S.s,F (X n)=a n := by
    intro n hn
    have hb : n≤⌊2*Y⌋₊ := (mem_Ioc.mp hn).2
    simp only [F,X,Nat.mod_eq_of_lt (by dsimp only [M];omega : n<M)]
  have hXT : ∀ n∈T.s,F (X n)=a n := by
    intro n hn'
    have hb : n≤⌊2*(⌊Y⌋₊:ℝ)⌋₊ := (mem_Ioc.mp hn').2
    have hf : ⌊2*(⌊Y⌋₊:ℝ)⌋₊≤⌊2*Y⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith : 0≤Y)) (by norm_num))
    simp only [F,X,Nat.mod_eq_of_lt (by dsimp only [M];omega : n<M)]
  have hS : S.complexMean a=S.complexMean (fun n=>F (X n)) := by
    unfold Sample.complexMean
    exact sum_congr rfl (fun n hn=>by change (S.w n:ℂ)*a n=(S.w n:ℂ)*F (X n); rw [hXS n hn])
  have hT : T.complexMean a=T.complexMean (fun n=>F (X n)) := by
    unfold Sample.complexMean
    exact sum_congr rfl (fun n hn=>by change (T.w n:ℂ)*a n=(T.w n:ℂ)*F (X n); rw [hXT n hn])
  have htv : finiteTV (observedSampleLaw S X).mass (observedSampleLaw T X).mass≤1/(⌊Y⌋₊:ℝ) := by
    apply observedSampleLaw_tv_le
    intro A
    exact dyadic_law_natFloor_abs_le (fun n=>decide (X n∈A)) hY true
  have hh:=finiteTV_complex_test (observedSampleLaw S X).mass (observedSampleLaw T X).mass
    F (fun j=>ha j.val)
  change ‖S.complexMean a-T.complexMean a‖≤_
  rw [hS,hT,Sample.complexMean_eq_sum_law,Sample.complexMean_eq_sum_law]
  exact hh.trans (by simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left htv (by norm_num : (0:ℝ)≤2))

#print axioms dyadic_complexMean_natFloor_le
end LambertDigits.Rates.Parry
