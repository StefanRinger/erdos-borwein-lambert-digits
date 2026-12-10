import LambertDigits.Pisot.Rates.RadixValue
import LambertDigits.Pisot.Rates.ItineraryGeometry
import LambertDigits.Pisot.Parry.RadixTorus
import LambertDigits.Rates.Pisot.DigitDyadicEntropy

/-! # Direct entropy transfer from the original orbit to radix digits

`lem:itinerary-digits` and `thm:rate-pisot`: the finite logarithmic
cost applies directly to the original signed orbit. No normalization
length occurs in the resulting quantitative constant.
-/

noncomputable section
open Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Rates.Pisot
open scoped Classical
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false

/-- A closed logarithmic majorant of the printed sharp fiber cost. -/
def radixEntropyConstant {β : ℝ} (hβ : IsPisot β) (J : ℕ) : ℝ :=
  (pisotDegree β : ℝ) *
    (logb 2 (2 * ((pisotDegree β : ℝ) + J * itineraryWidthConstant hβ + 1)) + 1) /
      log 2

theorem radixEntropyConstant_nonneg {β : ℝ} (hβ : IsPisot β) (J : ℕ) :
    0 ≤ radixEntropyConstant hβ J := by
  have hw := itineraryWidthConstant_nonneg hβ
  have hh : 1 ≤ 2 * ((pisotDegree β : ℝ) + J * itineraryWidthConstant hβ + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (pisotDegree β),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hw]
  have hl := logb_nonneg (by norm_num : (1 : ℝ) < 2) hh
  unfold radixEntropyConstant
  positivity

theorem sharp_itinerary_cost_le_log {β : ℝ} (hβ : IsPisot β) (J : ℕ)
    {r : ℕ} (hr : 1 ≤ r) :
    (pisotDegree β : ℝ) * logb 2
      (2 * ((pisotDegree β : ℝ) * r + J * itineraryWidthConstant hβ + 1)) ≤
        radixEntropyConstant hβ J * log ((r : ℝ) + 1) := by
  let q : ℝ := pisotDegree β
  let c : ℝ := J * itineraryWidthConstant hβ
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (itineraryWidthConstant_nonneg hβ)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hlin : 2 * (q * r + c + 1) ≤ 2 * (q + c + 1) * ((r : ℝ) + 1) := by
    nlinarith [mul_nonneg hc hr0]
  have hp := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < 2 * (q * r + c + 1)) hlin
  rw [logb_mul (by positivity : 2 * (q + c + 1) ≠ 0)
    (by positivity : (r : ℝ) + 1 ≠ 0)] at hp
  have hL : 1 ≤ logb 2 ((r : ℝ) + 1) := by
    have hh := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ (r : ℝ) + 1 by exact_mod_cast (show 2 ≤ r + 1 by omega))
    simpa only [logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hh
  have hconst : 0 ≤ logb 2 (2 * (q + c + 1)) :=
    logb_nonneg (by norm_num) (by linarith)
  have hm := mul_le_mul_of_nonneg_left hL hconst
  have hp' := mul_le_mul_of_nonneg_left hp hq
  have hm' := mul_le_mul_of_nonneg_left hm hq
  have hh : q * logb 2 (2 * (q * r + c + 1)) ≤
      q * (logb 2 (2 * (q + c + 1)) + 1) * logb 2 ((r : ℝ) + 1) := by
    nlinarith only [hp', hm']
  convert hh using 1
  simp only [radixEntropyConstant, q, c, logb]
  ring

/-- The finite weighted-sample statement retains the original sign
and starts exactly at the original radix point. -/
theorem raw_itinerary_entropy_le_radix {β α : ℝ} (hβ : IsPisot β)
    (r J : ℕ) (hJ : 0 < J) (θ : Fin (pisotDegree β) → ℝ)
    (S : LambertDigits.Averages.Sample ℕ) :
    S.H (fun n => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
      (torusPowerOrbit β α (pisotDegree β) n) r 0) ≤
      S.H (fun n => greedyWord β (radixValue β α) r n) +
        (pisotDegree β : ℝ) * logb 2
          (2 * ((pisotDegree β : ℝ) * r + J * itineraryWidthConstant hβ + 1)) := by
  let M := normalizationExponent β α
  let ε : ℤ := if 0 ≤ α then 1 else -1
  have hε : |(ε : ℝ)| ≤ 1 := by
    dsimp [ε]
    split_ifs <;> norm_num
  have hsign : (ε : ℝ) * |α| = α := by
    dsimp [ε]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have he : (ε : ℝ) * normalizedValue β α = α / β ^ M := by
    change (ε : ℝ) * (|α| / β ^ M) = _
    rw [← mul_div_assoc, hsign]
  have hh := signed_itinerary_entropy_le hβ (normalizedValue_mem_Ico hβ.1 α)
    ε hε r J hJ θ (fun n => n + M) S
  simp_rw [he] at hh
  have ho : (fun n => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
      (torusPowerOrbit β (α / β ^ M) (pisotDegree β) (n + M)) r 0) =
      (fun n => cubeItinerary (companionMatrix (minpoly ℤ β)) J hJ θ
        (torusPowerOrbit β α (pisotDegree β) n) r 0) := by
    funext n
    rw [congrFun (torusPowerOrbit_div_pow_shift (zero_lt_one.trans hβ.1).ne'
      α (pisotDegree β) M) n]
  rw [ho] at hh
  simpa only [greedyWord_radixValue] using hh

theorem cubeBlockEntropy_le_radix_entropy {β α : ℝ} (hβ : IsPisot β)
    {r : ℕ} (hr : 1 ≤ r) (J : ℕ) (hJ : 0 < J)
    (θ : CubeTheta (pisotDegree β) J) {Y : ℝ} (hY : 1 ≤ Y) :
    cubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
      (dyadicOrbitLaw (torusPowerOrbit β α (pisotDegree β)) Y) θ r ≤
      LambertDigits.Foundations.Entropy.empiricalNamesEntropy (greedyDigit β (radixValue β α)) r Y +
        radixEntropyConstant hβ J * log ((r : ℝ) + 1) := by
  rw [cubeBlockEntropy_powerOrbit_sample hβ J hJ θ r hY,
    LambertDigits.Foundations.Entropy.empirical_names_entropy_eq_sample _ _ _
      (LambertDigits.Averages.dyadicSet_nonempty hY)]
  exact (raw_itinerary_entropy_le_radix hβ r J hJ θ.val _).trans
    (add_le_add le_rfl (sharp_itinerary_cost_le_log hβ J hr))

/-- Averaging translated cube partitions preserves the same explicit
cost for the actual original orbit and the actual radix digit sequence. -/
theorem averaged_raw_entropy_le_radix_entropy {β α : ℝ} (hβ : IsPisot β)
    {r : ℕ} (hr : 1 ≤ r) (J : ℕ) (hJ : 0 < J) {Y : ℝ} (hY : 1 ≤ Y) :
    averagedCubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
      (dyadicOrbitLaw (torusPowerOrbit β α (pisotDegree β)) Y) r ≤
      LambertDigits.Foundations.Entropy.empiricalNamesEntropy (greedyDigit β (radixValue β α)) r Y +
        radixEntropyConstant hβ J * log ((r : ℝ) + 1) := by
  letI := cubeThetaMeasure_isProbabilityMeasure (minpoly ℤ β).natDegree hJ
  have hh := integral_mono
    (integrable_cubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
      (dyadicOrbitLaw (torusPowerOrbit β α (pisotDegree β)) Y) r)
    (integrable_const (LambertDigits.Foundations.Entropy.empiricalNamesEntropy
      (greedyDigit β (radixValue β α)) r Y +
        radixEntropyConstant hβ J * log ((r : ℝ) + 1)))
    (fun θ => cubeBlockEntropy_le_radix_entropy hβ hr J hJ θ hY)
  simpa only [integral_const, probReal_univ, one_smul, averagedCubeBlockEntropy] using hh

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.radixEntropyConstant_nonneg
#print axioms LambertDigits.Pisot.Rates.sharp_itinerary_cost_le_log
#print axioms LambertDigits.Pisot.Rates.raw_itinerary_entropy_le_radix
#print axioms LambertDigits.Pisot.Rates.cubeBlockEntropy_le_radix_entropy
#print axioms LambertDigits.Pisot.Rates.averaged_raw_entropy_le_radix_entropy
