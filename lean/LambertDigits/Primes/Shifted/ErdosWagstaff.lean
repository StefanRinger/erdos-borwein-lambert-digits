import LambertDigits.Primes.Shifted.ThreeClassCover
import LambertDigits.Primes.Shifted.RealScales

/-! # The complete three-class divisor-multiple estimate

`lem:ew`: a logarithmic counting bound and the stated rare-small-
prime-factor tail imply the uniform multiples rate with exponent
`ε^2/12`. Every class is estimated on actual positive finite prefixes.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:ew`: the full three-class theorem, including all finite prefix lengths.
-/
theorem erdosWagstaff_multiples_rate {S : Set ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hcount : HasLogCountingBound S) (hrare : HasRareSmallOmega S ε) :
    HasMultiplesRate S (ε ^ 2 / 12) := by
  obtain ⟨C₁, hC₁, h1⟩ := rareClass_log_bound hrare
  obtain ⟨C₂, hC₂, h2⟩ := smallCofactorClass_log_bound hcount
    (z := 1 - ε / 2) (by linarith) (by linarith)
  obtain ⟨C₃, hC₃, h3⟩ := largeCofactorClass_log_bound hcount
    (z := 1 - ε / 2) (by linarith) (by linarith)
  obtain ⟨C₄, hC₄, h4⟩ := excessClass_log_bound
    (z := 1 + ε / 2) (by linarith) (by linarith)
  let δ : ℝ := ε ^ 2 / 12
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : δ ≤ ε := by dsimp [δ]; nlinarith
  obtain ⟨hIm, hIp⟩ := omegaRate_two_parameters hε0 hε1
  let C : ℝ := C₁ + C₂ + C₃ + C₄ + (Real.log (16 : ℝ)) ^ δ
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro X Y hY
  have hlY : 1 ≤ Real.log (Y : ℝ) := by
    have hl3 := LambertDigits.Rates.erdos_log_three_lower
    have hh : Real.log (3 : ℝ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hY)
    linarith
  have hlY0 : 0 < Real.log (Y : ℝ) := by linarith
  have hB : 0 ≤ (Real.log (Y : ℝ)) ^ (-δ) := Real.rpow_nonneg hlY0.le _
  by_cases hXY : X ≤ Y
  · rw [multiplesCount_eq_zero_of_le S hXY, Nat.cast_zero]
    positivity
  have hYX : Y ≤ X := le_of_not_ge hXY
  have hlYX : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) (by exact_mod_cast hYX)
  by_cases hX : 16 ≤ X
  · have hb : (multiplesCount S X Y : ℝ) ≤
        ((rareClass S X Y ε).card : ℝ) + ((smallCofactorClass S X Y (1 - ε / 2)).card : ℝ) +
          ((largeCofactorClass S X (1 - ε / 2)).card : ℝ) + ((excessClass X Y (1 + ε / 2)).card : ℝ) := by
      exact_mod_cast threeClass_card_bound S hε0 hε1 X Y hY
    have hpow1 : (Real.log (Y : ℝ)) ^ (-ε) ≤ (Real.log (Y : ℝ)) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le hlY (by linarith)
    have hpow2 : (Real.log (Y : ℝ)) ^ (-omegaRate (1 - ε / 2)) ≤ (Real.log (Y : ℝ)) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le hlY (by dsimp [δ]; linarith)
    have hpow3 : (Real.log (X : ℝ)) ^ (-omegaRate (1 - ε / 2)) ≤ (Real.log (Y : ℝ)) ^ (-δ) :=
      (Real.rpow_le_rpow_of_nonpos hlY0 hlYX (by dsimp [δ] at hδ; linarith)).trans hpow2
    have hpow4 : (Real.log (Y : ℝ)) ^ (-omegaRate (1 + ε / 2)) ≤ (Real.log (Y : ℝ)) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le hlY (by dsimp [δ]; linarith)
    have hb1 := (h1 X Y hY).trans (mul_le_mul_of_nonneg_left hpow1 (by positivity : 0 ≤ C₁ * (X : ℝ)))
    have hb2 := (h2 X Y hY).trans (mul_le_mul_of_nonneg_left hpow2 (by positivity : 0 ≤ C₂ * (X : ℝ)))
    have hb3 := (h3 X hX).trans (mul_le_mul_of_nonneg_left hpow3 (by positivity : 0 ≤ C₃ * (X : ℝ)))
    have hb4 := (h4 X Y hY).trans (mul_le_mul_of_nonneg_left hpow4 (by positivity : 0 ≤ C₄ * (X : ℝ)))
    have hnon : 0 ≤ (Real.log (16 : ℝ)) ^ δ * (X : ℝ) * (Real.log (Y : ℝ)) ^ (-δ) := by positivity
    dsimp [C]
    nlinarith
  · have hcountX : multiplesCount S X Y ≤ X := by
      have hh := card_le_card (filter_subset (fun n => ∃ a ∈ S, Y < a ∧ a ∣ n) (Icc 1 X))
      simpa only [multiplesCount, Nat.card_Icc, Nat.add_sub_cancel] using hh
    have hlog16 : Real.log (Y : ℝ) ≤ Real.log (16 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) (by exact_mod_cast (show Y ≤ 16 by omega))
    have hp : (Real.log (Y : ℝ)) ^ δ ≤ (Real.log (16 : ℝ)) ^ δ :=
      Real.rpow_le_rpow hlY0.le hlog16 hδ.le
    have hone : 1 ≤ (Real.log (16 : ℝ)) ^ δ * (Real.log (Y : ℝ)) ^ (-δ) := by
      calc
        1 = (Real.log (Y : ℝ)) ^ δ * (Real.log (Y : ℝ)) ^ (-δ) := by
          rw [← Real.rpow_add hlY0]
          simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hp hB
    have hCb : (Real.log (16 : ℝ)) ^ δ ≤ C := by dsimp [C]; linarith
    have hCX : (X : ℝ) ≤ C * (X : ℝ) * (Real.log (Y : ℝ)) ^ (-δ) := by
      have hh := mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg X)
      have hh' := mul_le_mul_of_nonneg_right hCb (mul_nonneg (Nat.cast_nonneg X) hB)
      nlinarith
    exact (by exact_mod_cast hcountX : (multiplesCount S X Y : ℝ) ≤ X).trans hCX

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.erdosWagstaff_multiples_rate
