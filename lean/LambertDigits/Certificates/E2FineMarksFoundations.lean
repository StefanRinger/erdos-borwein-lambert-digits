import LambertDigits.Certificates.E2FinePrimeDataConnection
import LambertDigits.Certificates.E2CertificateFineBasis
import LambertDigits.Certificates.E2MarksLowerMass

/-! The concrete two-entry initial vector and the final prime-tail rounding. -/

namespace LambertDigits.Certificates

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- The displayed initial integers are exactly the down-rounded large-prime start. -/
theorem e2FineInitialGrid_eq_startLift :
    e2FineInitialGrid = e2LargePrimeLift 511
      (e2LargePrimeStart e2FineGridScale
        72039828178676163439496557 72021302925519755574412039) := by
  funext u
  revert u
  decide +kernel

/-- Multiplying by the large-prime survival factor and rounding down preserves
coefficientwise domination. -/
theorem e2GridTailRound_le (D C K : ℕ) (hD : 0 < D) (hK : 1 ≤ K)
    (w : Fin (C + 1) → ℕ) (u : Fin (C + 1)) :
    e2GridWeight D C (fun v => w v * (K - 1) / K) u ≤
      (1 - 1 / (K : ℚ)) * e2GridWeight D C w u := by
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hK' : (0 : ℚ) < K := by exact_mod_cast (show 0 < K by omega)
  have hfloor : ((w u * (K - 1) / K : ℕ) : ℚ) ≤
      (w u : ℚ) * ((K - 1 : ℕ) : ℚ) / K := by
    apply (le_div_iff₀ hK').mpr
    exact_mod_cast Nat.div_mul_le_self (w u * (K - 1)) K
  unfold e2GridWeight
  refine (div_le_div_of_nonneg_right hfloor hD'.le).trans_eq ?_
  rw [Nat.cast_sub hK, Nat.cast_one]
  field_simp

/-- A rounded finite prime histogram is an actual arithmetic-mark lower weight. -/
theorem e2GridTailRound_le_actualMarkLaw
    (π : LambertDigits.Digits.Laws.MarkDensity) (hπ : LambertDigits.Digits.Laws.marksDensities π)
    (D C K H : ℕ) (hD : 0 < D) (hK : 1 ≤ K) (hH : 2 ≤ H)
    (w : Fin (C + 1) → ℕ)
    (hw : ∀ u, e2GridWeight D C w u ≤ e2LowerMarkMass K.primesLE H u.val)
    (u : Fin (C + 1)) :
    (e2GridWeight D C (fun v => w v * (K - 1) / K) u : ℝ) ≤
      (LambertDigits.Digits.Laws.integerMarkLaw π hπ).real {u.val} := by
  have hK' : (1 : ℚ) ≤ K := by exact_mod_cast hK
  have hfactor : (0 : ℚ) ≤ 1 - 1 / (K : ℚ) := by
    have hKpos : (0 : ℚ) < K := lt_of_lt_of_le (by norm_num) hK'
    exact sub_nonneg.mpr ((div_le_one hKpos).mpr hK')
  have hrat := (e2GridTailRound_le D C K hD hK w u).trans
    (mul_le_mul_of_nonneg_left (hw u) hfactor)
  have hreal : (e2GridWeight D C (fun v => w v * (K - 1) / K) u : ℝ) ≤
      (1 - 1 / (K : ℝ)) * (e2LowerMarkMass K.primesLE H u.val : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      using Rat.cast_mono (K := ℝ) hrat
  exact hreal.trans (e2LowerMarkMass_le_actualMarkLaw π hπ K H u.val hK hH)

#print axioms e2FineInitialGrid_eq_startLift
#print axioms e2GridTailRound_le_actualMarkLaw

end LambertDigits.Certificates
