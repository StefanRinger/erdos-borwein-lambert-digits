import LambertDigits.Pairs.FixedGap.ExponentCharacter
import LambertDigits.Collision.FourierPairs
import LambertDigits.Collision.KernelPoisson

/-! # Exact finite resonance decomposition for an integer exponent difference -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical BigOperators Topology
namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the exact divisibility test on the character. -/
theorem integerPhaseRatioEqOneIff {t : ℕ} (ht : 0 < t) (v : ℤ) :
    LambertDigits.Digits.Laws.phaseChar ((v : ℝ) / t) = 1 ↔ (t : ℤ) ∣ v := by
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [LambertDigits.Digits.Laws.phaseChar_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have he : (v : ℝ) = (t : ℝ) * (k : ℝ) := by
      rw [div_eq_iff htR] at hk
      simpa only [mul_comm] using hk
    exact_mod_cast he
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp

/-- Paper: lem:sg-progressions (Lemma C.2), all t rational resonances with normalized mass. -/
theorem resonanceAverage {t : ℕ} (ht : 0 < t) (v : ℤ) :
    (1 / (t : ℂ)) * ∑ j ∈ range t,
      LambertDigits.Correlation.Interface.ePhase ((j : ℝ) / t * (v : ℝ)) =
        if (t : ℤ) ∣ v then 1 else 0 := by
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsum : (∑ j ∈ range t, LambertDigits.Correlation.Interface.ePhase ((j : ℝ) / t * (v : ℝ))) =
      ∑ j ∈ range t, LambertDigits.Digits.Laws.phaseChar ((v : ℝ) / t) ^ j := by
    apply sum_congr rfl
    intro j _
    change LambertDigits.Collision.ePhase _ = _
    rw [LambertDigits.Collision.ePhase_eq_phaseChar, ← LambertDigits.Digits.Laws.phaseChar_nat_mul]
    congr 1
    ring
  rw [hsum]
  by_cases hd : (t : ℤ) ∣ v
  · rw [if_pos hd, (integerPhaseRatioEqOneIff ht v).mpr hd]
    simp [htC]
  · rw [if_neg hd]
    have hz : LambertDigits.Digits.Laws.phaseChar ((v : ℝ) / t) ≠ 1 :=
      fun h => hd ((integerPhaseRatioEqOneIff ht v).mp h)
    have hp : LambertDigits.Digits.Laws.phaseChar ((v : ℝ) / t) ^ t = 1 := by
      rw [← LambertDigits.Digits.Laws.phaseChar_nat_mul,
        show (t : ℝ) * ((v : ℝ) / t) = v by field_simp,
        LambertDigits.Digits.Laws.phaseChar_intCast]
    rw [geom_sum_eq hz, hp, sub_self, zero_div, mul_zero]

/-- Paper: lem:sg-progressions (Lemma C.2), factoring every rational resonance before integration. -/
theorem weightedResonanceIntegral {t : ℕ} (ht : 0 < t) (v : ℤ) (F : ℝ → ℂ) :
    (1 / (t : ℂ)) * ∑ j ∈ range t,
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        F x * LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v : ℝ))) =
      if (t : ℤ) ∣ v then
        (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          F x * LambertDigits.Correlation.Interface.ePhase (x * ((v : ℝ) / t))) else 0 := by
  have hj (j : ℕ) :
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        F x * LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v : ℝ))) =
      LambertDigits.Correlation.Interface.ePhase ((j : ℝ) / t * (v : ℝ)) *
        (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          F x * LambertDigits.Correlation.Interface.ePhase (x * ((v : ℝ) / t))) := by
    have he : (fun x : ℝ => F x * LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v : ℝ))) =
        (fun x : ℝ => LambertDigits.Correlation.Interface.ePhase ((j : ℝ) / t * (v : ℝ)) *
          (F x * LambertDigits.Correlation.Interface.ePhase (x * ((v : ℝ) / t)))) := by
      funext x
      change F x * LambertDigits.Collision.ePhase _ = LambertDigits.Collision.ePhase _ * (F x * LambertDigits.Collision.ePhase _)
      rw [show ((j : ℝ) + x) / t * (v : ℝ) =
        (j : ℝ) / t * (v : ℝ) + x * ((v : ℝ) / t) by ring,
        LambertDigits.Collision.ePhase_add]
      ring
    rw [he, intervalIntegral.integral_const_mul]
  simp_rw [hj]
  rw [← sum_mul, ← mul_assoc, resonanceAverage ht v]
  split_ifs <;> simp

/-- Paper: lem:sg-progressions (Lemma C.2), exact integer orthogonality across all resonances. -/
theorem fullResonanceIntegral {t : ℕ} (ht : 0 < t) (v : ℤ) :
    (1 / (t : ℂ)) * ∑ j ∈ range t,
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v : ℝ))) =
      if v = 0 then 1 else 0 := by
  have h := weightedResonanceIntegral ht v (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  by_cases hd : (t : ℤ) ∣ v
  · rw [if_pos hd]
    obtain ⟨k, rfl⟩ := hd
    have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    have he : (((t : ℤ) * k : ℤ) : ℝ) / (t : ℝ) = k := by push_cast; field_simp
    rw [he]
    change (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), LambertDigits.Collision.ePhase (x * (k : ℝ))) = _
    rw [LambertDigits.Collision.integral_ePhase_integer_centered]
    simp [ht.ne']
  · have hv : v ≠ 0 := by intro h; exact hd (h ▸ dvd_zero (t : ℤ))
    simp [hd, hv]

/-- Paper: lem:sg-progressions (Lemma C.2), the full kernel is exactly the centered low integral. -/
theorem kernelCenteredIntegral {L : ℝ} (hL : 4 ≤ L) (y : ℝ) :
    LambertDigits.Collision.kernel L y =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (LambertDigits.Collision.eta (L * x) : ℂ) * LambertDigits.Correlation.Interface.ePhase (x * y) := by
  rw [LambertDigits.Collision.kernel_eq_setIntegral hL,
    intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
    integral_Icc_eq_integral_Ioc]
  simp only [neg_div]
  rfl

/-- Paper: lem:sg-progressions (Lemma C.2), the exact resonance low term. -/
theorem lowResonanceIntegral {t : ℕ} (ht : 0 < t) (v : ℤ) {L : ℝ} (hL : 4 ≤ L) :
    (1 / (t : ℂ)) * ∑ j ∈ range t,
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (LambertDigits.Collision.eta (L * x) : ℂ) *
          LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v : ℝ))) =
      if (t : ℤ) ∣ v then LambertDigits.Collision.kernel L ((v : ℝ) / t) else 0 := by
  rw [weightedResonanceIntegral ht v, kernelCenteredIntegral hL]

/-- Paper: lem:sg-progressions (Lemma C.2), exact low/high decomposition without a circle change of variables. -/
theorem resonanceLowHighSplit {t : ℕ} (ht : 0 < t) (v : ℤ) {L : ℝ} (hL : 4 ≤ L) :
    (if v = 0 then (1 : ℂ) else 0) =
      (if (t : ℤ) ∣ v then LambertDigits.Collision.kernel L ((v : ℝ) / t) else 0) +
      (1 / (t : ℂ)) * ∑ j ∈ range t,
        (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ((1 - LambertDigits.Collision.eta (L * x) : ℝ) : ℂ) *
            LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v : ℝ))) := by
  have hη : Continuous (fun x : ℝ => (LambertDigits.Collision.eta (L * x) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (LambertDigits.Collision.eta_continuous.comp (continuous_const.mul continuous_id))
  have hH : Continuous (fun x : ℝ => ((1 - LambertDigits.Collision.eta (L * x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub
      (LambertDigits.Collision.eta_continuous.comp (continuous_const.mul continuous_id)))
  have hphase (j : ℕ) : Continuous
      (fun x : ℝ => LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v : ℝ))) :=
    LambertDigits.Collision.continuous_ePhase.comp
      (((continuous_const.add continuous_id).div_const _).mul_const _)
  have hsplit (j : ℕ) :
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v : ℝ))) =
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (LambertDigits.Collision.eta (L * x) : ℂ) *
          LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v : ℝ))) +
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((1 - LambertDigits.Collision.eta (L * x) : ℝ) : ℂ) *
          LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v : ℝ))) := by
    have hlo : IntervalIntegrable (fun x : ℝ =>
        (LambertDigits.Collision.eta (L * x) : ℂ) *
          LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v : ℝ))) volume (-1 / 2) (1 / 2) :=
      (hη.mul (hphase j)).intervalIntegrable _ _
    have hhi : IntervalIntegrable (fun x : ℝ =>
        ((1 - LambertDigits.Collision.eta (L * x) : ℝ) : ℂ) *
          LambertDigits.Correlation.Interface.ePhase (((j : ℝ) + x) / t * (v : ℝ))) volume (-1 / 2) (1 / 2) :=
      (hH.mul (hphase j)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hlo hhi]
    apply intervalIntegral.integral_congr
    intro x _
    push_cast
    ring
  rw [← fullResonanceIntegral ht v, ← lowResonanceIntegral ht v hL]
  simp_rw [hsplit]
  rw [sum_add_distrib, mul_add]

/-- Paper: lem:sg-progressions (Lemma C.2), the literal low-frequency term. -/
def trueLowPart {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (b : ℕ) (m : ℤ) (L : ℝ) (n : ℕ) : ℂ :=
  if (t : ℤ) ∣ exponentDifference d b n - m then
    LambertDigits.Collision.kernel L (((exponentDifference d b n - m : ℤ) : ℝ) / t)
  else 0

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.integerPhaseRatioEqOneIff
#print axioms LambertDigits.Pairs.FixedGap.resonanceAverage
