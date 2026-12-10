import LambertDigits.Foundations.Canonical.Pisot_Geometry.Integer
import LambertDigits.Pisot.Geometry.PisotAlgebra
import LambertDigits.Pisot.Geometry.TorusAssembly

/-! # Integer bases: the actual power orbit and full greedy normality

The scalar Fourier theorem and the empirical-circle weak-limit adapters are
reused from. The only new measure calculation is the mass of a canonical
circle interval. No Pisot coding or maximal-entropy assumption is used.
-/

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace LambertDigits.Pisot.Geometry

theorem exists_natCast_of_isIntegerBase {β : ℝ}
    (hβ : IsPisot β) (hInt : IsIntegerBase β) :
    ∃ B : ℕ, 2 ≤ B ∧ β = (B : ℝ) := by
  obtain ⟨z, hz⟩ := hInt
  have hz1 : (1 : ℤ) < z := by exact_mod_cast (hz ▸ hβ.1)
  have hz0 : 0 ≤ z := by omega
  have hzcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
  refine ⟨z.toNat, ?_, ?_⟩
  · have htwo : (2 : ℤ) ≤ (z.toNat : ℤ) := by omega
    exact_mod_cast htwo
  · rw [hz]
    exact_mod_cast hzcast.symm

/-- The quotient-circle Haar mass of an interval in the canonical unit interval. -/
theorem circleLebesgue_circleCylinder_real {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (LambertDigits.Digits.Laws.circleLebesgue (LambertDigits.Digits.Laws.circleCylinder a b) : ℝ) = b - a := by
  have hmap :
      (volume.restrict (Ico (0 : ℝ) 1)).map ((↑) : ℝ → UnitAddCircle) = volume := by
    rw [Measure.restrict_congr_set
      (Ico_ae_eq_Ioc : Ico (0 : ℝ) 1 =ᵐ[volume] Ioc (0 : ℝ) 1)]
    simpa only [zero_add] using (AddCircle.measurePreserving_mk (1 : ℝ) 0).map_eq
  have hset : (((↑) : ℝ → UnitAddCircle) ⁻¹' LambertDigits.Digits.Laws.circleCylinder a b) ∩
      Ico (0 : ℝ) 1 = Ico a b := by
    ext x
    constructor
    · rintro ⟨hx, hx01⟩
      change LambertDigits.Digits.Laws.circleRep (x : UnitAddCircle) ∈ Ico a b at hx
      simpa only [LambertDigits.Digits.Laws.circleRep_coe, Int.fract_eq_self.mpr hx01] using hx
    · intro hx
      have hx01 : x ∈ Ico (0 : ℝ) 1 :=
        ⟨ha.trans hx.1, lt_of_lt_of_le hx.2 hb⟩
      refine ⟨?_, hx01⟩
      change LambertDigits.Digits.Laws.circleRep (x : UnitAddCircle) ∈ Ico a b
      simpa only [LambertDigits.Digits.Laws.circleRep_coe, Int.fract_eq_self.mpr hx01] using hx
  rw [← FiniteMeasure.measureReal_eq_coe_coeFn]
  change ((volume : Measure UnitAddCircle) (LambertDigits.Digits.Laws.circleCylinder a b)).toReal = b - a
  rw [← hmap, Measure.map_apply AddCircle.measurable_mk'
    (LambertDigits.Digits.Laws.measurableSet_circleCylinder a b),
    Measure.restrict_apply (AddCircle.measurable_mk'
      (LambertDigits.Digits.Laws.measurableSet_circleCylinder a b)), hset, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem mFourier_torusPowerOrbit_one (β t : ℝ) (a : Fin 1 → ℤ) (n : ℕ) :
    UnitAddTorus.mFourier a (torusPowerOrbit β t 1 n) =
      LambertDigits.Digits.Laws.phaseChar ((a 0 : ℝ) * (β ^ n * t)) := by
  change (∏ i : Fin 1, fourier (a i) ((β ^ (n + i.val) * t : ℝ) : UnitAddCircle)) = _
  rw [Fin.prod_univ_one]
  simp only [Fin.val_zero, Nat.add_zero, LambertDigits.Digits.Laws.fourier_unit_coe]

/-- The existing circle weak-limit and word-frequency adapters give the
converse scalar Fourier implication with the canonical word convention. -/
theorem isNormal_of_integer_fourier {B : ℕ} (hB : 0 < B) (t : ℝ)
    (hFourier : ∀ k : ℤ, k ≠ 0 →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ range N, LambertDigits.Digits.Laws.phaseChar ((k : ℝ) * ((B : ℝ) ^ n * t))) /
          (N : ℂ)) atTop (𝓝 0)) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B t := by
  have hweak : Tendsto (LambertDigits.Digits.Laws.naturalCircleEmpirical B t) atTop
      (𝓝 LambertDigits.Digits.Laws.circleLebesgue) := by
    apply LambertDigits.Digits.Laws.finiteMeasure_tendsto_of_circleFourier
    intro k
    by_cases hk : k = 0
    · subst k
      rw [LambertDigits.Digits.Laws.circleFourier_circleLebesgue_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      simp only [LambertDigits.Digits.Laws.circleFourier_naturalCircleEmpirical, LambertDigits.Digits.Laws.cesaroMean,
        Int.cast_zero, zero_mul, LambertDigits.Digits.Laws.phaseChar_zero, sum_const, card_range,
        nsmul_eq_mul, mul_one, div_self hN0]
    · rw [LambertDigits.Digits.Laws.circleFourier_circleLebesgue_nonzero hk]
      simpa only [LambertDigits.Digits.Laws.circleFourier_naturalCircleEmpirical, LambertDigits.Digits.Laws.cesaroMean]
        using hFourier k hk
  intro r v hv
  have hlimit := LambertDigits.Digits.Laws.naturalWordFrequency_tendsto_of_circle_limit hB t hweak r v
  have hp : (0 : ℝ) < (B : ℝ) ^ r := pow_pos (by exact_mod_cast hB) r
  have hv' : (v : ℝ) + 1 ≤ (B : ℝ) ^ r := by
    exact_mod_cast (Nat.succ_le_of_lt hv)
  have hmass := circleLebesgue_circleCylinder_real
    (a := (v : ℝ) / (B : ℝ) ^ r) (b := ((v : ℝ) + 1) / (B : ℝ) ^ r)
    (by positivity) ((div_le_one hp).mpr hv')
    (div_le_div_of_nonneg_right (by linarith) hp.le)
  have hlength : ((v : ℝ) + 1) / (B : ℝ) ^ r -
      (v : ℝ) / (B : ℝ) ^ r = 1 / (B : ℝ) ^ r := by ring
  rw [hmass, hlength] at hlimit
  exact hlimit

/-- No coding assumption is needed in dimension one for integer bases. -/
theorem haarGeneric_torusPowerOrbit_natCast_one_iff
    (B : ℕ) (hB : 2 ≤ B) (t : ℝ) :
    HaarGeneric (torusPowerOrbit (B : ℝ) t 1) ↔ IsBetaNormal (B : ℝ) t := by
  rw [isBetaNormal_natCast_iff B hB t, haarGeneric_iff_fourier]
  constructor
  · intro h
    apply isNormal_of_integer_fourier (by omega : 0 < B) t
    intro k hk
    have ha : (fun _ : Fin 1 => k) ≠ 0 := by
      intro hzero
      exact hk (congrFun hzero 0)
    simpa only [LambertDigits.Averages.jointTorusCesaro, mFourier_torusPowerOrbit_one]
      using h (fun _ : Fin 1 => k) ha
  · intro ht a ha
    have ha0 : a 0 ≠ 0 := by
      intro hzero
      apply ha
      funext i
      have hi : i = 0 := Fin.eq_zero i
      simpa only [hi, Pi.zero_apply] using hzero
    simpa only [LambertDigits.Averages.jointTorusCesaro, mFourier_torusPowerOrbit_one]
      using LambertDigits.Digits.Laws.normal_fourier_cesaro hB ht ha0

theorem haarGeneric_torusPowerOrbit_natCast_iff
    (B : ℕ) (hB : 2 ≤ B) (t : ℝ) :
    HaarGeneric (torusPowerOrbit (B : ℝ) t (pisotDegree (B : ℝ))) ↔
      IsBetaNormal (B : ℝ) t := by
  rw [pisotDegree_natCast]
  exact haarGeneric_torusPowerOrbit_natCast_one_iff B hB t

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.exists_natCast_of_isIntegerBase
#print axioms LambertDigits.Pisot.Geometry.circleLebesgue_circleCylinder_real
#print axioms LambertDigits.Pisot.Geometry.isNormal_of_integer_fourier
#print axioms LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_natCast_one_iff
#print axioms LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_natCast_iff
