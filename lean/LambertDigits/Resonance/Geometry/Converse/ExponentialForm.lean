import LambertDigits.Resonance.Geometry.Converse.MantissasIntervals

/-! Exact conversion of an actual coefficient term to height times mantissa. -/

noncomputable section
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

theorem term_eq_height_mul_mantissa
    {a B α : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hlog : Real.log a * α = Real.log B)
    (Z j : ℕ) (e vbar : ℤ) (γ : ℝ) :
    a ^ Z * (γ * a ^ e) / B ^ j =
      γ * a ^ ((Z : ℤ) + vbar - ⌈(j : ℝ) * α⌉) *
        powerMantissaValue a α (fun _ => e - vbar) (j : ℤ) := by
  have hterm : a ^ Z * a ^ e / B ^ j =
      a ^ ((Z : ℤ) + vbar - ⌈(j : ℝ) * α⌉) *
        powerMantissaValue a α (fun _ => e - vbar) (j : ℤ) := by
    unfold powerMantissaValue xi
    rw [← Real.rpow_natCast a Z, ← Real.rpow_intCast a e,
      ← Real.rpow_natCast B j,
      ← Real.rpow_intCast a ((Z : ℤ) + vbar - ⌈(j : ℝ) * α⌉)]
    simp only [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hB]
    rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    push_cast
    rw [← hlog]
    ring
  calc
    a ^ Z * (γ * a ^ e) / B ^ j = γ * (a ^ Z * a ^ e / B ^ j) := by ring
    _ = γ * (a ^ ((Z : ℤ) + vbar - ⌈(j : ℝ) * α⌉) *
        powerMantissaValue a α (fun _ => e - vbar) (j : ℤ)) := by rw [hterm]
    _ = _ := by ring

#print axioms term_eq_height_mul_mantissa

end LambertDigits.Resonance.Geometry.Converse
