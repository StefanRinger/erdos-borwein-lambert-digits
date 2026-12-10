/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIGeometry

/-! # Geometry at a free auxiliary scale

The numerical argument is adapted from the geometry portions of
`Correlation/SIGeometry.lean` and `Correlation/TopPrefix.lean`.  Unlike their AS-specialized
applications, this statement assumes only the free-scale relation from
Proposition E.12.  No density or prime-value assumption occurs here.
-/

namespace LambertDigits.Correlation.Construction

noncomputable section

/-- Paper: prop:AS-distance (Proposition E.12), the free-scale numerical ranges. -/
theorem freeScaleGeometry (A₀ : ℕ) (hA₀ : 1000 ≤ A₀) :
    ∃ L₁ : ℝ, 2 ≤ L₁ ∧
      ∀ L X : ℝ, L₁ ≤ L → 0 < X → L ^ A₀ ≤ Real.log X / 3 →
        ShortIntervalRange X L ∧
        Real.exp (L ^ A₀) ≤ Real.sqrt X / 2 ∧
        L ^ (1 / 100 : ℝ) ≤ Real.sqrt X / 2 := by
  refine ⟨400, by norm_num, ?_⟩
  intro L X hL hX hscale
  have hLone : 1 ≤ L := by linarith
  have hLzero : 0 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hpow2 : L ^ (2 : ℕ) ≤ L ^ A₀ :=
    pow_le_pow_right₀ hLone (by omega)
  have hpow1000 : L ^ (1000 : ℕ) ≤ L ^ A₀ :=
    pow_le_pow_right₀ hLone hA₀
  have hLsq : (160000 : ℝ) ≤ L ^ (2 : ℕ) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 400) hL 2
    norm_num at hh
    exact hh
  have hlogone : 1 ≤ Real.log X := by
    nlinarith only [hscale, hpow2, hLsq]
  have hXtwo : 2 ≤ X := by
    have hh := Real.add_one_le_exp (Real.log X)
    rw [Real.exp_log hX] at hh
    linarith
  have hsqrtpos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hsmallpos : 0 < Real.sqrt X / 8 := by positivity
  have hsqrtExp : Real.exp (Real.log X / 2) = Real.sqrt X := by
    rw [← Real.log_sqrt hX.le, Real.exp_log hsqrtpos]
  have hsqrt : (8 : ℝ) ^ (5 : ℕ) ≤ Real.sqrt X := by
    have hh := Real.add_one_le_exp (Real.log X / 2)
    rw [hsqrtExp] at hh
    norm_num
    nlinarith only [hscale, hpow2, hLsq, hh]
  have hlog8 : Real.log 8 ≤ (8 : ℝ) := Real.log_le_self (by norm_num)
  have hlogsmall : Real.log (Real.sqrt X / 8) = Real.log X / 2 - Real.log 8 := by
    rw [Real.log_div hsqrtpos.ne' (by norm_num), Real.log_sqrt hX.le]
  have hshort : Real.exp (2 * L) ≤ Real.sqrt X / 8 := by
    apply (Real.exp_le_exp.mpr (show 2 * L ≤ Real.log (Real.sqrt X / 8) from ?_)).trans_eq
      (Real.exp_log hsmallpos)
    rw [hlogsmall]
    nlinarith only [hscale, hpow2, hlog8, hL, sq_nonneg (L - 2)]
  have hlong : Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ Real.sqrt X / 8 := by
    apply (Real.exp_le_exp.mpr (show (1 / 2 : ℝ) * L ^ (1000 : ℝ) ≤
        Real.log (Real.sqrt X / 8) from ?_)).trans_eq (Real.exp_log hsmallpos)
    rw [hlogsmall]
    norm_num only [Real.rpow_ofNat]
    nlinarith only [hscale, hpow1000, hpow2, hLsq, hlog8]
  have hsqrtX : Real.sqrt X ≤ X :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hshortX : Real.exp (2 * L) ≤ X / 8 :=
    hshort.trans (div_le_div_of_nonneg_right hsqrtX (by norm_num))
  have hupper : 3 * X * Real.exp (2 * L) + 1 ≤ X ^ (2 : ℕ) := by
    have hh := mul_le_mul_of_nonneg_left hshortX (show 0 ≤ 3 * X by positivity)
    nlinarith only [hh, hXtwo, sq_nonneg (X - 2)]
  have hfive : X ^ (2 : ℕ) ≤ (Real.sqrt X / 8) ^ (5 : ℕ) := by
    rw [div_pow]
    apply (le_div_iff₀ (show (0 : ℝ) < 8 ^ (5 : ℕ) by norm_num)).mpr
    calc
      X ^ (2 : ℕ) * 8 ^ (5 : ℕ) =
          ((Real.sqrt X) ^ (2 : ℕ)) ^ (2 : ℕ) * 8 ^ (5 : ℕ) := by
        rw [Real.sq_sqrt hX.le]
      _ = (Real.sqrt X) ^ (4 : ℕ) * 8 ^ (5 : ℕ) := by ring
      _ ≤ (Real.sqrt X) ^ (4 : ℕ) * Real.sqrt X :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (Real.sqrt X) ^ (5 : ℕ) := by ring
  have htwenty : (20 : ℝ) ≤ L ^ (199 / 200 : ℝ) := by
    have hroot : (20 : ℝ) ≤ Real.sqrt L :=
      Real.le_sqrt_of_sq_le (by norm_num; exact hL)
    have hp := Real.rpow_le_rpow_of_exponent_le hLone
      (show (1 / 2 : ℝ) ≤ 199 / 200 by norm_num)
    rw [← Real.sqrt_eq_rpow] at hp
    exact hroot.trans hp
  have hten : 10 ≤ Real.exp (L ^ (199 / 200 : ℝ)) / 2 := by
    linarith only [htwenty, Real.add_one_le_exp (L ^ (199 / 200 : ℝ))]
  have hsmallpower : L ^ (1000 : ℕ) ≤ Real.log X := by
    linarith only [hpow1000, hscale, hlogone]
  have hmodpower : L ^ (8 : ℕ) ≤ Real.log X ^ (1 / 125 : ℝ) := by
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ L ^ (1000 : ℕ))
      hsmallpower (by norm_num : (0 : ℝ) ≤ 1 / 125)
    rw [← Real.rpow_natCast_mul hLzero] at hp
    norm_num at hp
    exact hp
  have hcube : (32 : ℝ) ≤ L ^ (3 : ℕ) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4)
      (show (4 : ℝ) ≤ L by linarith) 3
    norm_num at hp
    linarith
  have hmod : (2 * L) ^ (5 : ℕ) ≤ Real.log X ^ (1 / 125 : ℝ) := by
    calc
      (2 * L) ^ (5 : ℕ) = 32 * L ^ (5 : ℕ) := by ring
      _ ≤ L ^ (3 : ℕ) * L ^ (5 : ℕ) :=
        mul_le_mul_of_nonneg_right hcube (by positivity)
      _ = L ^ (8 : ℕ) := by ring
      _ ≤ Real.log X ^ (1 / 125 : ℝ) := hmodpower
  have hgeom : ShortIntervalRange X L := by
    refine ⟨hX.le, hLone, ?_, hfive, hshort, hupper, hlong, hten, hmod⟩
    norm_num at hsqrt
    linarith
  have hprefix : Real.exp (L ^ A₀) ≤ Real.sqrt X / 2 := by
    have hpos : 0 < Real.sqrt X / 2 := by positivity
    apply (Real.exp_le_exp.mpr (show L ^ A₀ ≤ Real.log (Real.sqrt X / 2) from ?_)).trans_eq
      (Real.exp_log hpos)
    rw [Real.log_div hsqrtpos.ne' (by norm_num), Real.log_sqrt hX.le]
    have hlog2 : Real.log 2 ≤ (2 : ℝ) := Real.log_le_self (by norm_num)
    nlinarith only [hscale, hpow2, hLsq, hlog2]
  have hgap : L ^ (1 / 100 : ℝ) ≤ Real.sqrt X / 2 := by
    calc
      L ^ (1 / 100 : ℝ) ≤ L := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hLone (show (1 / 100 : ℝ) ≤ 1 by norm_num)
      _ ≤ Real.exp (2 * L) := by linarith only [hL, Real.add_one_le_exp (2 * L)]
      _ ≤ Real.sqrt X / 8 := hshort
      _ ≤ Real.sqrt X / 2 := by linarith [Real.sqrt_nonneg X]
  exact ⟨hgeom, hprefix, hgap⟩

#print axioms freeScaleGeometry

end
end LambertDigits.Correlation.Construction
