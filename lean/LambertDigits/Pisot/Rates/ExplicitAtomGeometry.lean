import LambertDigits.Rates.Pisot.Arithmetic.TorusNumerics

/-! Finite numerical target-width and gap inequalities for the genuine optimized tower. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence
open scoped Classical Topology
open LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic LambertDigits.Normality.Divergence.Pisot
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false

/-- `thm:rate-pisot`: finite majorant at the actual signed reading length.
-/
theorem atomNormalizedMajorant_le_at {a : ℕ} (d : MStarDataDiv a)
    (bottom κ CT : ℝ) (hCT : 0≤CT) (Jread Y : ℕ)
    (ht : CT*((cellH d Y:ℝ)^(1/(2*κ))*(a:ℝ)^(-(cellH d Y:ℝ)))≤1)
    (hr : (128:ℝ)*((cellH d Y:ℝ)^(4+1/(2*κ))*(a:ℝ)^(-(1/2:ℝ)*cellH d Y))≤1)
    (hH : 8≤cellH d Y) (hL : (L0 d bottom Y:ℝ)≤(cellH d Y:ℝ)/8)
    (hJ : (Jread:ℝ)≤128*(cellH d Y:ℝ)^4) :
    atomNormalizedMajorant (a:ℝ) κ CT (mu d Y) (cellH d Y) (L0 d bottom Y) (Jread)≤
      4*atomDelta d κ Y*(a:ℝ)^(-2*(L0 d bottom Y:ℝ)) := by
  have ha : (2:ℝ)≤a := by exact_mod_cast d.two_le_a
  have ha₁ : (1:ℝ)<a := by linarith
  let Δ := cellWidth κ (cellH d Y) * (a : ℝ)^(-2 * (L0 d bottom Y : ℝ))
  have hΔ : 0 ≤ Δ := mul_nonneg (cellWidth_pos (κ := κ) (by omega)).le
    (Real.rpow_nonneg (by positivity) _)
  have hit := atom_target_majorant_le (κ := κ) ha₁ hCT (by omega) hL
    (poissonCellHeight_sq_le (mu_nonneg d Y))
  have hirt : atomRhoMax (a : ℝ) (L0 d bottom Y) *
      ((Jread : ℝ) * (a : ℝ) ^ (-(cellH d Y : ℝ))) ≤ Δ := by
    apply (atom_reserve_majorant_le (κ := κ) ha₁ (by positivity) hH hL hJ).trans
    simpa only [Δ, mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hr hΔ
  have hitt : CT * (a : ℝ) ^ (-2 * mu d Y) ≤ Δ := by
    apply hit.trans
    simpa only [Δ, mul_one, mul_assoc] using mul_le_mul_of_nonneg_left ht hΔ
  have hsel := literal_selected_tail_le (κ := κ) (L₀ := L0 d bottom Y) ha (by omega : 0 < cellH d Y)
  unfold atomNormalizedMajorant atomTailBracket
  rw [mul_add]
  change CT * (a : ℝ) ^ (-2 * mu d Y) +
      (atomRhoMax (a : ℝ) (L0 d bottom Y) * _ +
        atomRhoMax (a : ℝ) (L0 d bottom Y) * ((Jread : ℝ) * (a : ℝ) ^ (-(cellH d Y : ℝ)))) ≤ _
  dsimp only [Δ, atomDelta] at *
  nlinarith

/-- `thm:rate-pisot`: finite normalized width at every actual cell.
-/
theorem normalized_width_le_cellWidth_at {a : ℕ} (d : MStarDataDiv a)
    (bottom κ CT C : ℝ) (hκ : 0<κ) (hC : 0<C) (Jread Y : ℕ)
    (hL : 4*(a:ℝ)^(-(L0 d bottom Y:ℝ))≤log a*C^(-1/(2*κ)))
    (hwidth : atomNormalizedMajorant (a:ℝ) κ CT (mu d Y) (cellH d Y)
      (L0 d bottom Y) (Jread)≤4*atomDelta d κ Y*(a:ℝ)^(-2*(L0 d bottom Y:ℝ)))
    (hH : 0<cellH d Y) :
    ∀K:ℕ,0<K → (K:ℝ)≤C*cellH d Y →
      atomNormalizedMajorant (a:ℝ) κ CT (mu d Y) (cellH d Y) (L0 d bottom Y) (Jread)≤
        atomRhoMin (a:ℝ) (L0 d bottom Y)*log a*cellWidth κ K := by
  have ha : (1:ℝ)<a := by exact_mod_cast (show 1<a by have := d.two_le_a;omega)
  have ha₀ : (0:ℝ)<a := by linarith
  intro K hK hKH
  have hKwidth := cellWidth_lower_of_cell_length_le hκ hC hH hK hKH
  have hδ : 0 ≤ cellWidth κ (cellH d Y) := (cellWidth_pos hH).le
  calc
    _ ≤ 4 * cellWidth κ (cellH d Y) * (a : ℝ)^(-2 * (L0 d bottom Y : ℝ)) := hwidth
    _ = (cellWidth κ (cellH d Y) * (a : ℝ)^(-(L0 d bottom Y : ℝ))) *
        (4 * (a : ℝ)^(-(L0 d bottom Y : ℝ))) := by
      have he : (a : ℝ)^(-2 * (L0 d bottom Y : ℝ)) =
          (a : ℝ)^(-(L0 d bottom Y : ℝ)) * (a : ℝ)^(-(L0 d bottom Y : ℝ)) := by
        rw [← Real.rpow_add ha₀]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ (cellWidth κ (cellH d Y) * (a : ℝ)^(-(L0 d bottom Y : ℝ))) *
        (Real.log a * C ^ (-1 / (2 * κ))) :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hδ (Real.rpow_nonneg ha₀.le _))
    _ = atomRhoMin (a : ℝ) (L0 d bottom Y) * Real.log a *
        (C ^ (-1 / (2 * κ)) * cellWidth κ (cellH d Y)) := by unfold atomRhoMin; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hKwidth
      (mul_nonneg (Real.rpow_nonneg ha₀.le _) (Real.log_pos ha).le)

/-- `thm:rate-pisot`: real target width from a finite normalized bound.
-/
theorem real_paper_width_at {a : ℕ} (d : MStarDataDiv a)
    (bottom κ CT C : ℝ) (hκ : 0 < κ) (hCT : 0 ≤ CT) (hC : 0 < C)
    {β angle : ℝ} (hβ : 0 < β) (hlog : log (a : ℝ) * angle = log β)
    (Jread Y : ℕ)
    (hL : 4*(a:ℝ)^(-(L0 d bottom Y:ℝ)) ≤ log a*C^(-1/(2*κ)))
    (hwidth : atomNormalizedMajorant (a:ℝ) κ CT (mu d Y) (cellH d Y)
      (L0 d bottom Y) Jread ≤ 4*atomDelta d κ Y*(a:ℝ)^(-2*(L0 d bottom Y:ℝ)))
    (hH : 0 < cellH d Y) :
    ∀ K : ℕ, 0 < K → (K:ℝ) ≤ C*cellH d Y →
      ∀ q : ℤ, ∀ iota : ℝ, iota ≤ CT/β^(ell d Y) →
        -angle*(ell d Y:ℝ)+2*mu d Y ≤ (q:ℝ) →
        (iota+atomTailAt (a:ℝ) κ (cellH d Y) (L0 d bottom Y) Jread q)/(a:ℝ)^q ≤
          atomRhoMin (a:ℝ) (L0 d bottom Y)*log a*cellWidth κ K := by
  have ha : 1 < (a:ℝ) := by exact_mod_cast (show 1<a by have := d.two_le_a; omega)
  have hY := normalized_width_le_cellWidth_at d bottom κ CT C hκ hC Jread Y hL hwidth hH
  intro K hK hKH q iota hiota hq
  have hnorm := real_normalized_target_bound ha hβ hlog hCT (ell d Y) q hiota hq
  exact (atom_actual_normalized_le (by linarith : 0 < (a:ℝ)) _ _ _ q hnorm).trans (hY K hK hKH)

/-- `thm:rate-pisot`: strict real gap from finite reserve inequalities.
-/
theorem real_paper_gap_at {a : ℕ} (d : MStarDataDiv a)
    (bottom κ gap : ℝ) (hκ : 0 < κ) (Jread Y : ℕ)
    (hsmall : 5*(a:ℝ)^(-(cellH d Y:ℝ)) < gap)
    (hwidth : atomNormalizedMajorant (a:ℝ) κ 0 (mu d Y) (cellH d Y)
      (L0 d bottom Y) Jread ≤ 4*atomDelta d κ Y*(a:ℝ)^(-2*(L0 d bottom Y:ℝ)))
    (hL : (L0 d bottom Y:ℝ) ≤ (cellH d Y:ℝ)/8) (hH : 8 ≤ cellH d Y) :
    ∀ q : ℤ, (q:ℝ) ≤ -4*(cellH d Y:ℝ) →
      atomRhoMax (a:ℝ) (L0 d bottom Y)*(a:ℝ)^q +
        atomTailAt (a:ℝ) κ (cellH d Y) (L0 d bottom Y) Jread q < gap := by
  have ha : 1 < (a:ℝ) := by exact_mod_cast (show 1<a by have := d.two_le_a; omega)
  have ha₀ : 0 < (a:ℝ) := by linarith
  intro q hqhi
  have hH₀ : 0 < cellH d Y := by omega
  have hHr : (8 : ℝ) ≤ cellH d Y := by exact_mod_cast hH
  have hnorm := (atom_actual_normalized_le (κ := κ) (CT := 0)
    (μ := mu d Y) (iota := 0) ha₀
    (cellH d Y) (L0 d bottom Y)
    (Jread) q (by simp)).trans hwidth
  have hδ := cellWidth_le_one_of_pos hκ (by omega : 1 ≤ cellH d Y)
  have hp : (a : ℝ) ^ (-2 * (L0 d bottom Y : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha.le (by
      have hL0 : (0 : ℝ) ≤ L0 d bottom Y := by positivity
      linarith)
  have hD : cellWidth κ (cellH d Y) *
      (a : ℝ) ^ (-2 * (L0 d bottom Y : ℝ)) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hδ hp (Real.rpow_nonneg ha₀.le _) (by norm_num : (0 : ℝ) ≤ 1)
  have htotal : atomTailAt (a : ℝ) κ (cellH d Y)
      (L0 d bottom Y) (Jread) q ≤ 4 * (a : ℝ) ^ q := by
    apply (div_le_iff₀ (zpow_pos ha₀ q)).mp
    simpa only [zero_add] using hnorm.trans (by dsimp only [atomDelta]; nlinarith)
  have hqpow : (a : ℝ) ^ q ≤ (a : ℝ) ^ (-(cellH d Y : ℝ)) := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  have hpivot : atomRhoMax (a : ℝ) (L0 d bottom Y) * (a : ℝ) ^ q ≤
      (a : ℝ) ^ (-(cellH d Y : ℝ)) := by
    rw [atomRhoMax, ← Real.rpow_intCast, ← Real.rpow_add ha₀]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  nlinarith

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.atomNormalizedMajorant_le_at

#print axioms LambertDigits.Pisot.Rates.normalized_width_le_cellWidth_at

#print axioms LambertDigits.Pisot.Rates.real_paper_width_at

#print axioms LambertDigits.Pisot.Rates.real_paper_gap_at
