import LambertDigits.Thin.SparseParameter

/-!
# The quantities z, T, and X in the order used in the paper
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin

def sparseSmallPrimeCutoff (b : ℕ) : ℕ := ⌈(b : ℝ) ^ ((1 : ℝ) / 5)⌉₊

def sparseScale (b M P : ℕ) : ℕ := 8 * b * M * P

def sparseSampleLength (b M P : ℕ) : ℕ := sparseScale b M P ^ 2

def sparseUpperPosition (b M P : ℕ) : ℕ := 4 * b * M * P * sparseSampleLength b M P

theorem twice_sparseUpperPosition (b M P : ℕ) :
    2 * sparseUpperPosition b M P = sparseScale b M P ^ 3 := by
  simp only [sparseUpperPosition, sparseSampleLength, sparseScale]
  ring

theorem sparseScale_ge {b M P : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M) (hP : 1 ≤ P) :
    8 ≤ sparseScale b M P ∧ b ≤ sparseScale b M P := by
  have hMP : 1 ≤ M * P := by nlinarith
  have hbMP : b ≤ b * (M * P) := by nlinarith
  dsimp [sparseScale]
  constructor <;> nlinarith

theorem sparseUpperPosition_ge {b M P : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M) (hP : 1 ≤ P) :
    2 ≤ sparseUpperPosition b M P ∧ b ≤ sparseUpperPosition b M P := by
  have hR := sparseScale_ge hb hM hP
  have hT : 1 ≤ sparseSampleLength b M P := by
    dsimp [sparseSampleLength]
    nlinarith [sq_nonneg (sparseScale b M P : ℤ)]
  have hMP : 1 ≤ M * P := by nlinarith
  have hMPT : 1 ≤ M * P * sparseSampleLength b M P := by nlinarith
  have hbMP : b ≤ b * (M * P * sparseSampleLength b M P) := by nlinarith
  dsimp [sparseUpperPosition]
  constructor <;> nlinarith

theorem sparseSmallPrimeCutoff_bounds {b : ℕ} (hb : 1 ≤ b) :
    1 ≤ sparseSmallPrimeCutoff b ∧
      (b : ℝ) ^ ((1 : ℝ) / 5) ≤ (sparseSmallPrimeCutoff b : ℝ) ∧
      (sparseSmallPrimeCutoff b : ℝ) ≤ 2 * (b : ℝ) ^ ((1 : ℝ) / 5) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hr : (1 : ℝ) ≤ (b : ℝ) ^ ((1 : ℝ) / 5) :=
    Real.one_le_rpow hbR (by norm_num)
  have hlo := Nat.le_ceil ((b : ℝ) ^ ((1 : ℝ) / 5))
  have hhi := Nat.ceil_lt_add_one (le_trans zero_le_one hr)
  refine ⟨?_, hlo, ?_⟩
  · exact_mod_cast hr.trans hlo
  · change (⌈(b : ℝ) ^ ((1 : ℝ) / 5)⌉₊ : ℝ) ≤ _
    linarith

theorem sparseSmallPrimeCutoff_tendsto :
    Tendsto sparseSmallPrimeCutoff atTop atTop := by
  have hr : Tendsto (fun b : ℕ => (b : ℝ) ^ ((1 : ℝ) / 5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
  exact tendsto_nat_ceil_atTop.comp hr

theorem sparseScale_residual_tendsto {c : ℕ → ℤ}
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) :
    Tendsto (fun K : ℕ => sparseScale (residualMinimum c K) (supportLcm c K)
      (smallPrimeProduct (sparseSmallPrimeCutoff (residualMinimum c K)))) atTop atTop := by
  apply tendsto_atTop_mono _ (residualMinimum_tendsto hinf)
  intro K
  exact (sparseScale_ge (residualMinimum_pos hinf K) (supportLcm_pos c K)
    (smallPrimeProduct_pos _)).2

theorem sparseWindowLength_le_logX {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {eta : ℝ} (heta : 0 ≤ eta) {b X : ℕ} (hb : 1 ≤ b) (hbX : b ≤ X) (hX : 2 ≤ X) :
    (sparseWindowLength B q eta b X : ℝ) ≤ 4 * Real.logb B X +
      (sliceWindowConstant B q eta + 2 * Real.logb B (6 * ((q : ℝ) * eta + 1)) + 2) := by
  have hfirst : (sparseFirstLength B q eta b : ℝ) ≤
      2 * Real.logb B b + sliceWindowConstant B q eta := by
    have hle : sparseFirstLength B q eta b ≤ sliceWindowLength B q eta b := by
      simp only [sparseFirstLength, sliceWindowLength]
      omega
    exact (Nat.cast_le.mpr hle).trans
      (sliceWindowLength_le_log hB q heta (by exact_mod_cast hb))
  have hsecond := sparseSecondLength_le_log hB q heta hX
  have hlog : Real.logb B b ≤ Real.logb B X :=
    Real.logb_le_logb_of_le (by exact_mod_cast (show 1 < B by omega))
      (by exact_mod_cast hb) (Nat.cast_le.mpr hbX)
  dsimp [sparseWindowLength]
  push_cast
  linarith

/-- The logarithmic length bound in the external quantity R = 8bMP. -/
theorem exists_sparseWindowLength_le_log_scale {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {eta : ℝ} (heta : 0 ≤ eta) :
    ∃ C : ℝ, 0 < C ∧ ∀ b M P : ℕ, 1 ≤ b → 1 ≤ M → 1 ≤ P →
      (sparseWindowLength B q eta b (sparseUpperPosition b M P) : ℝ) ≤
        C * Real.log (sparseScale b M P) := by
  let D : ℝ := sliceWindowConstant B q eta +
    2 * Real.logb B (6 * ((q : ℝ) * eta + 1)) + 2
  let C : ℝ := 12 / Real.log B + max D 0 / Real.log 2 + 1
  have hlogB : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro b M P hb hM hP
  let R := sparseScale b M P
  let X := sparseUpperPosition b M P
  have hR : 2 ≤ R := le_trans (by norm_num) (sparseScale_ge hb hM hP).1
  have hX := sparseUpperPosition_ge hb hM hP
  have hlen := sparseWindowLength_le_logX hB q heta hb hX.2 hX.1
  have hXR : X ≤ R ^ 3 := by have h := twice_sparseUpperPosition b M P; dsimp [X, R]; omega
  have hlogR : Real.log (2 : ℝ) ≤ Real.log (R : ℝ) :=
    Real.log_le_log (by norm_num) (Nat.cast_le.mpr hR)
  have hlogX : Real.log (X : ℝ) ≤ 3 * Real.log (R : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast (show 0 < X by dsimp [X]; omega))
      (Nat.cast_le.mpr hXR : (X : ℝ) ≤ (R ^ 3 : ℕ))
    simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h
  have hlogdiv := div_le_div_of_nonneg_right hlogX hlogB.le
  have hD : D ≤ max D 0 / Real.log 2 * Real.log (R : ℝ) := by
    calc
      _ ≤ max D 0 := le_max_left _ _
      _ = max D 0 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogR (div_nonneg (le_max_right _ _) hlog2.le)
  have hRpos : 0 ≤ Real.log (R : ℝ) := (le_of_lt hlog2).trans hlogR
  change (sparseWindowLength B q eta b X : ℝ) ≤ C * Real.log (R : ℝ)
  change (sparseWindowLength B q eta b X : ℝ) ≤ 4 * (Real.log (X : ℝ) / Real.log B) + D at hlen
  dsimp [C]
  simp only [div_eq_mul_inv] at hlogdiv hD hlen ⊢
  nlinarith

end LambertDigits.Thin
