import LambertDigits.Transcendence.LinearForms.ValueGapHouse
import LambertDigits.Transcendence.LinearForms.AuxiliaryFunctionExponent

/-! # Uniform house exponent after choosing B₀(ν)

The already
established threshold of the auxiliary-function step contains exactly
all fixed prefactors needed here. It is used with the harmless base
constant one. The resulting exponent constant depends only on the fixed
pair and a_c.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

def cwHalfJetHouseConstant (b : BakerPair) (a_c : ℝ) : ℝ :=
  a_c + 60 * (b.degree : ℝ) + 8 * cwRootHouse b + 5

theorem cwHalfJetHouseConstant_pos (b : BakerPair) (a_c : ℝ) (ha : 0 < a_c) :
    0 < cwHalfJetHouseConstant b a_c := by
  unfold cwHalfJetHouseConstant
  have hH := cwRootHouse_one_le b
  have hd : (0 : ℝ) ≤ b.degree := Nat.cast_nonneg _
  linarith

theorem cwHalfJetAlgebraic_house_le_exp (b : BakerPair) (ν : ℕ) (B a_c : ℝ)
    (hν : 2 ≤ ν) (hthreshold : cwSeedHeightThreshold b.degree ν 1 ≤ B)
    (p : ℤ) (q J r k s : ℕ) (c : CWCoefficients (cwParameters b.degree ν B))
    (hq : 1 ≤ q) (hp : |(p : ℝ)| ≤ B)
    (hr : r ≤ (cwParameters b.degree ν B).T)
    (hk : k ≤ (cwParameters b.degree ν B).T)
    (hs : s ≤ 2 ^ (J + 1) * (cwParameters b.degree ν B).S)
    (hcoeff : cwCoefficientBound (cwParameters b.degree ν B) c
      (Real.exp (a_c * cwScale ν 7 B)))
    (hsupport : cwSupport (cwParameters b.degree ν B) J c) :
    NumberField.house (cwHalfJetAlgebraic b (cwParameters b.degree ν B) p q J r k s c) ≤
      Real.exp (cwHalfJetHouseConstant b a_c * cwScale ν 7 B) := by
  let P := cwParameters b.degree ν B
  let X := cwScale ν 7 B
  obtain ⟨hB, _, hfac, hfreq, hcol⟩ := cw_seed_threshold_bounds b.degree ν 1 B hthreshold
  have hBX : B ≤ Real.exp X := cw_B_le_exp_scale ν B hν hB
  have hBXT : B ^ P.T ≤ Real.exp X := cw_B_pow_T_le_exp_scale b.degree ν B hν hB
  have hcols : (((P.R * P.M * (P.L + 1) ^ 2 : ℕ) : ℝ)) ≤ Real.exp (2 * X) :=
    cw_seed_columns_le_exp b.degree ν B hν hB hcol
  have hA : (P.T.factorial : ℝ) *
      Real.exp ((P.M : ℝ) * ((P.S : ℝ) + 2 * P.R + 1)) ≤
        Real.exp ((1 + 60 * (b.degree : ℝ)) * X) := by
    have hMSR := cw_budget_MSR b.degree ν B hν hB
    calc
      _ ≤ Real.exp X * Real.exp (60 * (b.degree : ℝ) * X) :=
        mul_le_mul (hfac.trans hBX) (Real.exp_le_exp.mpr hMSR)
          (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hF : (2 * (P.L : ℝ) * B) ^ P.T ≤ Real.exp (2 * X) := by
    rw [mul_pow]
    calc
      _ ≤ Real.exp X * Real.exp X :=
        mul_le_mul (hfreq.trans hBX) hBXT (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hV : Real.exp (4 * cwRootHouse b * (P.L : ℝ) * (P.S : ℝ)) ≤
      Real.exp ((8 * cwRootHouse b) * X) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (cw_budget_LS b.degree ν B hν hB)
      (show 0 ≤ 4 * cwRootHouse b by linarith [cwRootHouse_one_le b])
    dsimp only [P, X]
    nlinarith
  have hL : 1 ≤ P.L := by
    change 1 ≤ ν ^ 4
    exact one_le_pow₀ (by omega)
  have hraw := cwHalfJetAlgebraic_house_le b P p q J r k s c B
    (Real.exp (a_c * X)) hq (by linarith) hp hL hr hk hs
    (Real.exp_nonneg _) hcoeff hsupport
  apply hraw.trans
  calc
    _ ≤ Real.exp (2 * X) * Real.exp (a_c * X) *
        Real.exp ((1 + 60 * (b.degree : ℝ)) * X) * Real.exp (2 * X) *
        Real.exp ((8 * cwRootHouse b) * X) := by
      gcongr
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [cwHalfJetHouseConstant, X]
      ring

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwHalfJetHouseConstant_pos
#print axioms LambertDigits.Transcendence.LinearForms.cwHalfJetAlgebraic_house_le_exp
