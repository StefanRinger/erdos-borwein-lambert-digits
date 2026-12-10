import LambertDigits.Transcendence.LinearForms.AuxiliaryFunctionEntry
import LambertDigits.Transcendence.LinearForms.ParameterBudgets
import LambertDigits.Transcendence.LinearForms.IntegralBasisBound

/-! # Explicit absorption of fixed factors into the auxiliary-function height

The threshold B₀ may depend on ν. Consequently, no asymptotic limit
statements are needed. The full
`LambertDigits.Transcendence.LinearForms.feldmanAuxiliaryFunction` contract is closed at the end without an additional assumption.
-/

noncomputable section

open scoped NumberField Matrix

namespace LambertDigits.Transcendence.LinearForms

attribute [local instance] Matrix.seminormedAddCommGroup

open LambertDigits.Resonance.Geometry.Converse

/-- All factors independent of B are collected in a finite threshold. -/
def cwSeedHeightThreshold (d ν : ℕ) (Cb : ℝ) : ℝ :=
  let P := cwParameters d ν 2
  max 2 (max Cb (max (P.T.factorial : ℝ)
    (max ((2 * (P.L : ℝ)) ^ P.T)
      (2 * (ν : ℝ) * (P.M : ℝ) * ((P.L : ℝ) + 1) ^ 2))))

theorem cw_seed_threshold_bounds (d ν : ℕ) (Cb B : ℝ)
    (hB : cwSeedHeightThreshold d ν Cb ≤ B) :
    2 ≤ B ∧ Cb ≤ B ∧ ((cwParameters d ν B).T.factorial : ℝ) ≤ B ∧
      (2 * ((cwParameters d ν B).L : ℝ)) ^ (cwParameters d ν B).T ≤ B ∧
      2 * (ν : ℝ) * ((cwParameters d ν B).M : ℝ) *
        (((cwParameters d ν B).L : ℝ) + 1) ^ 2 ≤ B := by
  simpa only [cwSeedHeightThreshold, cwParameters, max_le_iff] using hB

theorem cw_scale_seven_nonneg (ν : ℕ) (B : ℝ) (hB : 2 ≤ B) :
    0 ≤ cwScale ν 7 B := by
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (by linarith [cw_weight_one_le hB])

/-- B itself costs at most one factor exp(X). -/
theorem cw_B_le_exp_scale (ν : ℕ) (B : ℝ) (hν : 2 ≤ ν) (hB : 2 ≤ B) :
    B ≤ Real.exp (cwScale ν 7 B) := by
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast (show 1 ≤ ν by omega)
  have hp : (1 : ℝ) ≤ (ν : ℝ) ^ 7 := one_le_pow₀ hνr
  have hW := cw_weight_one_le hB
  have hs := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ 1 + Real.log B)
  have hx : Real.log B ≤ cwScale ν 7 B := by
    unfold cwScale
    nlinarith
  calc
    B = Real.exp (Real.log B) := (Real.exp_log (by linarith)).symm
    _ ≤ _ := Real.exp_le_exp.mpr hx

/-- The entire variable natural-number power B^T also costs exp(X). -/
theorem cw_B_pow_T_le_exp_scale (d ν : ℕ) (B : ℝ)
    (hν : 2 ≤ ν) (hB : 2 ≤ B) :
    B ^ (cwParameters d ν B).T ≤ Real.exp (cwScale ν 7 B) := by
  calc
    B ^ (cwParameters d ν B).T =
        Real.exp (((cwParameters d ν B).T : ℝ) * Real.log B) := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith : 0 < B)]
    _ ≤ _ := Real.exp_le_exp.mpr (cw_budget_T_log d ν B hν hB)

/-- The real denominator of the initial matrix costs at most exp(15X). -/
theorem cw_seed_denominator_le_exp (d ν : ℕ) (B : ℝ) (q : ℕ)
    (hν : 2 ≤ ν) (hB : 2 ≤ B) (hqB : (q : ℝ) ≤ B) :
    (cwSeedDenominator (cwParameters d ν B) q : ℝ) ≤
      Real.exp (15 * cwScale ν 7 B) := by
  let P := cwParameters d ν B
  have hlpos : (0 : ℝ) < feldmanLcm P.R := by exact_mod_cast feldmanLcm_pos P.R
  have hLR : (feldmanLcm P.R : ℝ) ^ P.T ≤ Real.exp (14 * cwScale ν 7 B) := by
    calc
      _ = Real.exp ((P.T : ℝ) * Real.log (feldmanLcm P.R : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hlpos]
      _ ≤ _ := Real.exp_le_exp.mpr (cw_budget_log_denominator_lcm d ν B hν hB)
  have hq : (q : ℝ) ^ P.T ≤ Real.exp (cwScale ν 7 B) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg q) hqB _).trans (cw_B_pow_T_le_exp_scale d ν B hν hB)
  change ((feldmanLcm P.R ^ P.T * q ^ P.T : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ ≤ Real.exp (14 * cwScale ν 7 B) * Real.exp (cwScale ν 7 B) :=
      mul_le_mul hLR hq (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The growing column count costs two factors exp(X). -/
theorem cw_seed_columns_le_exp (d ν : ℕ) (B : ℝ)
    (hν : 2 ≤ ν) (hB : 2 ≤ B)
    (hfixed : 2 * (ν : ℝ) * ((cwParameters d ν B).M : ℝ) *
      (((cwParameters d ν B).L : ℝ) + 1) ^ 2 ≤ B) :
    (((cwParameters d ν B).R * (cwParameters d ν B).M *
      ((cwParameters d ν B).L + 1) ^ 2 : ℕ) : ℝ) ≤
        Real.exp (2 * cwScale ν 7 B) := by
  calc
    _ ≤ (2 * (ν : ℝ) * ((cwParameters d ν B).M : ℝ) *
      (((cwParameters d ν B).L : ℝ) + 1) ^ 2) * B := cw_budget_columns d ν B hν hB
    _ ≤ B * B := mul_le_mul_of_nonneg_right hfixed (by linarith)
    _ ≤ Real.exp (cwScale ν 7 B) * Real.exp (cwScale ν 7 B) :=
      mul_le_mul (cw_B_le_exp_scale ν B hν hB) (cw_B_le_exp_scale ν B hν hB)
        (by linarith) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The concrete house bound for entries after accounting for all factors. -/
theorem cw_seed_entry_le_exp (b : BakerPair) (ν : ℕ) (B Cb H : ℝ)
    (hν : 2 ≤ ν) (hB0 : cwSeedHeightThreshold b.degree ν Cb ≤ B)
    (hH : 0 ≤ H) (hu : NumberField.house b.u ≤ Real.exp H)
    (hv : NumberField.house b.v ≤ Real.exp H)
    (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (hheight : logarithmicHeight p q ≤ B)
    (row : CWSeedRows (cwParameters b.degree ν B))
    (col : CWSeedCols (cwParameters b.degree ν B)) :
    NumberField.house (cwSeedEntry b (cwParameters b.degree ν B) p q row col) ≤
      Real.exp ((18 + 60 * (b.degree : ℝ) + 4 * H) * cwScale ν 7 B) := by
  let P := cwParameters b.degree ν B
  let X := cwScale ν 7 B
  obtain ⟨hB, _hCb, hfact, hfixed, _hcols⟩ := cw_seed_threshold_bounds b.degree ν Cb B hB0
  have hp : |(p : ℝ)| ≤ B := (max_le_iff.mp (max_le_iff.mp hheight).1).1
  have hqB : (q : ℝ) ≤ B := (max_le_iff.mp (max_le_iff.mp hheight).1).2
  have hL : 1 ≤ P.L := by
    change 1 ≤ ν ^ 4
    exact one_le_pow₀ (by omega)
  have hden : (cwSeedDenominator P q : ℝ) ≤ Real.exp (15 * X) :=
    cw_seed_denominator_le_exp b.degree ν B q hν hB hqB
  have hf : (P.T.factorial : ℝ) ≤ Real.exp X :=
    hfact.trans (cw_B_le_exp_scale ν B hν hB)
  have hpoly : Real.exp ((P.M : ℝ) * ((P.S : ℝ) + 2 * (P.R : ℝ) + 1)) ≤
      Real.exp (60 * (b.degree : ℝ) * X) :=
    Real.exp_le_exp.mpr (cw_budget_MSR b.degree ν B hν hB)
  have hfreq : (2 * (P.L : ℝ) * B) ^ P.T ≤ Real.exp (2 * X) := by
    rw [mul_pow]
    calc
      _ ≤ Real.exp X * Real.exp X := mul_le_mul
        (hfixed.trans (cw_B_le_exp_scale ν B hν hB))
        (cw_B_pow_T_le_exp_scale b.degree ν B hν hB) (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have huv : Real.exp (2 * H * (P.L : ℝ) * (P.S : ℝ)) ≤ Real.exp (4 * H * X) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (cw_budget_LS b.degree ν B hν hB)
      (show 0 ≤ 2 * H by positivity)
    nlinarith
  apply (cwSeedEntry_house_le b P p q B H hq (by linarith) hp hL hH hu hv row col).trans
  calc
    _ ≤ Real.exp (15 * X) * Real.exp X * Real.exp (60 * (b.degree : ℝ) * X) *
        Real.exp (2 * X) * Real.exp (4 * H * X) := by
      apply mul_le_mul _ huv (by positivity) (by positivity)
      apply mul_le_mul _ hfreq (by positivity) (by positivity)
      apply mul_le_mul _ hpoly (by positivity) (by positivity)
      exact mul_le_mul hden hf (by positivity) (by positivity)
    _ = _ := by
      simp only [← Real.exp_add]
      congr 1
      ring

/-- Beyond B₀, the fixed integral-basis constant costs one further factor exp(X). -/
theorem cw_seed_coordinate_le_exp (b : BakerPair) (ν : ℕ) (B Cb H : ℝ)
    (hν : 2 ≤ ν) (hB0 : cwSeedHeightThreshold b.degree ν Cb ≤ B)
    (hCb : 1 ≤ Cb)
    (hb : ∀ (α : 𝓞 b.K) (i : b.K →+* ℂ),
      ‖(cwIntegralBasis b).repr α i‖ ≤ Cb * NumberField.house (α : b.K))
    (hH : 0 ≤ H) (hu : NumberField.house b.u ≤ Real.exp H)
    (hv : NumberField.house b.v ≤ Real.exp H)
    (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (hheight : logarithmicHeight p q ≤ B) :
    ‖cwSeedIntegerCoordinateMatrix b (cwParameters b.degree ν B) p q hq‖ ≤
      Real.exp ((19 + 60 * (b.degree : ℝ) + 4 * H) * cwScale ν 7 B) := by
  obtain ⟨hB, hCbB, _, _, _⟩ := cw_seed_threshold_bounds b.degree ν Cb B hB0
  have hc := cw_seed_coordinate_norm_le_of_house b Cb
    (Real.exp ((18 + 60 * (b.degree : ℝ) + 4 * H) * cwScale ν 7 B))
    (by linarith) (by positivity) hb (cwParameters b.degree ν B) p q hq
    (cw_seed_entry_le_exp b ν B Cb H hν hB0 hH hu hv p q hq hheight)
  apply hc.trans
  calc
    _ ≤ Real.exp (cwScale ν 7 B) *
        Real.exp ((18 + 60 * (b.degree : ℝ) + 4 * H) * cwScale ν 7 B) :=
      mul_le_mul_of_nonneg_right (hCbB.trans (cw_B_le_exp_scale ν B hν hB)) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The sixfold dimension reserve makes the Siegel quotient at most one. -/
theorem cw_seed_siegel_le_exp (b : BakerPair) (ν : ℕ) (B Cb H : ℝ)
    (hν : 384 * b.degree + 4 ≤ ν) (hB0 : cwSeedHeightThreshold b.degree ν Cb ≤ B)
    (hCb : 1 ≤ Cb)
    (hb : ∀ (α : 𝓞 b.K) (i : b.K →+* ℂ),
      ‖(cwIntegralBasis b).repr α i‖ ≤ Cb * NumberField.house (α : b.K))
    (hH : 0 ≤ H) (hu : NumberField.house b.u ≤ Real.exp H)
    (hv : NumberField.house b.v ≤ Real.exp H)
    (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (hheight : logarithmicHeight p q ≤ B) :
    cwSeedSiegelBound b (cwParameters b.degree ν B) p q hq ≤
      Real.exp ((21 + 60 * (b.degree : ℝ) + 4 * H) * cwScale ν 7 B) := by
  let P := cwParameters b.degree ν B
  let m : ℕ := b.degree * P.T ^ 2 * P.S
  let n : ℕ := P.R * P.M * (P.L + 1) ^ 2
  let A : ℝ := 19 + 60 * (b.degree : ℝ) + 4 * H
  let X := cwScale ν 7 B
  obtain ⟨hB, _, _, _, hfixed⟩ := cw_seed_threshold_bounds b.degree ν Cb B hB0
  have hν2 : 2 ≤ ν := by omega
  have hf := cw_parameter_facts b.degree ν B (Nat.succ_le_iff.mpr b.degree_pos) hν hB
  have hm : 0 < m := Nat.mul_pos
    (Nat.mul_pos b.degree_pos (pow_pos hf.T_pos 2)) hf.S_pos
  have hmargin := cw_dimension_margin b.degree ν B (by omega) hB
  change 6 * b.degree * P.T ^ 2 * P.S ≤ P.R * P.M * (P.L + 1) ^ 2 at hmargin
  have htwo : 2 * m ≤ n := by
    calc
      2 * m ≤ 6 * m := Nat.mul_le_mul_right m (by decide : 2 ≤ 6)
      _ = 6 * b.degree * P.T ^ 2 * P.S := by dsimp [m]; ring
      _ ≤ n := hmargin
  have hn : 1 ≤ n := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have htwor : (2 : ℝ) * m ≤ n := by exact_mod_cast htwo
  have hratio : (m : ℝ) / ((n : ℝ) - m) ≤ 1 :=
    (div_le_one (by linarith : (0 : ℝ) < (n : ℝ) - m)).mpr (by linarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hX : 0 ≤ X := cw_scale_seven_nonneg ν B hB
  have hcoord : ‖cwSeedIntegerCoordinateMatrix b P p q hq‖ ≤ Real.exp (A * X) :=
    cw_seed_coordinate_le_exp b ν B Cb H hν2 hB0 hCb hb hH hu hv p q hq hheight
  have hmax : max 1 ‖cwSeedIntegerCoordinateMatrix b P p q hq‖ ≤ Real.exp (A * X) :=
    max_le (Real.one_le_exp (mul_nonneg hA hX)) hcoord
  have hbase : 1 ≤ (n : ℝ) * max 1 ‖cwSeedIntegerCoordinateMatrix b P p q hq‖ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (le_max_left _ _)
  change ((n : ℝ) * max 1 ‖cwSeedIntegerCoordinateMatrix b P p q hq‖) ^
    ((m : ℝ) / ((n : ℝ) - m)) ≤ _
  calc
    _ ≤ (n : ℝ) * max 1 ‖cwSeedIntegerCoordinateMatrix b P p q hq‖ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase hratio
    _ ≤ Real.exp (2 * X) * Real.exp (A * X) := mul_le_mul
      (cw_seed_columns_le_exp b.degree ν B hν2 hB hfixed) hmax
      (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; dsimp [A, X]; congr 1; ring

/-- Closed global auxiliary-function contract with actual integer coefficients. -/
theorem feldman_auxiliary_function : feldmanAuxiliaryFunction := by
  intro b
  obtain ⟨Cb, hCb, hb⟩ := exists_integralBasis_coordinate_bound b
  let H : ℝ := max 1 (max (NumberField.house b.u) (NumberField.house b.v))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hHexp : H ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
  have hu : NumberField.house b.u ≤ Real.exp H :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hHexp
  have hv : NumberField.house b.v ≤ Real.exp H :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hHexp
  refine ⟨21 + 60 * (b.degree : ℝ) + 4 * H, by positivity,
    384 * b.degree + 4, by omega, ?_⟩
  intro ν hν
  refine ⟨cwSeedHeightThreshold b.degree ν Cb, ?_, ?_⟩
  · exact le_max_left _ _
  intro B hB0 p q hq hheight
  dsimp only
  have hB := (cw_seed_threshold_bounds b.degree ν Cb B hB0).1
  obtain ⟨c, hs, hn, hc, hj⟩ := cw_integer_auxiliary_for_parameters b ν B hν hB p q hq
  refine ⟨c, hs, hn, ?_, hj⟩
  intro t i j
  exact (hc t i j).trans
    (cw_seed_siegel_le_exp b ν B Cb H hν hB0 hCb hb hH hu hv p q hq hheight)

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cw_seed_threshold_bounds
#print axioms LambertDigits.Transcendence.LinearForms.cw_scale_seven_nonneg
#print axioms LambertDigits.Transcendence.LinearForms.cw_B_le_exp_scale
#print axioms LambertDigits.Transcendence.LinearForms.cw_B_pow_T_le_exp_scale
#print axioms LambertDigits.Transcendence.LinearForms.cw_seed_denominator_le_exp
#print axioms LambertDigits.Transcendence.LinearForms.cw_seed_columns_le_exp
#print axioms LambertDigits.Transcendence.LinearForms.cw_seed_entry_le_exp
#print axioms LambertDigits.Transcendence.LinearForms.cw_seed_coordinate_le_exp
#print axioms LambertDigits.Transcendence.LinearForms.cw_seed_siegel_le_exp
#print axioms LambertDigits.Transcendence.LinearForms.feldman_auxiliary_function
