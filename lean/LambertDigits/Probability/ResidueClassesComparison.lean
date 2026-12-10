import LambertDigits.Probability.ResidueClassesInterval

/-! Explicit comparison of actual residue-class averages with rescaled interval averages. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem residue_classes_sum_prefix (a : ℕ → E) (q : ℕ) (r : Fin q)
    {u : ℝ} (hu : (q : ℝ) ≤ u) :
    residueClassesSum a q r u =
      scalesPrefix (residueClassesSequence a q r) ((2 * u - r.val) / q) -
        scalesPrefix (residueClassesSequence a q r) ((u - r.val) / q) := by
  rw [residue_classes_sum_reindexed a q r hu]
  symm
  apply scales_prefix_difference
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (residue_classes_modulus_pos q r)
  gcongr
  linarith

/-- Shifting the fixed residue changes at most two short boundary pieces. -/
theorem residue_classes_sum_norm_comparison (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    (q : ℕ) (r : Fin q) {u : ℝ} (hu : (q : ℝ) ≤ u) :
    ‖residueClassesSum a q r u - scalesSum (residueClassesSequence a q r) (u / q)‖ ≤ 4 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (residue_classes_modulus_pos q r)
  have hr : (r.val : ℝ) < q := by exact_mod_cast r.isLt
  have hr0 : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
  have ha' : ∀ k, ‖residueClassesSequence a q r k‖ ≤ 1 := fun k => ha (q * k + r.val)
  have hl : 0 ≤ (u - r.val) / q := div_nonneg (by linarith) hq.le
  have hh : 0 ≤ (2 * u - r.val) / q := div_nonneg (by linarith) hq.le
  have hlow : (u - r.val) / (q : ℝ) ≤ u / q := by gcongr; linarith
  have hhigh : (2 * u - r.val) / (q : ℝ) ≤ 2 * (u / q) := by
    rw [← mul_div_assoc]
    gcongr
    linarith
  have h1 := scales_prefix_norm_difference (residueClassesSequence a q r) ha' hl hlow
  have h2 := scales_prefix_norm_difference (residueClassesSequence a q r) ha' hh hhigh
  have he1 : u / (q : ℝ) - (u - r.val) / q = r.val / q := by ring
  have he2 : 2 * (u / (q : ℝ)) - (2 * u - r.val) / q = r.val / q := by ring
  have hfrac : (r.val : ℝ) / q ≤ 1 := (div_le_one hq).mpr hr.le
  rw [he1] at h1
  rw [he2] at h2
  have he : residueClassesSum a q r u - scalesSum (residueClassesSequence a q r) (u / q) =
      (scalesPrefix (residueClassesSequence a q r) (u / q) -
        scalesPrefix (residueClassesSequence a q r) ((u - r.val) / q)) -
      (scalesPrefix (residueClassesSequence a q r) (2 * (u / q)) -
        scalesPrefix (residueClassesSequence a q r) ((2 * u - r.val) / q)) := by
    rw [residue_classes_sum_prefix a q r hu, scalesSum]
    abel
  rw [he]
  have hn := norm_sub_le
    (scalesPrefix (residueClassesSequence a q r) (u / q) -
      scalesPrefix (residueClassesSequence a q r) ((u - r.val) / q))
    (scalesPrefix (residueClassesSequence a q r) (2 * (u / q)) -
      scalesPrefix (residueClassesSequence a q r) ((2 * u - r.val) / q))
  linarith

/-- Actual cardinality normalization and length normalization differ by at
most 5q/u. The constant is independent of the modulus and residue class. -/
theorem residue_classes_mean_norm_comparison (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    (q : ℕ) (r : Fin q) {u : ℝ} (hu : 2 * (q : ℝ) ≤ u) :
    ‖residueClassesMean a q r u - scalesMean (residueClassesSequence a q r) (u / q)‖ ≤
      5 * (q : ℝ) / u := by
  let c : ℝ := (residueClassesInterval q r u).card
  let x : ℝ := u / q
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (residue_classes_modulus_pos q r)
  have hu0 : 0 < u := by linarith
  have hqu : (q : ℝ) ≤ u := by linarith
  have hc : 0 < c := Nat.cast_pos.mpr (residue_classes_interval_card_pos q r hu)
  have hx : 0 < x := div_pos hu0 hq
  have hcount : |c - x| ≤ 1 := residue_classes_interval_card_error q r hqu
  have hS : ‖residueClassesSum a q r u‖ ≤ c := residue_classes_sum_norm a ha q r u
  have hT : ‖residueClassesSum a q r u - scalesSum (residueClassesSequence a q r) x‖ ≤ 4 :=
    residue_classes_sum_norm_comparison a ha q r hqu
  have hinv : |c⁻¹ - x⁻¹| * c ≤ 1 / x := by
    have he : c⁻¹ - x⁻¹ = (x - c) / (c * x) := by field_simp
    have hcx : |x - c| ≤ 1 := by rwa [abs_sub_comm]
    rw [he, abs_div, abs_mul, abs_of_pos hc, abs_of_pos hx]
    calc
      _ = |x - c| / x := by field_simp
      _ ≤ 1 / x := div_le_div_of_nonneg_right hcx hx.le
  have he : residueClassesMean a q r u - scalesMean (residueClassesSequence a q r) x =
      (c⁻¹ - x⁻¹) • residueClassesSum a q r u +
        x⁻¹ • (residueClassesSum a q r u - scalesSum (residueClassesSequence a q r) x) := by
    simp only [residueClassesMean, scalesMean, smul_sub, sub_smul, c]
    abel
  change ‖residueClassesMean a q r u - scalesMean (residueClassesSequence a q r) x‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖(c⁻¹ - x⁻¹) • residueClassesSum a q r u‖ +
        ‖x⁻¹ • (residueClassesSum a q r u - scalesSum (residueClassesSequence a q r) x)‖ :=
      norm_add_le _ _
    _ = |c⁻¹ - x⁻¹| * ‖residueClassesSum a q r u‖ +
        x⁻¹ * ‖residueClassesSum a q r u - scalesSum (residueClassesSequence a q r) x‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx]
    _ ≤ |c⁻¹ - x⁻¹| * c + x⁻¹ * 4 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hS (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hx.le))
    _ ≤ 1 / x + x⁻¹ * 4 := add_le_add hinv le_rfl
    _ = 5 * (q : ℝ) / u := by dsimp [x]; field_simp; ring

/-- The finite residue-class comparison for every dilation chosen close in advance. -/
theorem residue_classes_mean_near_dilation (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1)
    (q : ℕ) (r : Fin q) {u D d eta : ℝ}
    (hu : 2 * (q : ℝ) ≤ u) (hD : 0 < D) (heta0 : 0 ≤ eta)
    (heta : eta ≤ 1 / 2) (hdD : d ≤ D) (hnahe : (1 - eta) * D ≤ d) :
    ‖residueClassesMean a q r (D * u / d) - residueClassesMean a q r u‖ ≤
      10 * eta + 12 * (q : ℝ) / u := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (residue_classes_modulus_pos q r)
  have hu0 : 0 < u := by linarith
  have hd : 0 < d := by nlinarith
  have hvu : u ≤ D * u / d := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [mul_le_mul_of_nonneg_right hdD hu0.le]
  have ha' : ∀ k, ‖residueClassesSequence a q r k‖ ≤ 1 := fun k => ha (q * k + r.val)
  have huq : 1 ≤ u / (q : ℝ) := (le_div_iff₀ hq).mpr (by linarith)
  have hm := scales_mean_near_dilation (residueClassesSequence a q r) ha' huq
    hD heta0 heta hdD hnahe
  have he : D * (u / (q : ℝ)) / d = (D * u / d) / q := by ring
  rw [he] at hm
  have hv := residue_classes_mean_norm_comparison a ha q r (hu.trans hvu)
  have hu' := residue_classes_mean_norm_comparison a ha q r hu
  have htri := dist_triangle (residueClassesMean a q r (D * u / d))
    (scalesMean (residueClassesSequence a q r) ((D * u / d) / q))
    (residueClassesMean a q r u)
  have htri' := dist_triangle (scalesMean (residueClassesSequence a q r) ((D * u / d) / q))
    (scalesMean (residueClassesSequence a q r) (u / q)) (residueClassesMean a q r u)
  simp only [dist_eq_norm] at htri htri'
  rw [norm_sub_rev (scalesMean (residueClassesSequence a q r) (u / q))
    (residueClassesMean a q r u)] at htri'
  have hden : 5 * (q : ℝ) / (D * u / d) ≤ 5 * (q : ℝ) / u :=
    div_le_div_of_nonneg_left (by positivity) hu0 hvu
  have hs : 2 / (u / (q : ℝ)) = 2 * (q : ℝ) / u := by field_simp
  rw [hs] at hm
  have hs' : 5 * (q : ℝ) / u + (10 * eta + 2 * (q : ℝ) / u) +
      5 * (q : ℝ) / u = 10 * eta + 12 * (q : ℝ) / u := by ring
  linarith

#print axioms residue_classes_mean_norm_comparison
#print axioms residue_classes_mean_near_dilation
end LambertDigits.Probability
