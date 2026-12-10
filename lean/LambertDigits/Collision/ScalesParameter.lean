import LambertDigits.Arithmetic.Model.Parameter

/-!
# The dilation cutoff takes at most two values on the transfer window

The subsequent transfer needs
only variation less than one. We establish the explicit bound `1/2`
for the unrounded parameter; the stronger `o(1)` statement in the
paper is not assumed for this purpose.
-/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Collision

private theorem exp_sub_exp_le (a b : ℝ) :
    Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b))
    (Real.exp_pos b).le
  have he : Real.exp b * Real.exp (a - b) = Real.exp a := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at h
  nlinarith

/-- An elementary explicit modulus estimate for `z ↦ exp(sqrt(log z))`.
No derivative or asymptotic error contract is hidden here. -/
theorem exp_sqrt_log_oscillation {z w : ℝ} (hz : Real.exp 1 ≤ z)
    (hzw : z ≤ w) (hw : w ≤ z + 1 / 2) :
    Real.exp (Real.sqrt (Real.log w)) - Real.exp (Real.sqrt (Real.log z)) ≤ 1 / 2 := by
  have hz0 : 0 < z := (Real.exp_pos 1).trans_le hz
  have hw0 : 0 < w := hz0.trans_le hzw
  have hz1 : 1 ≤ Real.log z := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hz
  have hw1 : 1 ≤ Real.log w := hz1.trans (Real.log_le_log hz0 hzw)
  have hzge1 : 1 ≤ z := (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hz
  have hs : 1 ≤ Real.sqrt (Real.log z) := Real.one_le_sqrt.mpr hz1
  have ht : 1 ≤ Real.sqrt (Real.log w) := Real.one_le_sqrt.mpr hw1
  have hst : Real.sqrt (Real.log z) ≤ Real.sqrt (Real.log w) :=
    Real.sqrt_le_sqrt (Real.log_le_log hz0 hzw)
  have hsqz := Real.sq_sqrt (show 0 ≤ Real.log z by linarith)
  have hsqw := Real.sq_sqrt (show 0 ≤ Real.log w by linarith)
  have hlogdiff : Real.log w - Real.log z ≤ (w - z) / z := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hw0 hz0)
    rw [Real.log_div hw0.ne' hz0.ne'] at hh
    convert hh using 1; field_simp [hz0.ne']
  have hsqrtdiff :
      2 * (Real.sqrt (Real.log w) - Real.sqrt (Real.log z)) ≤
        Real.log w - Real.log z := by
    have h := mul_nonneg (sub_nonneg.mpr hst)
      (show 0 ≤ Real.sqrt (Real.log w) + Real.sqrt (Real.log z) - 2 by linarith)
    nlinarith
  have hsqrtbound : Real.sqrt (Real.log w) - Real.sqrt (Real.log z) ≤
      (w - z) / (2 * z) := by
    apply (le_div_iff₀ (show 0 < 2 * z by positivity)).mpr
    have h := (le_div_iff₀ hz0).mp (hsqrtdiff.trans hlogdiff)
    nlinarith
  have hew : Real.exp (Real.sqrt (Real.log w)) ≤ 2 * z := by
    calc
      _ ≤ Real.exp (Real.log w) :=
        Real.exp_le_exp.mpr (Real.sqrt_le_self_iff.mpr (Or.inr hw1))
      _ = w := Real.exp_log hw0
      _ ≤ 2 * z := by linarith
  calc
    _ ≤ Real.exp (Real.sqrt (Real.log w)) *
        (Real.sqrt (Real.log w) - Real.sqrt (Real.log z)) := exp_sub_exp_le _ _
    _ ≤ (2 * z) * ((w - z) / (2 * z)) :=
      mul_le_mul hew hsqrtbound (sub_nonneg.mpr hst) (by positivity)
    _ = w - z := by field_simp
    _ ≤ 1 / 2 := by linarith

/-- The exact logarithm identity: the power window shifts `λ` only by
`log c`, while the outer parameter `X` remains fixed. -/
theorem paperLambda_rpow {X c : ℝ} (hX : 1 < X) (hc : 0 < c) :
    LambertDigits.Arithmetic.Model.PaperParameter.lambda (X ^ c) =
      LambertDigits.Arithmetic.Model.PaperParameter.lambda X + Real.log c := by
  unfold LambertDigits.Arithmetic.Model.PaperParameter.lambda
  rw [Real.log_rpow (show 0 < X by linarith),
    Real.log_mul hc.ne' (Real.log_pos hX).ne']
  ring

private theorem paperLambda_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    LambertDigits.Arithmetic.Model.PaperParameter.lambda x ≤ LambertDigits.Arithmetic.Model.PaperParameter.lambda y :=
  Real.log_le_log (Real.log_pos hx) (Real.log_le_log (by linarith) hxy)

/-- On every sufficiently large transfer window, each integer `D(Y)` is
either `D(X^(3/5))` or its immediate successor. -/
theorem paperD_two_values :
    ∀ᶠ X : ℝ in atTop, ∃ D₀ : ℕ,
      ∀ Y ∈ Set.Ioc (X ^ (3 / 5 : ℝ)) (X ^ (9 / 10 : ℝ)),
        LambertDigits.Arithmetic.Model.PaperParameter.D Y = D₀ ∨ LambertDigits.Arithmetic.Model.PaperParameter.D Y = D₀ + 1 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop
      (Real.exp 1 - Real.log (3 / 5 : ℝ))] with X hX hlam
  let Z := X ^ (3 / 5 : ℝ)
  let T := X ^ (9 / 10 : ℝ)
  have hZ1 : 1 < Z := Real.one_lt_rpow hX (by norm_num)
  have hT1 : 1 < T := Real.one_lt_rpow hX (by norm_num)
  have hZlam : Real.exp 1 ≤ LambertDigits.Arithmetic.Model.PaperParameter.lambda Z := by
    dsimp only [Z]
    rw [paperLambda_rpow hX (by norm_num)]
    linarith
  have hgap : LambertDigits.Arithmetic.Model.PaperParameter.lambda T ≤
      LambertDigits.Arithmetic.Model.PaperParameter.lambda Z + 1 / 2 := by
    dsimp only [T, Z]
    rw [paperLambda_rpow hX (by norm_num), paperLambda_rpow hX (by norm_num)]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have heq : Real.log (9 / 10 : ℝ) - Real.log (3 / 5 : ℝ) = Real.log (3 / 2 : ℝ) := by
      rw [← Real.log_div (by norm_num : (9 / 10 : ℝ) ≠ 0) (by norm_num : (3 / 5 : ℝ) ≠ 0)]
      norm_num
    linarith
  refine ⟨LambertDigits.Arithmetic.Model.PaperParameter.D Z, ?_⟩
  intro Y hY
  have hZY : Z ≤ Y := hY.1.le
  have hYT : Y ≤ T := hY.2
  have hY1 : 1 < Y := hZ1.trans_le hZY
  have hlamZY := paperLambda_mono hZ1 hZY
  have hlamYT := paperLambda_mono hY1 hYT
  have hlamZ0 : 0 < LambertDigits.Arithmetic.Model.PaperParameter.lambda Z := (Real.exp_pos 1).trans_le hZlam
  have hnuZY : LambertDigits.Arithmetic.Model.PaperParameter.nu Z ≤ LambertDigits.Arithmetic.Model.PaperParameter.nu Y :=
    Real.log_le_log hlamZ0 hlamZY
  have hDZ : LambertDigits.Arithmetic.Model.PaperParameter.D Z ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y :=
    Nat.floor_mono (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hnuZY))
  have hosc := exp_sqrt_log_oscillation hZlam hlamZY (hlamYT.trans hgap)
  have hfY : (LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) ≤
      Real.exp (Real.sqrt (LambertDigits.Arithmetic.Model.PaperParameter.nu Y)) :=
    Nat.floor_le (Real.exp_pos _).le
  have hfZ : Real.exp (Real.sqrt (LambertDigits.Arithmetic.Model.PaperParameter.nu Z)) <
      (LambertDigits.Arithmetic.Model.PaperParameter.D Z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlt : (LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) <
      (LambertDigits.Arithmetic.Model.PaperParameter.D Z : ℝ) + 2 := by
    change Real.exp (Real.sqrt (LambertDigits.Arithmetic.Model.PaperParameter.nu Y)) -
      Real.exp (Real.sqrt (LambertDigits.Arithmetic.Model.PaperParameter.nu Z)) ≤ 1 / 2 at hosc
    linarith
  have hltNat : LambertDigits.Arithmetic.Model.PaperParameter.D Y < LambertDigits.Arithmetic.Model.PaperParameter.D Z + 2 := by
    exact_mod_cast hlt
  omega

end LambertDigits.Collision
