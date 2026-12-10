import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.ParameterBounds

/-! # Quantitative sub-window entropy deficit

The isolated estimate required by Proposition is
`(nearBudget + (21/4)T + 1)/K ≤ C log log D / log D`, with one coefficient
chosen before `D`, the residue class, and the sample size. The proof keeps
the corner-count and word-length contributions separate.
-/

open Filter Real
open scoped Topology

namespace LambertDigits.Averages

/-- The actual bit budget is positive in the parameter range of Proposition.
-/
theorem subwindowBitBudget_pos {B D : ℕ} (hB : 2 ≤ B) (hD : 2 ≤ D)
    (hℓ : 1 ≤ subwindowLength B D) (hlog : 1 ≤ log (D : ℝ)) :
    0 < subwindowBitBudget B D := by
  have hb : 0 < logb 2 (B : ℝ) :=
    logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))
  exact lt_of_lt_of_le (by positivity) (subwindowBitBudget_ge hB hD hℓ hlog)

/-- The selected corner set is nonempty whenever the bit-budget lower bound
applies.
-/
theorem subwindowSize_pos {B D : ℕ} (hB : 2 ≤ B) (hD : 2 ≤ D)
    (hℓ : 1 ≤ subwindowLength B D) (hlog : 1 ≤ log (D : ℝ)) :
    0 < subwindowSize B D := by
  have h := subwindowBitBudget_pos hB hD hℓ hlog
  by_contra hn
  have hz : subwindowSize B D = 0 := by omega
  simp [subwindowBitBudget, hz] at h

/-- The near budget and the single constant bit have normalized cost
`O(log log D/log D)`.
-/
theorem subwindowNearBudget_add_one_div_le (A : ℕ) {Cvar M : ℝ}
    (hC : 0 ≤ Cvar) (hM : 0 ≤ M) {B D : ℕ} (hB : 2 ≤ B) (hD : 2 ≤ D)
    (hℓ : 1 ≤ subwindowLength B D) (hlog : 1 ≤ log (D : ℝ))
    (hloglog : 1 ≤ log (log (D : ℝ))) :
    (subwindowNearBudget A Cvar M D + 1) / subwindowBitBudget B D ≤
      (2 * (subwindowNearCoefficient A Cvar M + 1) / logb 2 B) *
        log (log D) / log D := by
  have hnear := subwindowNearBudget_le A hC hM hD hlog hloglog
  have hCp := subwindowNearCoefficient_pos (M := M) A hC
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hd3 : (1 : ℝ) ≤ (D : ℝ) ^ 3 := one_le_pow₀ hd
  have hb : 0 < logb 2 (B : ℝ) :=
    logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))
  have hk := subwindowBitBudget_pos hB hD hℓ hlog
  have hnum : subwindowNearBudget A Cvar M D + 1 ≤
      (subwindowNearCoefficient A Cvar M + 1) * (D : ℝ) ^ 3 * log (log D) := by
    nlinarith [mul_le_mul_of_nonneg_left hloglog (by positivity : 0 ≤ (D : ℝ) ^ 3)]
  refine (div_le_div_of_nonneg_right hnum hk.le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < (D : ℝ) ^ 3 * log D * logb 2 B / 2)
    (subwindowBitBudget_ge hB hD hℓ hlog)).trans_eq ?_
  field_simp

/-- The per-corner reconstruction loss has normalized cost `O(1/log D)`,
and hence also `O(log log D/log D)`.
-/
theorem subwindowCornerOverhead_div_le {B D : ℕ} (hB : 2 ≤ B) (hD : 2 ≤ D)
    (hBD : B ^ 2 ≤ D) (hlog : 1 ≤ log (D : ℝ))
    (hloglog : 1 ≤ log (log (D : ℝ))) :
    ((21 / 4 : ℝ) * subwindowSize B D) / subwindowBitBudget B D ≤
      ((21 / 2 : ℝ) * log 2) * log (log D) / log D := by
  have hℓ : 1 ≤ subwindowLength B D := (by omega : 1 ≤ 2).trans
    (le_subwindowLength hB hBD)
  have hT := subwindowSize_pos hB hD hℓ hlog
  have hT0 : (subwindowSize B D : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hb : 0 < log (B : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlen : 0 < (subwindowLength B D : ℝ) := by exact_mod_cast hℓ
  have heq : ((21 / 4 : ℝ) * subwindowSize B D) / subwindowBitBudget B D =
      ((21 / 4 : ℝ) * log 2) / ((subwindowLength B D : ℝ) * log B) := by
    dsimp only [subwindowBitBudget, logb]
    field_simp
  rw [heq]
  calc ((21 / 4 : ℝ) * log 2) / ((subwindowLength B D : ℝ) * log B)
      ≤ ((21 / 4 : ℝ) * log 2) / (log D / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (half_log_le_subwindowLength_log hB hBD)
    _ = ((21 / 2 : ℝ) * log 2) / log D := by ring
    _ ≤ ((21 / 2 : ℝ) * log 2) * log (log D) / log D := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [Sample.log_two_pos']

/-- Explicit coefficient of the final entropy deficit; it is fixed before
all growing parameters.
-/
noncomputable def subwindowDeficitCoefficient (B A : ℕ) (Cvar M : ℝ) : ℝ :=
  2 * (subwindowNearCoefficient A Cvar M + 1) / logb 2 B + (21 / 2 : ℝ) * log 2

/-- The deficit coefficient is strictly positive for every admissible base.
-/
theorem subwindowDeficitCoefficient_pos {B : ℕ} (hB : 2 ≤ B) (A : ℕ)
    {Cvar M : ℝ} (hC : 0 ≤ Cvar) : 0 < subwindowDeficitCoefficient B A Cvar M := by
  have h := subwindowNearCoefficient_pos (M := M) A hC
  have hb : 0 < logb 2 (B : ℝ) :=
    logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))
  unfold subwindowDeficitCoefficient
  positivity

/-- The exact normalized loss has the quantitative paper rate on an explicit
large-parameter range.
-/
theorem subwindow_entropy_deficit_le (A : ℕ) {Cvar M : ℝ} (hC : 0 ≤ Cvar)
    (hM : 0 ≤ M) {B D : ℕ} (hB : 2 ≤ B) (hD : 2 ≤ D) (hBD : B ^ 2 ≤ D)
    (hlog : 1 ≤ log (D : ℝ)) (hloglog : 1 ≤ log (log (D : ℝ))) :
    (subwindowNearBudget A Cvar M D + (21 / 4 : ℝ) * subwindowSize B D + 1) /
        subwindowBitBudget B D ≤
      subwindowDeficitCoefficient B A Cvar M * log (log D) / log D := by
  have hℓ : 1 ≤ subwindowLength B D := (by omega : 1 ≤ 2).trans
    (le_subwindowLength hB hBD)
  have hn := subwindowNearBudget_add_one_div_le A hC hM hB hD hℓ hlog hloglog
  have ht := subwindowCornerOverhead_div_le hB hD hBD hlog hloglog
  dsimp only [subwindowDeficitCoefficient]
  calc _ = (subwindowNearBudget A Cvar M D + 1) / subwindowBitBudget B D +
      ((21 / 4 : ℝ) * subwindowSize B D) / subwindowBitBudget B D := by ring
    _ ≤ _ := (add_le_add hn ht).trans_eq (by ring)

/-- Isolated quantitative rate with positive corner count and word length,
as required to finish Proposition and the averaging in Theorem.
The coefficient is chosen before `D`, `N`, and the residue class.
-/
theorem exists_subwindow_entropy_deficit_rate {B : ℕ} (hB : 2 ≤ B) (A : ℕ)
    {Cvar M : ℝ} (hC : 0 ≤ Cvar) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop,
      1 ≤ subwindowLength B D ∧ 0 < subwindowSize B D ∧
        (subwindowNearBudget A Cvar M D + (21 / 4 : ℝ) * subwindowSize B D + 1) /
            subwindowBitBudget B D ≤ C * log (log D) / log D := by
  refine ⟨subwindowDeficitCoefficient B A Cvar M,
    subwindowDeficitCoefficient_pos hB A hC, ?_⟩
  have hloglog := (tendsto_log_atTop.comp tendsto_log_natCast_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (B ^ 2),
    tendsto_log_natCast_atTop.eventually_ge_atTop 1, hloglog] with D hD hBD hlog hll
  have hℓ : 1 ≤ subwindowLength B D := (by omega : 1 ≤ 2).trans
    (le_subwindowLength hB hBD)
  exact ⟨hℓ, subwindowSize_pos hB hD hℓ hlog,
    subwindow_entropy_deficit_le A hC hM hB hD hBD hlog hll⟩

end LambertDigits.Averages
