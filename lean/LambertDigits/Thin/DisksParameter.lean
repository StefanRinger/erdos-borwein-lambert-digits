import LambertDigits.Thin.Parameter

/-!
# Choosing the size of the slice window

Y is chosen first. All subsequent modulus and sample sizes remain free
here; in particular, no uniformity in M or T is assumed.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin

/-- The bound `I(Y)+2 ≤ 2Y` required first in Lemma.
-/
theorem sliceWindowLength_eventually_short {B : ℕ} (hB : 2 ≤ B)
    (q : ℕ) {eta : ℝ} (heta : 0 ≤ eta) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      (sliceWindowLength B q eta Y : ℝ) + 2 ≤ 2 * Y := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hlogb : 0 < Real.log (B : ℝ) := Real.log_pos hb
  have hlog := Real.isLittleO_log_id_atTop.def (show 0 < Real.log (B : ℝ) / 2 by positivity)
  have hevent : ∀ᶠ Y : ℝ in atTop,
      1 ≤ Y ∧ (sliceWindowLength B q eta Y : ℝ) + 2 ≤ 2 * Y := by
    filter_upwards [hlog, eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (sliceWindowConstant B q eta + 2)] with Y hYlog hY1 hYC
    have hY0 : 0 ≤ Y := by linarith
    simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (Real.log_nonneg hY1),
      abs_of_nonneg hY0] at hYlog
    have hlogY : Real.logb B Y ≤ Y / 2 := by
      rw [Real.logb]
      apply (div_le_iff₀ hlogb).mpr
      nlinarith
    have hI := sliceWindowLength_le_log hB q heta hY1
    exact ⟨hY1, by linarith⟩
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hevent
  refine ⟨max Y₀ 1, le_max_right _ _, ?_⟩
  intro Y hY
  exact (hY₀ Y ((le_max_left Y₀ 1).trans hY)).2

/-- The assumption p^v ≥ 32I makes the center m−i₀ admissible. -/
theorem slice_center_bounds {B q : ℕ} (hB : 2 ≤ B) {eta Y : ℝ}
    {m p v : ℕ} (hm : 0 < m) (hp : p.Prime) (hmv : m.factorization p = v)
    (hlarge : 32 * sliceWindowLength B q eta Y ≤ p ^ v) :
    sliceFirstIndex B q eta Y < sliceWindowLength B q eta Y ∧
    sliceWindowLength B q eta Y < p ^ v ∧ sliceFirstIndex B q eta Y ≤ m := by
  have hfirst := (sliceFirstIndex_spec hB q eta Y).1
  have hlen := (sliceWindowLength_spec hB q eta Y).1
  have hI : 1 ≤ sliceWindowLength B q eta Y := by omega
  have hpowm : p ^ v ≤ m := Nat.le_of_dvd hm
    ((hp.pow_dvd_iff_le_factorization hm.ne').mpr hmv.ge)
  exact ⟨hlen, by nlinarith, by nlinarith⟩

/-- Every positive position in the window lies below 3Y and hence below H. -/
theorem slice_window_position_bounds {B q : ℕ} (hB : 2 ≤ B) {eta Y : ℝ}
    {m i H : ℕ} (hmY : (m : ℝ) ≤ Y)
    (hshort : (sliceWindowLength B q eta Y : ℝ) + 2 ≤ 2 * Y)
    (hH : 3 * Y ≤ H) (hi : 1 ≤ i) (hiI : i ≤ sliceWindowLength B q eta Y) :
    1 ≤ m - sliceFirstIndex B q eta Y + i ∧
      (m - sliceFirstIndex B q eta Y + i : ℕ) ≤ H := by
  constructor
  · omega
  · have hni : (m - sliceFirstIndex B q eta Y + i : ℕ) ≤ m + i := by omega
    have hniR : ((m - sliceFirstIndex B q eta Y + i : ℕ) : ℝ) ≤ (m : ℝ) + i := by
      exact_mod_cast hni
    have hiR : (i : ℝ) ≤ sliceWindowLength B q eta Y := by exact_mod_cast hiI
    have hR : ((m - sliceFirstIndex B q eta Y + i : ℕ) : ℝ) ≤ H := by linarith
    exact_mod_cast hR

end LambertDigits.Thin
