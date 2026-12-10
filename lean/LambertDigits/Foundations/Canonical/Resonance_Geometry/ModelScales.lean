import LambertDigits.Foundations.Canonical.Resonance_Geometry.Limits
import LambertDigits.Foundations.Canonical.Resonance_Geometry.ModelTests

/-!
# Scale limits for the literal tuple tests and local atom bound

The site-count envelope, the arithmetic core remainder, and the active
Bernoulli atom all use the same N-scale.  L and the tuple degree are fixed.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Resonance.Geometry
open LambertDigits.Resonance.ZeroBlocks

/-- The extra `+1` needed for binomial tuple counts costs only a fixed
factor in the log-log window bound. -/
theorem literal_succ_window_coreError_tendsto_zero {B : ℕ} {η : ℝ}
    (hB : 2 ≤ B) (hη : 0 < η) (k m : ℕ) :
    Tendsto (fun N : ℕ => ((Parameter.window B η N : ℝ) + 1) ^ m * relativeCoreError k N)
      atTop (𝓝 0) := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hlog : 0 < Real.log (B : ℝ) := Real.log_pos hBr
  have hS : ∀ᶠ N : ℕ in atTop, ((Parameter.window B η N + 1 : ℕ) : ℝ) ≤
      (4 / (η * Real.log (B : ℝ)) + 2) * paperLogScale N := by
    filter_upwards [Parameter.window_bound hB hη,
      paperLogScale_tendsto_atTop.eventually_ge_atTop 1] with N hN hscale
    push_cast
    nlinarith
  have h := window_power_relativeCoreError_tendsto_zero
    (fun N => Parameter.window B η N + 1)
    (4 / (η * Real.log (B : ℝ)) + 2) (by positivity) k m hS
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- The actual common remainder of all the marked/unmarked tuple tests is
absorbed into the paper's r_N. -/
theorem tupleRemainder_le_relativeCoreError_eventually (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ f : Window, f.w = resonanceSmallCutoff N →
      f.tupleRemainder (N : ℝ) k ≤ relativeCoreError k N := by
  filter_upwards [core_count_error_absorbed (4 * k + 1)] with N hN
  intro f hw
  have h := add_le_add_left hN (8 * (k : ℝ) ^ 2 / (resonanceSmallCutoff N : ℝ))
  simpa only [Window.tupleRemainder, hw, relativeCoreError, resonanceSupportModulus,
    add_comm] using h

/-- Uniform tuple remainders vanish even after summing polynomially many
tests, for the actual cutoff and window. -/
theorem literal_tupleRemainder_tendsto_zero {B : ℕ} {η : ℝ}
    (hB : 2 ≤ B) (hη : 0 < η) (k m : ℕ) (f : ℕ → Window)
    (hw : ∀ N, (f N).w = resonanceSmallCutoff N)
    (hS : ∀ N, (f N).S = Parameter.window B η N) :
    Tendsto (fun N : ℕ => (((f N).S : ℝ) + 1) ^ m * (f N).tupleRemainder (N : ℝ) k)
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun N => by
    unfold Window.tupleRemainder
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
    positivity)) _ (literal_succ_window_coreError_tendsto_zero hB hη k m)
  filter_upwards [tupleRemainder_le_relativeCoreError_eventually k] with N hN
  rw [hS N]
  exact mul_le_mul_of_nonneg_left (hN (f N) (hw N)) (by positivity)

/-- The local atom estimate with a quarter-power height cap vanishes. -/
theorem quarter_atom_envelope_tendsto_zero {κ : ℝ} (hκ : 0 < κ) (C : ℝ) :
    Tendsto (fun x : ℝ => (C + x ^ (1 / 4 : ℝ)) * 6 / Real.sqrt (κ * x))
      atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (6 * C / Real.sqrt κ)
  have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
    (6 / Real.sqrt κ)
  have h := h1.add h2
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hκ0 : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  have hxhalf : x ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hquarter : x ^ (-(1 / 4 : ℝ)) = x ^ (1 / 4 : ℝ) / x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_sub hx]
    congr 1
    norm_num
  rw [hquarter, Real.rpow_neg hx.le, Real.sqrt_mul hκ.le, Real.sqrt_eq_rpow x]
  field_simp
  <;> ring

def localAtomEnvelope (κ C : ℝ) (N : ℕ) : ℝ :=
  (C + paperLogScale N ^ (1 / 4 : ℝ)) * 6 / Real.sqrt (κ * paperLogScale N)

theorem localAtomEnvelope_tendsto_zero {κ : ℝ} (hκ : 0 < κ) (C : ℝ) :
    Tendsto (localAtomEnvelope κ C) atTop (𝓝 0) :=
  (quarter_atom_envelope_tendsto_zero hκ C).comp paperLogScale_tendsto_atTop

theorem local_atom_envelope_tendsto_zero (C κ : ℝ) (hκ : 0 < κ) :
    Tendsto (fun N : ℕ => (C + paperLogScale N ^ (1 / 4 : ℝ)) * 6 /
      Real.sqrt (κ * paperLogScale N)) atTop (𝓝 0) :=
  localAtomEnvelope_tendsto_zero hκ C

theorem localAtomEnvelope_nonneg {κ C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hN : 0 ≤ paperLogScale N) :
    0 ≤ localAtomEnvelope κ C N := by
  unfold localAtomEnvelope
  positivity

#print axioms literal_succ_window_coreError_tendsto_zero
#print axioms tupleRemainder_le_relativeCoreError_eventually
#print axioms literal_tupleRemainder_tendsto_zero
#print axioms localAtomEnvelope_tendsto_zero

end LambertDigits.Resonance.Geometry
