import LambertDigits.Foundations.Canonical.Pisot_Geometry.SequencesAssembly
import LambertDigits.Digits.Laws.ScalesNormality

/-!
# Normality cancels Fourier averages in every fixed phase

This is a type adapter from the canonical normality predicate to the
already proved finite periodic-weight averaging argument. In particular,
no implication from an arbitrary Cesaro limit to a progression limit is used.
Every base, positive period, offset and nonzero integral frequency is included.
-/

open Finset Filter
open scoped Topology ComplexConjugate

namespace LambertDigits.Binary
open LambertDigits.Digits.Laws

noncomputable section

/-- The Fourier characters have the required conjugate identity. -/
theorem phaseChar_mul_conj_eq (x y : ℝ) :
    phaseChar x * conj (phaseChar y) = phaseChar (x - y) := by
  simp only [phaseChar, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Full-orbit translated correlations, before restricting a phase. -/
theorem normal_translation_correlation {B : ℕ} (hB : 2 ≤ B)
    {x : ℝ} (hx : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x)
    {h : ℤ} (hh : h ≠ 0) (j k : ℕ) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ range N,
        phaseChar ((h : ℝ) * ((B : ℝ) ^ (n + j) * x)) *
          conj (phaseChar ((h : ℝ) * ((B : ℝ) ^ (n + k) * x)))) / (N : ℂ))
      atTop (𝓝 (if j = k then 1 else 0)) := by
  have heq (n : ℕ) :
      phaseChar ((h : ℝ) * ((B : ℝ) ^ (n + j) * x)) *
          conj (phaseChar ((h : ℝ) * ((B : ℝ) ^ (n + k) * x))) =
        phaseChar (((h * ((B : ℤ) ^ j - (B : ℤ) ^ k) : ℤ) : ℝ) *
          ((B : ℝ) ^ n * x)) := by
    rw [phaseChar_mul_conj_eq]
    congr 1
    push_cast
    rw [pow_add, pow_add]
    ring
  simp_rw [heq]
  by_cases hjk : j = k
  · subst k
    simp only [sub_self, mul_zero, Int.cast_zero, zero_mul, phaseChar_zero, if_true,
      sum_const, card_range, nsmul_eq_mul, mul_one]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (div_self (by exact_mod_cast (by omega : N ≠ 0))).symm
  · rw [if_neg hjk]
    apply normal_fourier_cesaro hB hx
    apply mul_ne_zero hh
    apply sub_ne_zero.mpr
    exact fun hpow => hjk ((pow_right_strictMono₀
      (by exact_mod_cast (by omega : 1 < B) : (1 : ℤ) < B)).injective hpow)

/-- The existing periodic-weight theorem applied to actual normal orbits. -/
theorem normal_fourier_periodic_weight {B : ℕ} (hB : 2 ≤ B)
    {x : ℝ} (hx : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x)
    {h : ℤ} (hh : h ≠ 0) {q : ℕ} (hq : 0 < q) (w : ℕ → ℂ)
    (hw : ∀ n, ‖w n‖ ≤ 1) (hperiod : ∀ n j, w (n + q * j) = w n) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, w n * phaseChar ((h : ℝ) * ((B : ℝ) ^ n * x))) / (N : ℂ))
      atTop (𝓝 0) := by
  apply LambertDigits.Averages.tendsto_periodic_weighted_mean_zero _ w
    (fun n => (norm_phaseChar _).le) hw q hperiod
  intro j k
  have hiff : q * j = q * k ↔ j = k :=
    ⟨mul_left_cancel₀ hq.ne', congrArg (fun n => q * n)⟩
  simpa only [hiff] using normal_translation_correlation hB hx hh (q * j) (q * k)

/-- The literal phase-restricted Fourier average, with the paper's q/Y
normalization and the full real dyadic interval (Y, 2Y]. -/
def phaseFourierScaleMean (B q ψ : ℕ) (x : ℝ) (k : ℤ) (Y : ℝ) : ℂ :=
  (q : ℂ) / (Y : ℂ) *
    ∑ m ∈ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m => m % q = ψ),
      phaseChar ((k : ℝ) * ((B : ℝ) ^ m * x))

/-- Exact finite identity before any limit or restriction of scales. -/
theorem phaseFourierScaleMean_eq (B q ψ : ℕ) (x : ℝ) (k : ℤ) (Y : ℝ) :
    phaseFourierScaleMean B q ψ x k Y =
      (q : ℂ) * scaleMean (fun m =>
        if m % q = ψ then phaseChar ((k : ℝ) * ((B : ℝ) ^ m * x)) else 0) Y := by
  unfold phaseFourierScaleMean scaleMean
  rw [sum_filter]
  ring

/-- Genuine Fourier cancellation on each fixed phase, for every integer base.
This conclusion holds at all real scales and therefore on any selected ones. -/
theorem normal_fourier_phase_scale {B : ℕ} (hB : 2 ≤ B)
    {x : ℝ} (hx : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x)
    {q : ℕ} (hq : 0 < q) (ψ : ℕ) {k : ℤ} (hk : k ≠ 0) :
    Tendsto (phaseFourierScaleMean B q ψ x k) atTop (𝓝 0) := by
  let w (n : ℕ) : ℂ := if n % q = ψ then 1 else 0
  have hw : ∀ n, ‖w n‖ ≤ 1 := by
    intro n
    dsimp [w]
    split_ifs <;> simp
  have hp : ∀ n j, w (n + q * j) = w n := by
    intro n j
    simp [w, Nat.add_mod]
  have hcesaro := normal_fourier_periodic_weight hB hx hk hq w hw hp
  have hbound : ∀ n,
      ‖w n * phaseChar ((k : ℝ) * ((B : ℝ) ^ n * x))‖ ≤ 1 := by
    intro n
    simpa only [norm_mul, norm_phaseChar, mul_one] using hw n
  have hscale := scaleMean_tendsto_of_cesaro hbound hcesaro
  have hmul := hscale.const_mul (q : ℂ)
  change Tendsto (fun Y : ℝ => phaseFourierScaleMean B q ψ x k Y) atTop (𝓝 0)
  simpa only [mul_zero, phaseFourierScaleMean_eq, w, ite_mul, one_mul, zero_mul]
    using hmul

/-- A nonzero phase coefficient on a logarithmically full set of scales
contradicts ordinary normality. Different phases are never averaged here. -/
theorem not_normal_of_phase_fourier_scale_limit {B : ℕ} (hB : 2 ≤ B)
    {x : ℝ} {q : ℕ} (hq : 0 < q) (ψ : ℕ) {k : ℤ} (hk : k ≠ 0)
    {𝒴 : Set ℝ} (h𝒴 : LogFullScaleSet 𝒴) {z : ℂ} (hz : z ≠ 0)
    (hlim : Tendsto (phaseFourierScaleMean B q ψ x k)
      (atTop ⊓ 𝓟 𝒴) (𝓝 z)) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  letI : NeBot (atTop ⊓ 𝓟 𝒴) := h𝒴.neBot
  intro hx
  have hzero := (normal_fourier_phase_scale hB hx hq ψ hk).mono_left
    (inf_le_left : atTop ⊓ 𝓟 𝒴 ≤ atTop)
  exact hz (tendsto_nhds_unique hlim hzero)

#print axioms phaseChar_mul_conj_eq
#print axioms normal_translation_correlation
#print axioms normal_fourier_periodic_weight
#print axioms normal_fourier_phase_scale
#print axioms not_normal_of_phase_fourier_scale_limit

set_option pp.proofs false in
#print normal_fourier_phase_scale

set_option pp.proofs false in
#print not_normal_of_phase_fourier_scale_limit

end
end LambertDigits.Binary
