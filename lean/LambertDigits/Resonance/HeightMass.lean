import LambertDigits.MultiValue.Model.Exponential.FullCardMass

/-! # Local Poisson masses for a lattice cell -/

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.EntropyTransfer

/-- With one class, a vector event is the corresponding scalar event. -/
theorem oneClassMass {μ : Fin 1 → ℝ} (hm : 0 ≤ μ 0) (E : Set ℕ) :
    weightedEventMass (poissonProductWeight μ) {z | z 0 ∈ E} =
      poissonEventMass (μ 0) E := by
  have hall : ∀ i, 0 ≤ μ i := fun i => Fin.eq_zero i ▸ hm
  have he : {z : Fin 1 → ℕ | z 0 ∈ E} = {z | ∀ i, z i ∈ E} := by
    ext z
    exact ⟨fun h i => by rw [Fin.eq_zero i]; exact h, fun h => h 0⟩
  rw [he, poisson_product_rectangle_mass hall (fun _ => E)]
  simp

/-- A band inside the three cell widths contains a central interval of
Poisson indices. The size of a card is the negative of its height. -/
theorem heightBandMass :
    ∀ᶠ μ : ℝ in atTop, ∀ (t H b p x w : ℝ), 1 ≤ t → H ≤ Real.sqrt μ →
    b ≤ p + t * μ → p + t * μ < b + H →
    b - 2 * H ≤ x → x + w ≤ b + H → 2 * t ≤ w →
    w / (4 * t) * (fixedRadiusPoissonConstant 4 / Real.sqrt μ) ≤
      weightedEventMass (poissonProductWeight (fun _ : Fin 1 => μ))
        {z | x ≤ p + t * (z 0 : ℝ) ∧ p + t * (z 0 : ℝ) < x + w} := by
  filter_upwards [poissonWindowMass_lower_eventually 4 (by norm_num),
    eventually_ge_atTop (16 : ℝ)] with μ hmass hμ
  intro t H b p x w ht hH hlo hhi hx hw hwt
  have ht0 : 0 < t := by linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ0
  have hroot := Real.sqrt_nonneg μ
  have hmul : Real.sqrt μ ≤ Real.sqrt μ * t := le_mul_of_one_le_right hroot ht
  let y := (x - p + w/4) / t
  let l := w / (2*t)
  have hl : 1 ≤ l := (le_div_iff₀ (by positivity : 0 < 2*t)).mpr (by linarith)
  have hy : y * t = x - p + w/4 := div_mul_cancel₀ _ ht0.ne'
  have hlt : l * t = w/2 := by dsimp [l]; field_simp
  have hyl : μ - 4 * Real.sqrt μ ≤ y := by
    apply le_of_mul_le_mul_right _ ht0
    linarith
  have hyu : y + l ≤ μ + 4 * Real.sqrt μ := by
    apply le_of_mul_le_mul_right _ ht0
    linarith
  have hy0 : 0 ≤ y := le_trans (by nlinarith : 0 ≤ μ - 4 * Real.sqrt μ) hyl
  have hm := hmass y l hl hyl hyu
  rw [← poisson_real_interval_mass hy0] at hm
  have hl' : l / 2 = w / (4 * t) := by dsimp [l]; ring
  rw [hl'] at hm
  refine hm.trans ?_
  change _ ≤ weightedEventMass (poissonProductWeight (fun _ : Fin 1 => μ))
    {z | z 0 ∈ {n : ℕ | x ≤ p + t * (n : ℝ) ∧ p + t * (n : ℝ) < x + w}}
  rw [oneClassMass (μ := fun _ : Fin 1 => μ) hμ0]
  apply poissonEventMass_mono hμ0
  rintro n ⟨hn, hn'⟩
  have h1 := mul_le_mul_of_nonneg_right hn ht0.le
  have h2 := mul_lt_mul_of_pos_right hn' ht0
  change x ≤ p + t * (n : ℝ) ∧ p + t * (n : ℝ) < x + w
  constructor <;> linarith

#print axioms heightBandMass
end LambertDigits.Resonance.Lattice
