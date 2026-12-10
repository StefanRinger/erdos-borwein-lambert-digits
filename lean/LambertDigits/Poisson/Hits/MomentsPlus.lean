import LambertDigits.Poisson.Hits.MomentsMinus

/-!
# The first moment weighted by the target for n + ω(n)

The unchanged source lists of the plus branch have the same incidence
and cell counts. The existing intensity lower bound for the actual
plus array supplies the constant target one. Totalizing small scales
changes neither weights nor the cell space.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

abbrev plusField (Y : ℝ) := minusField Y

def isPlusModel (Y : ℝ) (F : plusField Y) : Prop :=
  ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
    F = LambertDigits.Arithmetic.Model.PaperArray.kernelField Y (1 / 2) (goodClass Y) K

def plusModelFamily (Y : ℝ) : plusField Y :=
  if h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) then
    LambertDigits.Arithmetic.Model.PaperArray.kernelField Y (1 / 2) (goodClass Y) (Classical.choice h)
  else minusZeroField Y

theorem plus_model_family_eventually (h26 : LambertDigits.Arithmetic.Model.modelLemma26) :
    ∀ᶠ Y : ℝ in atTop, isPlusModel Y (plusModelFamily Y) := by
  obtain ⟨Y0, _, hY0⟩ := h26
  filter_upwards [eventually_ge_atTop Y0] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) :=
    ⟨fun s => Classical.choice (hY0 Y hY s)⟩
  refine ⟨Classical.choice h, ?_⟩
  simp only [plusModelFamily, dif_pos h]

/-- The actual average hit rate tends to one, uniformly over every
choice of model couplings. -/
theorem plus_intensity_tendsto {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, plusField Y)
    (hF : ∀ᶠ Y in l, isPlusModel Y (F Y)) :
    Tendsto (fun Y => (F Y).b) l (𝓝 1) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨Y0, _, hY0⟩ := LambertDigits.Arithmetic.Model.PaperArray.model_intensity_lower_value_threshold
      ((1 - a) / 2) (by linarith)
    filter_upwards [hF, (eventually_ge_atTop Y0).filter_mono hl] with Y hFY hY
    obtain ⟨K, hK⟩ := hFY
    rw [hK]
    have h := hY0 Y hY K
    linarith
  · intro b hb
    have hr := (tendsto_order.mp (minus_incidence_cell_ratio.mono_left hl)).2 b hb
    filter_upwards [hF, hr,
      (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
      (nu_tendsto.eventually_ge_atTop 1).filter_mono hl] with Y hFY hrY hlam hnu
    obtain ⟨K, hK⟩ := hFY
    rw [hK]
    have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y := by
      intro d hd hdD
      exact dvd_Q_of_le_D_sq hlam hnu hd
        (hdD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
          (by decide : (2 : ℕ) ≠ 0)))
    exact lt_of_le_of_lt (LambertDigits.Arithmetic.Model.PaperArray.kernel_field_intensity Y (1 / 2)
      (by norm_num) hdQ (goodClass Y) K) hrY

/-- Equation (3.51), normalized by the actual cell count.
No collision assumption is used for this first moment. -/
theorem plus_weighted_first_moment {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, plusField Y)
    (hF : ∀ᶠ Y in l, isPlusModel Y (F Y)) :
    Tendsto (fun Y =>
      ((F Y).fTarget (fun _ _ => 1) - (F Y).qTarget (fun _ _ => 1)) / J Y (1 / 2))
      l (𝓝 0) := by
  have h := (plus_intensity_tendsto hl F hF).sub_const 1
  simp only [sub_self] at h
  apply h.congr'
  filter_upwards [minus_cell_incidence_pos.filter_mono hl] with Y hY
  exact (unmarked_moment_error_eq (F Y) hY.1).symm

/-- The absolute value is controlled before any further averaging. -/
theorem plus_absolute_first_moment {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, plusField Y)
    (hF : ∀ᶠ Y in l, isPlusModel Y (F Y)) :
    Tendsto (fun Y =>
      |((F Y).fTarget (fun _ _ => 1) - (F Y).qTarget (fun _ _ => 1)) / J Y (1 / 2)|)
      l (𝓝 0) := by
  simpa only [abs_zero] using (plus_weighted_first_moment hl F hF).abs

#print axioms plus_model_family_eventually
#print axioms plus_weighted_first_moment
#print axioms plus_absolute_first_moment

end LambertDigits.Poisson.Hits
