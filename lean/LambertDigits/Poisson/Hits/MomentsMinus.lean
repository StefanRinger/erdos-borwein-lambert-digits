import LambertDigits.Arithmetic.Model.MinusCollisionBound

/-! # The first moment weighted by the target in the unmarked minus array

Proposition, equations (3.50) and (3.51). All targets equal
one. The existing central incidence lower bound and geometric upper
bound show that the actual first moment converges to the target
square sum fixed in advance.

The statements hold on every filter below `atTop`. The model need
only be constructed eventually; no nonexistent model coupling is
required at small scales. The minus model predicate is exact equality
with the existing array, not a probabilistic contract.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- The complete unmarked half-word cell space. -/
abbrev minusField (Y : ℝ) :=
  LambertDigits.Arithmetic.Model.ReadField (Fin (Q Y)) (J Y (1 / 2)) (k Y)

/-- Exact identification with the coupled minus array; all initial
classes and original weights are retained. -/
def isMinusModel (Y : ℝ) (F : minusField Y) : Prop :=
  ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
    F = LambertDigits.Arithmetic.Model.MinusArray.kernelField Y (1 / 2) (goodClass Y) K

/-- An empty substitute field solely to totalize small scales.
It retains the full cell count and the original initial weights. -/
def minusZeroField (Y : ℝ) : minusField Y where
  π := initialWeight Y
  admissible := fun _ _ => {∅}
  P := fun _ x => if x = (fun _ => ∅) then 1 else 0
  q := fun _ _ z => if z = ∅ then 1 else 0
  π_nonneg := initial_weight_nonneg Y
  π_sum := initial_weight_sum Y
  P_nonneg := by intro s x; split_ifs <;> norm_num
  P_sum := by intro s; simp
  pAdmissible := by
    intro s x hx i
    by_cases h : x = (fun _ => ∅)
    · rw [h]
      simp
    · simp [h] at hx
  q_nonneg := by intro s i z; split_ifs <;> norm_num
  q_sum := by intro s i; simp
  qAdmissible := by
    intro s i z hz
    simp only [mem_singleton] at hz
    simp [hz]
  P_ll_q := by
    intro s x hx i
    by_cases h : x = (fun _ => ∅)
    · rw [h]
      simp
    · simp [h] at hx

/-- The actual minus array at every scale where model couplings exist.
Outside this range, the empty minus field serves only for totality. -/
def minusModelFamily (Y : ℝ) : minusField Y :=
  if h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) then
    LambertDigits.Arithmetic.Model.MinusArray.kernelField Y (1 / 2) (goodClass Y) (Classical.choice h)
  else minusZeroField Y

/-- Lemma eventually constructs the unchanged model family.
This is the sole named assumption needed for its existence.
-/
theorem minus_model_family_eventually (h26 : LambertDigits.Arithmetic.Model.modelLemma26) :
    ∀ᶠ Y : ℝ in atTop, isMinusModel Y (minusModelFamily Y) := by
  obtain ⟨Y0, _, hY0⟩ := h26
  filter_upwards [eventually_ge_atTop Y0] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) :=
    ⟨fun s => Classical.choice (hY0 Y hY s)⟩
  refine ⟨Classical.choice h, ?_⟩
  simp only [minusModelFamily, dif_pos h]

/-- The ratio of incidence count to cell count tends to one. -/
theorem minus_incidence_cell_ratio :
    Tendsto (fun Y => (I Y (1 / 2) : ℝ) / J Y (1 / 2)) atTop (𝓝 1) := by
  apply normalization_tendsto.congr'
  filter_upwards [eventually_x0_lt_ell] with Y hY
  exact (LambertDigits.Arithmetic.Model.MinusArray.normalization_eq Y (1 / 2)
    (by norm_num) (by norm_num) hY).symm

/-- Eventually, the cell and incidence counts are positive. -/
theorem minus_cell_incidence_pos :
    ∀ᶠ Y : ℝ in atTop, 0 < J Y (1 / 2) ∧ 0 < I Y (1 / 2) := by
  filter_upwards [eventually_x0_lt_ell] with Y hY
  have hJ : 0 < J Y (1 / 2) := J_pos Y (by norm_num) (by norm_num) hY
  have hJI : J Y (1 / 2) ≤ I Y (1 / 2) := by
    unfold J I
    apply Nat.mul_le_mul_left
    unfold LPrime
    omega
  exact ⟨hJ, hJ.trans_le hJI⟩

/-- The actual average hit rate tends to one, uniformly over every
choice of model couplings. -/
theorem minus_intensity_tendsto {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y)) :
    Tendsto (fun Y => (F Y).b) l (𝓝 1) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨Y0, _, hY0⟩ := LambertDigits.Arithmetic.Model.MinusArray.model_intensity_lower_value_threshold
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
    exact lt_of_le_of_lt (LambertDigits.Arithmetic.Model.MinusArray.kernel_field_intensity Y (1 / 2)
      (by norm_num) hdQ (goodClass Y) K) hrY

/-- With constant target one, the weighted moment error is exactly
`b−1` once the cell count is positive. -/
theorem unmarked_moment_error_eq {S : Type} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S J k) (hJ : 0 < J) :
    (F.fTarget (fun _ _ => 1) - F.qTarget (fun _ _ => 1)) / J = F.b - 1 := by
  rw [sub_div, F.f_target_one_div, F.q_target_one]
  rw [div_self (by exact_mod_cast hJ.ne')]

/-- Equation (3.51), normalized by the actual cell count.
No collision assumption is used for this first moment. -/
theorem minus_weighted_first_moment {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y)) :
    Tendsto (fun Y =>
      ((F Y).fTarget (fun _ _ => 1) - (F Y).qTarget (fun _ _ => 1)) / J Y (1 / 2))
      l (𝓝 0) := by
  have h := (minus_intensity_tendsto hl F hF).sub_const 1
  simp only [sub_self] at h
  apply h.congr'
  filter_upwards [minus_cell_incidence_pos.filter_mono hl] with Y hY
  exact (unmarked_moment_error_eq (F Y) hY.1).symm

/-- The absolute value is controlled before any further averaging. -/
theorem minus_absolute_first_moment {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y)) :
    Tendsto (fun Y =>
      |((F Y).fTarget (fun _ _ => 1) - (F Y).qTarget (fun _ _ => 1)) / J Y (1 / 2)|)
      l (𝓝 0) := by
  simpa only [abs_zero] using (minus_weighted_first_moment hl F hF).abs

#print axioms minus_model_family_eventually
#print axioms minus_weighted_first_moment
#print axioms minus_absolute_first_moment

end LambertDigits.Poisson.Hits
