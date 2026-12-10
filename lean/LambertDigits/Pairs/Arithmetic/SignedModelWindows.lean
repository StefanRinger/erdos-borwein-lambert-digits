import LambertDigits.Pairs.Arithmetic.SignedMeanInput
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceJointRestoration

/-! # The genuine joint counting model from its aggregate pair mean

The proofs are the existing common-field proofs, with their actual
aggregate arithmetic mean exposed before inserting a sufficient excess
condition. No statement about positive pointwise excesses is used.
-/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits LambertDigits.NumberFields.Galois
open scoped BigOperators Topology Classical
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois.PartiallyActiveField LambertDigits.NumberFields.Galois.PartiallyActiveUField
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the common-field
positive factorial excess follows from the genuine aggregate pair mean. -/
theorem positivePairExcessOfMeanLimit (r C R : ℕ)
    (hr : 0 < r) (hR : 0 < R) (hC : d.C ≤ (C : ℝ))
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hmean : Tendsto (fun Y => ∑ γ : Fin ((c ^ r) ^ R),
      d.collisionMean r R γ.val (1 / 2) Y) l
      (𝓝 (∑ γ : Fin ((c ^ r) ^ R), d.collisionConstant r R γ.val)))
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y (1 / 2) * ((c ^ r) ^ R)) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = field d r C R Y (1 / 2) (goodClass C Y) K)
    (q : ∀ Y, Fin (Q Y) → Fin (cellCount r C Y (1 / 2) * ((c ^ r) ^ R)) → ℝ)
    (hQ : Tendsto (fun Y => (F Y).qTarget (q Y) /
        LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2)) l
      (𝓝 (2 * ∑ γ : Fin ((c ^ r) ^ R), d.collisionConstant r R γ.val))) :
    Tendsto (fun Y => max 0 (((F Y).Ptwo - (F Y).qTarget (q Y)) /
      LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2))) l (𝓝 0) := by
  have hC0 : 0 < C := by
    have hh := d.one_le_C.trans hC
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hh)
  have hA := (PartiallyActiveClassField.pairFactor_tendsto C
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl).mono_left hl
  have he := (PartiallyActiveClassField.pairError_tendsto d C hC0
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl).mono_left hl
  have hu := (hA.mul hmean).add (he.const_mul (((c ^ r) ^ R : ℕ) : ℝ))
  have hlimit : Tendsto (fun Y => max 0
      (PartiallyActiveClassField.pairFactor C (1 / 2) Y *
        (∑ γ : Fin ((c ^ r) ^ R), d.collisionMean r R γ.val (1 / 2) Y) +
      ((c ^ r) ^ R : ℕ) * PartiallyActiveClassField.pairError d C (1 / 2) Y -
      (F Y).qTarget (q Y) / LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2))) l (𝓝 0) := by
    simpa only [mul_zero, add_zero, sub_self, max_self] using
      (tendsto_const_nhds (x := (0 : ℝ))).max (hu.sub hQ)
  apply squeeze_zero' (Eventually.of_forall (fun _ => le_max_left _ _)) _ hlimit
  filter_upwards [hmodel, (Ptwo_upper_eventually d r C R hr hC).filter_mono hl]
    with Y hF hY
  obtain ⟨K, hFK⟩ := hF
  apply max_le_max le_rfl
  rw [sub_div, hFK]
  exact sub_le_sub_right (hY K) _

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), every finite joint
model window follows from the same genuine aggregate pair mean. -/
theorem finiteWindowsOfMeanLimit {r : ℕ} (hr : 0 < r)
    (C R : ℕ) (hR : 0 < R) (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hmean : Tendsto (fun Y => ∑ γ : Fin ((c ^ r) ^ R),
      d.collisionMean r R γ.val (1 / 2) Y) l
      (𝓝 (∑ γ : Fin ((c ^ r) ^ R), d.collisionConstant r R γ.val)))
    (F : ∀ Y, ReadField (Fin (Q Y)) (cellCount r C Y (1 / 2) * ((c ^ r) ^ R)) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = field d r C R Y (1 / 2) (goodClass C Y) K)
    (W : ℕ) (hW : 0 < W) (θ : ℝ → Fin (W * ((c ^ r) ^ R)) → ℝ) :
    Tendsto (fun Y => LambertDigits.Poisson.Hits.windowErrorFamily (LambertDigits.Probability.Coupling.toCore (F Y))
      (fun _ => PartiallyActiveWindow.windows r C ((c ^ r) ^ R) W Y (1 / 2))
      (limitTarget d r C R Y (1 / 2)) (θ Y)) l (𝓝 0) := by
  have hη : (0 : ℝ) < 1 / 2 := by norm_num
  have hη1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hG := modulus_pos d r R
  have hdata := kernel_data_eventually d r C R hr hC (1 / 2) le_rfl hl F hmodel
  have hrates := WindowKernel.rates_of_budget d C (1 / 2) hη le_rfl hl F
    (hdata.mono fun _ h => h.2.2.2.2)
  have hfirst := first_moment d hr C R hC htC hη le_rfl hl F hmodel
  have hsecond := square_moment d hr C R hη hη1 hl F hmodel
  have hdifference : Tendsto (fun Y => ((F Y).fTarget (limitTarget d r C R Y (1 / 2)) -
      (F Y).qTarget (limitTarget d r C R Y (1 / 2))) /
        LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2)) l (𝓝 0) := by
    simpa only [sub_self, sub_div] using hfirst.sub hsecond
  have hpair := positivePairExcessOfMeanLimit d r C R hr hR hC hl hmean F hmodel
    (fun Y => limitTarget d r C R Y (1 / 2)) hsecond
  have hwidth := schema_eventually d r C R hr (1 / 2) W hW hl F hmodel
  apply LambertDigits.Poisson.Hits.window_error_tendsto_moments
    (I := fun Y => LambertDigits.Additive.Model.TameParameters.I C Y (1 / 2))
    (c := degree d C) (mStar := mStar)
    l (fun Y => LambertDigits.Probability.Coupling.toCore (F Y))
    (fun Y => arrayMultiplicity C Y (1 / 2) (goodClass C Y))
    ((t : ℝ) / r + 1) W ((1 / 2 : ℝ) / (((c ^ r) ^ R : ℕ) : ℝ))
    (1 / ((r : ℝ) * (((c ^ r) ^ R : ℕ) : ℝ)))
    (Nat.mul_pos hW hG) (by positivity) (by exact_mod_cast hW)
    (div_pos (by norm_num) (by exact_mod_cast hG))
    (fun Y _ => PartiallyActiveWindow.windows r C ((c ^ r) ^ R) W Y (1 / 2))
    (fun Y => limitTarget d r C R Y (1 / 2))
    (ActiveSourceModel.eta d.factors.P₀) θ
  · exact hdata.mono fun _ h => LambertDigits.Probability.Coupling.geometry_to_core h.1
  · filter_upwards [(LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C).filter_mono hl]
      with Y hm
    rw [PartiallyActiveClassField.physical_cellCount]
    exact Nat.mul_pos (Nat.mul_pos hr (LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hm)) hG
  · exact hdata.mono fun _ h => h.2.1
  · exact hdata.mono fun _ h => h.2.2.1
  · exact hdata.mono fun _ h => h.2.2.2.1
  · exact hwidth
  · exact Eventually.of_forall fun Y s a => (limitTarget_bounds d r C R Y (1 / 2) s a).1
  · exact Eventually.of_forall fun Y s a =>
      ((limitTarget_bounds d r C R Y (1 / 2) s a).2).trans (by linarith)
  · exact PartiallyActiveWindow.I_cell_ratio r C ((c ^ r) ^ R) hη hη1 hl
  · simpa only [LambertDigits.Probability.Coupling.to_core_Kbar] using
      (PartiallyActiveWindow.tendsto_div_cells (r := r) (C := C) (G := (c ^ r) ^ R) hrates.1)
  · simpa only [LambertDigits.Probability.Coupling.to_core_S2_star] using
      (PartiallyActiveWindow.tendsto_div_cells (r := r) (C := C) (G := (c ^ r) ^ R) hrates.2)
  · simpa only [LambertDigits.Probability.Coupling.to_core_Flambda, LambertDigits.Probability.Coupling.to_core_Qlambda] using
      (PartiallyActiveWindow.tendsto_div_cells (r := r) (C := C) (G := (c ^ r) ^ R) hdifference)
  · simpa only [LambertDigits.Probability.Coupling.to_core_P2, LambertDigits.Probability.Coupling.to_core_Qlambda] using
      (PartiallyActiveWindow.tendsto_max_div_cells hr hG hpair)

#print axioms finiteWindowsOfMeanLimit
end LambertDigits.Pairs.Arithmetic
