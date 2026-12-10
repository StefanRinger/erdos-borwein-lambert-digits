import LambertDigits.Pairs.Arithmetic.CountingWindowGrid
import LambertDigits.Pairs.Arithmetic.CountingPhaseTransfer

/-! # Joint characteristic functions in each original time phase -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.NumberFields.Galois LambertDigits.NumberFields.Galois.PartiallyActiveUWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.NumberFields.Galois.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem centeredPhaseErrorLe (r C R H : ℕ) (hr : 0 < r) (hH : 0 < H)
    (θ : Fin ((2 * (r * H)) * ((c ^ r) ^ R)) → ℝ) (Y : ℝ) :
    WindowJensen.error (LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t) C Y H
      (centeredMarkedTest d r R H θ)
      (fun ψ => poissonVectorCF (centeredMarkedRates d r R H ψ.val) θ) ≤
      (r : ℝ) * sourceError d r C R Y (1 / 2) (2 * (r * H)) θ := by
  let e := fun s v => ‖fullWindowChar d r C R Y (1 / 2) s v θ -
    targetKernel d r C R Y (1 / 2) s v θ‖
  have he : WindowJensen.error (LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t) C Y H
      (centeredMarkedTest d r R H θ)
      (fun ψ => poissonVectorCF (centeredMarkedRates d r R H ψ.val) θ) =
      ∑ s, initialWeight Y s *
        ((∑ v ∈ WindowLattice.windows r hr (words Y (1 / 2))
          (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H ((c ^ r) ^ R), e s v) /
          (WindowLattice.windows r hr (words Y (1 / 2))
            (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H ((c ^ r) ^ R)).card) := by
    unfold WindowJensen.error
    apply sum_congr rfl
    intro s hs
    congr 1
    rw [WindowLattice.sum_windows r hr _ _ _ H ((c ^ r) ^ R) hH
        (PartiallyActiveUField.modulus_pos d r R),
      WindowLattice.windows_card r hr _ _ _ H ((c ^ r) ^ R) hH
        (PartiallyActiveUField.modulus_pos d r R), Nat.cast_mul]
    congr 1
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro x hx
    dsimp only [e]
    rw [centeredWindowCharFromPair d r C R H hr,
      WindowJensen.class_sum_eq_probe,
      centeredTargetFromPair d r C R H hr]
    rfl
  rw [he]
  unfold sourceError
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  rw [mul_left_comm (r : ℝ) (initialWeight Y s)]
  apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
  exact WindowLattice.mean_error_le r hr (words Y (1 / 2))
    (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H ((c ^ r) ^ R) hH
    (PartiallyActiveUField.modulus_pos d r R) (e s) (fun _ => norm_nonneg _)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
def centeredMarkedPhaseMean (r R H ψ : ℕ)
    (θ : Fin ((2 * (r * H)) * ((c ^ r) ^ R)) → ℝ) (Y : ℝ) : ℂ :=
  (LambertDigits.Binary.phasePeriod r t : ℂ) / (Y : ℂ) *
    ∑ m ∈ LambertDigits.Binary.phasePositions (LambertDigits.Binary.phasePeriod r t) ψ Y,
      centeredMarkedTest d r R H θ m

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The source-window limit gives the full joint characteristic function,
for every real direction, on the same arbitrary scale filter. -/
theorem centeredPhaseCharacteristicOfSource (r C R H : ℕ)
    (hr : 0 < r) (hH : 0 < H)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (θ : Fin ((2 * (r * H)) * ((c ^ r) ^ R)) → ℝ)
    (hsource : Tendsto (fun Y => sourceError d r C R Y (1 / 2)
      (2 * (r * H)) θ) l (𝓝 0))
    (ψ : Fin (LambertDigits.Binary.phasePeriod r t)) :
    Tendsto (centeredMarkedPhaseMean d r R H ψ.val θ) l
      (𝓝 (poissonVectorCF (centeredMarkedRates d r R H ψ.val) θ)) := by
  have hq := LambertDigits.Binary.phasePeriod_pos (r := r) d.one_le_t
  have he : Tendsto (fun Y => WindowJensen.error hq C Y H
      (centeredMarkedTest d r R H θ)
      (fun ψ => poissonVectorCF (centeredMarkedRates d r R H ψ.val) θ)) l (𝓝 0) := by
    apply squeeze_zero (fun Y => ?_)
      (fun Y => centeredPhaseErrorLe d r C R H hr hH θ Y)
      (by simpa only [mul_zero] using hsource.const_mul (r : ℝ))
    unfold WindowJensen.error
    exact sum_nonneg fun s hs => mul_nonneg (initial_weight_nonneg Y s)
      (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
  have hp := phaseScaleOfError hq C H (centeredMarkedTest d r R H θ)
    (fun m => (centeredMarkedTestNorm d r R H θ m).le)
    (fun ψ => poissonVectorCF (centeredMarkedRates d r R H ψ.val) θ) hl he ψ
  have hh := hp.const_mul (LambertDigits.Binary.phasePeriod r t : ℂ)
  rw [mul_div_cancel₀ _ (by exact_mod_cast hq.ne' :
    (LambertDigits.Binary.phasePeriod r t : ℂ) ≠ 0)] at hh
  apply hh.congr
  intro Y
  unfold centeredMarkedPhaseMean LambertDigits.Digits.Laws.scaleMean WindowJensen.phaseTest LambertDigits.Binary.phasePositions
  rw [sum_filter]
  ring

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem centeredPhaseCharacteristic (r R H : ℕ) (hr : 0 < r) (hR : 0 < R) (hH : 0 < H)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (d.paperExcess r R) l (𝓝 0))
    (ψ : Fin (LambertDigits.Binary.phasePeriod r t))
    (θ : Fin ((2 * (r * H)) * ((c ^ r) ^ R)) → ℝ) :
    Tendsto (centeredMarkedPhaseMean d r R H ψ.val θ) l
      (𝓝 (poissonVectorCF (centeredMarkedRates d r R H ψ.val) θ)) := by
  obtain ⟨C₀, hC₀⟩ := exists_nat_ge ((d.initialExponent : ℝ) + d.C)
  let C := max C₀ (2 * t)
  have hC : (d.initialExponent : ℝ) + d.C ≤ C :=
    hC₀.trans (by exact_mod_cast le_max_left C₀ (2 * t))
  apply centeredPhaseCharacteristicOfSource d r C R H hr hH hl θ _ ψ
  exact joint_windows_of_paperExcess d hr C R hR hC (le_max_right _ _) hl hex
    (2 * (r * H)) (by positivity) (fun _ => θ)

end LambertDigits.Pairs.Arithmetic
#print axioms LambertDigits.Pairs.Arithmetic.centeredPhaseCharacteristic
