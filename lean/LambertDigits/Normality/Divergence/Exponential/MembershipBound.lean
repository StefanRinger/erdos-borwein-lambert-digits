import LambertDigits.Normality.Divergence.Exponential.MembershipScales

namespace LambertDigits.Normality.Divergence.Exponential
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
noncomputable section

namespace ActiveParameters
variable {a : ℕ} (d : MStarDataDiv a)

/-- Paper: lem:coverage (Lemma F.18), the literal membership radius
is supplied by the actual AP prime-count variance.
-/
theorem actual_memberOutBound_eventually {B : ℕ} (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y in atTop,
      ∀ s t : ℕ, t ≤ T d B Y → ∀ hN : 2 * Q d Y ≤ N d Y,
        (apSample (N d Y) (Q d Y) s (Q_pos d Y) hN).expectation (fun n =>
          if paperMembershipBad d (D d Y)
            (activePrimeWindow d.P₀ (w d Y) (z d Y))
            (vbar d Y) (L0 d Y) (n+t) then 1 else 0) ≤ memberOutBound d C Y := by
  obtain ⟨C, hC, hbound⟩ := paperMembershipBad_mass_eventually d hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, (L0_tendsto d).eventually_ge_atTop 1] with Y hb hL
  intro s t ht hN
  exact hb s t ht (L0 d Y) (by omega) hN

/-- Paper: par:orders, the true dilation remains below
the actual lower prime-window cutoff.
-/
theorem D_le_w_eventually : ∀ᶠ Y in atTop, D d Y ≤ w d Y := by
  have hD : ∀ᶠ Y : ℕ in atTop,
      (d.dilationNat Y : ℝ) ≤ d.activeScale (Y : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually d.eventually_activeDilation_le_scale
  filter_upwards [hD] with Y hDY
  have hA : 1 ≤ d.activeScale (Y : ℝ) :=
    le_trans (by norm_num) (d.activeScale_ge_two (Y : ℝ))
  have hp : d.activeScale (Y : ℝ) ≤ d.activeScale (Y : ℝ) ^ (12 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hA (by decide : 1 ≤ 12)
  exact Nat.le_floor (hDY.trans hp)

/-- Paper: par:orders, the actual AP sample contains
at least two periods eventually.
-/
theorem AP_size_eventually : ∀ᶠ Y in atTop, 2 * Q d Y ≤ N d Y :=
  d.eventually_two_modulusNat_le_sampleSize

end ActiveParameters

namespace ModelData
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

/-- Paper: par:orders, the actual model scale in the shared parameter API.
-/
theorem scale_eq_paper {B : ℕ} (h : C.PaperParameters B) (Y : ℕ) :
    C.scale Y = ActiveParameters.N d Y := C.scale_eq_actual h Y

/-- Paper: lem:model (Lemma F.6), the model has exactly the literal active prime window. -/
theorem primes_eq_paper {B : ℕ} (h : C.PaperParameters B) (Y : ℕ) :
    C.primes Y = activePrimeWindow d.P₀ (ActiveParameters.w d Y)
      (ActiveParameters.z d Y) := by
  unfold primes
  rw [h.w_eq, h.z_eq]
  rfl

end ModelData
end
end LambertDigits.Normality.Divergence.Exponential

#check LambertDigits.Normality.Divergence.Exponential.ActiveParameters.actual_memberOutBound_eventually
#print axioms LambertDigits.Normality.Divergence.Exponential.ActiveParameters.actual_memberOutBound_eventually
#check LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D_le_w_eventually
#print axioms LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D_le_w_eventually
#check LambertDigits.Normality.Divergence.Exponential.ActiveParameters.AP_size_eventually
#print axioms LambertDigits.Normality.Divergence.Exponential.ActiveParameters.AP_size_eventually
#check LambertDigits.Normality.Divergence.Exponential.ModelData.scale_eq_paper
#print axioms LambertDigits.Normality.Divergence.Exponential.ModelData.scale_eq_paper
#check LambertDigits.Normality.Divergence.Exponential.ModelData.primes_eq_paper
#print axioms LambertDigits.Normality.Divergence.Exponential.ModelData.primes_eq_paper
