import LambertDigits.Additive.ArcCharacters
import LambertDigits.Collision.KernelPoisson

/-! # Exact full and low kernels on all constant-prime arcs -/
noncomputable section
open Finset MeasureTheory LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
literal low-frequency kernel keeps both the residue condition and the
division by the constant prime value. -/
def arcResidueKernel (c : ℕ) (L : ℝ) (z : ℤ) : ℂ :=
  if (c : ℤ) ∣ z then kernel L ((z : ℝ)/(c : ℝ)) else 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
averaged full c-arc character integral is exactly integer orthogonality. -/
theorem arcCharacterFullIntegral {c : ℕ} (hc : 0 < c) (z : ℤ) :
    (∫ v, arcCharacterMean c z v ∂frequencyMass) = if z=0 then 1 else 0 := by
  simp_rw [arcCharacterMeanEq hc z]
  by_cases hd : (c : ℤ) ∣ z
  · simp only [if_pos hd]
    obtain ⟨k,hk⟩ := hd
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    have hcZ : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
    have harg : (z : ℝ)/(c : ℝ)=(k : ℝ) := by
      rw [hk]
      push_cast
      field_simp
    rw [harg,frequencyMass,integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le (by norm_num : (-1/2 : ℝ)≤1/2)]
    rw [integral_ePhase_integer_centered]
    simp only [hk,mul_eq_zero,hcZ,false_or]
  · have hz : z≠0 := by intro hz; exact hd (hz ▸ dvd_zero _)
    simp [hd,hz]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
cutoff c-arc average is exactly the residue-sensitive scaled kernel. -/
theorem arcCharacterLowIntegral {c : ℕ} (hc : 0 < c) {L : ℝ} (hL : 4≤L) (z : ℤ) :
    (∫ v, (eta (L*v) : ℂ)*arcCharacterMean c z v ∂frequencyMass) =
      arcResidueKernel c L z := by
  simp_rw [arcCharacterMeanEq hc z]
  by_cases hd : (c : ℤ) ∣ z
  · simp only [hd,if_true,arcResidueKernel]
    simpa only [frequencyMass,neg_div] using (kernel_eq_setIntegral hL ((z : ℝ)/(c : ℝ))).symm
  · simp [hd,arcResidueKernel]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
scaled residue kernel inherits every uniform norm envelope verbatim. -/
theorem arcResidueKernelNormLe (c : ℕ) (L M : ℝ) (hM : 0≤M)
    (hK : ∀ x : ℝ, ‖kernel L x‖≤M) (z : ℤ) : ‖arcResidueKernel c L z‖≤M := by
  unfold arcResidueKernel
  split_ifs
  · exact hK _
  · simpa using hM

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), finite
arithmetic zero counts admit the exact full c-arc representation. -/
theorem finiteCountArcFourier {ι : Type*} (S : Finset ι) (z : ι → ℤ)
    {c : ℕ} (hc : 0<c) :
    ((S.filter (fun i => z i=0)).card : ℂ) =
      ∫ v, ∑ i ∈ S, arcCharacterMean c (z i) v ∂frequencyMass := by
  rw [integral_finsetSum]
  · simp_rw [arcCharacterFullIntegral hc]
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  · intro i hi
    exact (arcCharacterMeanContinuous c (z i)).continuousOn.integrableOn_Icc

end LambertDigits.Additive
#print axioms LambertDigits.Additive.arcCharacterFullIntegral
#print axioms LambertDigits.Additive.arcCharacterLowIntegral
#print axioms LambertDigits.Additive.finiteCountArcFourier
