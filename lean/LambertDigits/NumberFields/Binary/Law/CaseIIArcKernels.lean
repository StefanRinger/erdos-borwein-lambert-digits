import LambertDigits.NumberFields.Binary.Law.CaseIIArcs
import LambertDigits.Collision.KernelLattice

/-! # The two low arcs as unsigned and signed doubled-width kernels

The identity is exact for every integer defect. No congruence condition
is discarded: the half-integer phase selects its even parity.
-/
noncomputable section
open Finset LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Law

/-- Case II: the half-arc normalization and kernel
rescaling give one unsigned and one signed kernel of width `2 * L`.
-/
theorem caseIIArcResidueKernel_eq {L : ℝ} (hL : 0 < L) (z : ℤ) :
    LambertDigits.Additive.arcResidueKernel 2 L z =
      kernel (2 * L) (z : ℝ) +
        ePhase ((z : ℝ) / 2) * kernel (2 * L) (z : ℝ) := by
  have hphase : 1 + ePhase ((z : ℝ) / 2) =
      if (2 : ℤ) ∣ z then (2 : ℂ) else 0 := by
    simpa [Fin.sum_univ_two] using
      LambertDigits.Additive.rationalArcCharacterSum (c := 2) (by decide) z
  have hscale : kernel L ((z : ℝ) / 2) = 2 * kernel (2 * L) (z : ℝ) := by
    have h := kernel_rescale hL (show (0 : ℝ) < 1 / 2 by norm_num) (z : ℝ)
    norm_num at h
    convert h using 1 <;> congr 1 <;> ring
  unfold LambertDigits.Additive.arcResidueKernel
  norm_num only [Nat.cast_ofNat]
  by_cases hz : (2 : ℤ) ∣ z
  · rw [if_pos hz] at hphase ⊢
    rw [hscale]
    calc
      _ = (1 + ePhase ((z : ℝ) / 2)) * kernel (2 * L) (z : ℝ) := by rw [hphase]
      _ = _ := by ring
  · rw [if_neg hz] at hphase ⊢
    calc
      _ = (1 + ePhase ((z : ℝ) / 2)) * kernel (2 * L) (z : ℝ) := by rw [hphase, zero_mul]
      _ = _ := by ring

variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The literal original marked-pair low sum with doubled kernel width. -/
def caseIIUnsignedLowContribution (R γ : ℕ) (X u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ b ∈ Icc 1 (H X),
    ∑ n ∈ originalMarkedSources d 1 R γ b u,
      kernel (2 * L₀ X) (originalPairDefect d 1 n b : ℝ)

/-- The same original pair set, weighted by its actual half-frequency phase. -/
def caseIISignedLowContribution (R γ : ℕ) (X u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ b ∈ Icc 1 (H X),
    ∑ n ∈ originalMarkedSources d 1 R γ b u,
      ePhase ((originalPairDefect d 1 n b : ℝ) / 2) *
        kernel (2 * L₀ X) (originalPairDefect d 1 n b : ℝ)

/-- Case II: the two low arcs have exactly the
sum of these two actual marked-pair contributions.
-/
theorem caseIIArcLowContribution_eq_unsigned_add_signed (R γ : ℕ)
    {X : ℝ} (hL : 0 < L₀ X) (u : ℝ) :
    caseIIArcLowContribution d R γ X u =
      caseIIUnsignedLowContribution d R γ X u +
        caseIISignedLowContribution d R γ X u := by
  unfold caseIIArcLowContribution caseIIUnsignedLowContribution caseIISignedLowContribution
  simp_rw [caseIIArcResidueKernel_eq hL, sum_add_distrib, mul_add]

#print axioms caseIIArcResidueKernel_eq
#print axioms caseIIArcLowContribution_eq_unsigned_add_signed
end LambertDigits.NumberFields.Binary.Law
