import LambertDigits.Foundations.Analytic.PoissonMaximumAtom
import LambertDigits.Foundations.Analytic.MergedReferenceAtoms
import LambertDigits.NumberFields.Galois.ResonanceEmptyRates
import LambertDigits.Probability.Coupling.Data
import LambertDigits.Probability.Antipinning

/-! the literal finite merged antipinning bound.
The actual conditional square sum is (LambertDigits.Probability.Coupling.toCore field)..
The literal eta_0 is the attained Poisson maximum, and h_* is ceil(r/t).
Provenance: field geometry and finite antipinning are reused unchanged;
only division by the literal I and the floor(m1)<=m1 adapter are new.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology

namespace LambertDigits.Foundations.Analytic
open LambertDigits.NumberFields.Galois LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
variable {c t : ℕ} (d : PartiallyActiveData c t)
include d

/-- Paper: eq:arith-merged-antipin (Equation B.48), the exact positive
number h_*=ceil(r/t) of possible read values. -/
theorem mergedReadMultiplicityPos {r : ℕ} (hr : 0 < r) :
    (0 : ℝ) < (Nat.ceil ((r : ℝ) / t) : ℝ) := by
  have ht : 0 < t := by have := d.one_le_t; omega
  exact_mod_cast (Nat.ceil_pos.mpr
    (div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr ht)))

/-- The literal merged event atom h_* eta_0 of B.48. -/
def mergedPoissonMaximumCap (r : ℕ) (Y : ℝ) : ℝ :=
  (Nat.ceil ((r : ℝ) / t) : ℝ) *
    poissonMaximumAtom (ActiveSourceModel.mean d.factors.P₀ Y)

/-- The exact printed right side in the corresponding statement, with the original field budget,
the literal incidence count, and the actual maximum Poisson atom.
-/
def mergedMaximumAntipinningMajorant (r C : ℕ) (Y η : ℝ)
    (F : ReadField (Fin (Q Y)) (LambertDigits.Additive.Model.TameParameters.J C Y η) (k C Y)) : ℝ :=
  Real.sqrt (mergedPoissonMaximumCap d r Y) +
    3 * m1 Y * F.Kbar /
      ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) *
        Real.log (1 / mergedPoissonMaximumCap d r Y))

/-- Paper: eq:arith-merged-antipin (Equation B.48), the literal merged
event maximum is positive even at means below the eventual threshold. -/
theorem mergedPoissonMaximumCapPos {r : ℕ} (hr : 0 < r) (Y : ℝ) :
    0 < mergedPoissonMaximumCap d r Y :=
  mul_pos (mergedReadMultiplicityPos d hr)
    (poissonMaximumAtomPos (ActiveSourceModel.mean_nonneg _ _))

/-- Paper: eq:arith-merged-antipin (Equation B.48), the actual whole-event
maximum is bounded by the separate practical atom majorant. -/
theorem mergedPoissonMaximumCapLePractical (r : ℕ) {Y : ℝ}
    (hμ : 2 ≤ ActiveSourceModel.mean d.factors.P₀ Y) :
    mergedPoissonMaximumCap d r Y ≤
      (Nat.ceil ((r : ℝ) / t) : ℝ) * ActiveSourceModel.eta d.factors.P₀ Y :=
  mul_le_mul_of_nonneg_left (poissonMaximumAtomLePracticalCap hμ) (Nat.cast_nonneg _)

/-- Paper: eq:arith-merged-antipin (Equation B.48), the literal merged
event atom tends to zero on the unchanged real source. -/
theorem mergedPoissonMaximumCapTendsto (r : ℕ) :
    Tendsto (mergedPoissonMaximumCap d r) atTop (𝓝 0) := by
  change Tendsto (fun Y : ℝ => (Nat.ceil ((r : ℝ) / t) : ℝ) *
    poissonMaximumAtom (ActiveSourceModel.mean d.factors.P₀ Y)) atTop (𝓝 0)
  simpa only [mul_zero] using
    (poissonMaximumAtomTendsto (ActiveSourceModel.mean_tendsto
      d.factors.κ₀_pos d.factors.active_mertens)).const_mul
        (Nat.ceil ((r : ℝ) / t) : ℝ)

/-- Paper: eq:arith-merged-antipin (Equation B.48), finite antipinning
for the actual merged conditional filtration and every genuine Poisson
atom cap. The first square-root coefficient is exactly one after division
by I; m_1 is the paper's real threshold. -/
theorem mergedAntipinningWithAtomCap (r C : ℕ) (hr : 0 < r)
    (hC : d.C ≤ (C : ℝ)) (Y η : ℝ) (hηhalf : η ≤ 1 / 2)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ D Y)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hI : 0 < LambertDigits.Additive.Model.TameParameters.I C Y η) (hm1 : 0 ≤ m1 Y)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hsmall : (Nat.ceil ((r : ℝ) / t) : ℝ) * η₀ ≤ Real.exp (-6))
    (hatom : ∀ j, poissonMass (ActiveSourceModel.mean d.factors.P₀ Y) j ≤ η₀) :
    (LambertDigits.Probability.Coupling.toCore (field d r C Y η good K)).S2 /
        LambertDigits.Additive.Model.TameParameters.I C Y η ≤
      Real.sqrt ((Nat.ceil ((r : ℝ) / t) : ℝ) * η₀) +
        3 * m1 Y * (field d r C Y η good K).Kbar /
          ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) *
            Real.log (1 / ((Nat.ceil ((r : ℝ) / t) : ℝ) * η₀))) := by
  let F := field d r C Y η good K
  let e := (Nat.ceil ((r : ℝ) / t) : ℝ) * η₀
  have he : 0 < e := mul_pos (mergedReadMultiplicityPos d hr) hη₀
  have he1 : e < 1 := hsmall.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlog : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hG := field_geometry d r C hr hC Y η hηhalf hS hdQ good K
  have hq : (LambertDigits.Probability.Coupling.toCore F).smallReference e :=
    mergedFieldReferenceAtomWithCap d r C hr Y η good K hη₀.le hatom
  have hS2 := (LambertDigits.Probability.Coupling.toCore F).antipinning
    (LambertDigits.Probability.Coupling.geometry_to_core hG) he hsmall hq
  rw [LambertDigits.Probability.Coupling.to_core_S2_star] at hS2
  have hIR : (0 : ℝ) < LambertDigits.Additive.Model.TameParameters.I C Y η := by exact_mod_cast hI
  have hm : (mStar Y : ℝ) ≤ m1 Y := Nat.floor_le hm1
  have hnum : 3 * (mStar Y : ℝ) * F.Kbar ≤ 3 * m1 Y * F.Kbar :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) F.Kbar_nonneg
  change (LambertDigits.Probability.Coupling.toCore F).S2 / LambertDigits.Additive.Model.TameParameters.I C Y η ≤
    Real.sqrt e + 3 * m1 Y * F.Kbar /
      ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * Real.log (1 / e))
  calc
    _ ≤ F.s2Star (LambertDigits.Additive.Model.TameParameters.I C Y η) (mStar Y) e /
        LambertDigits.Additive.Model.TameParameters.I C Y η := div_le_div_of_nonneg_right hS2 hIR.le
    _ = Real.sqrt e + 3 * (mStar Y : ℝ) * F.Kbar /
        ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * Real.log (1 / e)) := by
      unfold ReadField.s2Star
      field_simp [hIR.ne', hlog.ne']
      <;> ring
    _ ≤ _ := add_le_add le_rfl
      (div_le_div_of_nonneg_right hnum (mul_nonneg hIR.le hlog.le))

/-- Paper: eq:arith-merged-antipin (Equation B.48), the actual finite
S_2/I inequality with the attained maximum eta_0=max_j p_mu(j). -/
theorem mergedMaximumAtomAntipinningBound (r C : ℕ) (hr : 0 < r)
    (hC : d.C ≤ (C : ℝ)) (Y η : ℝ) (hηhalf : η ≤ 1 / 2)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ D Y)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hI : 0 < LambertDigits.Additive.Model.TameParameters.I C Y η) (hm1 : 0 ≤ m1 Y)
    (hsmall : mergedPoissonMaximumCap d r Y ≤ Real.exp (-6)) :
    (LambertDigits.Probability.Coupling.toCore (field d r C Y η good K)).S2 /
      LambertDigits.Additive.Model.TameParameters.I C Y η ≤
        mergedMaximumAntipinningMajorant d r C Y η (field d r C Y η good K) := by
  exact mergedAntipinningWithAtomCap d r C hr hC Y η hηhalf hS hdQ good K hI hm1
    (poissonMaximumAtomPos (ActiveSourceModel.mean_nonneg _ _)) hsmall
    (poissonMassLeMaximumAtom (ActiveSourceModel.mean_nonneg _ _))

#print axioms mergedReadMultiplicityPos
#print axioms mergedPoissonMaximumCapPos
#print axioms mergedPoissonMaximumCapLePractical
#print axioms mergedPoissonMaximumCapTendsto
#print axioms mergedAntipinningWithAtomCap
#print axioms mergedMaximumAtomAntipinningBound
end LambertDigits.Foundations.Analytic
