import LambertDigits.Additive.ActivePositions
import LambertDigits.Additive.ColoredPhaseField

/-! # Exact phase-test normalization before position transfer

The phase is evaluated at the genuine output height, not at an abstract
cell index.  The fixed factor g arises only from the actual cell count.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a test
restricted to its actual target height phase. -/
def phaseOutputTest (a : ℕ → ℝ) (g : ℕ) (b : Fin g) (m : ℕ) : ℝ :=
  if m % g = b.val then a m else 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a phase
restriction retains the original bounded-test hypotheses. -/
theorem phaseOutputTestBounds (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) (g : ℕ) (b : Fin g) (n : ℕ) :
    0 ≤ phaseOutputTest a g b n ∧ phaseOutputTest a g b n ≤ 1 := by
  unfold phaseOutputTest
  split_ifs
  · exact ⟨ha0 n,ha1 n⟩
  · norm_num

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal
arithmetic target-phase cell average at one genuine source sample. -/
def phaseOutputCellMean (a : ℕ → ℝ) (ds : Finset ℕ) (x₀ ell n g : ℕ) (b : Fin g) : ℝ :=
  (∑ dx ∈ phaseCells ds x₀ ell n g b, a (coverIndex dx.1 n+dx.2)) /
    (phaseCellCount ds x₀ ell g : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact
phase-cell normalization equals g times the ordinary word mean of the
actual phase-restricted output test. -/
theorem phaseOutputCellMeanEq (a : ℕ → ℝ) (ds : Finset ℕ)
    (hds : ds.Nonempty) {x₀ ell g : ℕ} (hx : x₀ < ell) (hg : 0 < g)
    (hphase : g ∣ ell-x₀) (n : ℕ) (b : Fin g) :
    phaseOutputCellMean a ds x₀ ell n g b =
      (g : ℝ) * ((∑ d ∈ ds, intervalWordTest (phaseOutputTest a g b) x₀ ell
        (coverIndex d n)) / (ds.card : ℝ)) := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hdsR : (0 : ℝ) < ds.card := by exact_mod_cast card_pos.mpr hds
  have hlen : (0 : ℝ) < ((ell-x₀ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hx
  unfold phaseOutputCellMean phaseCellCount phaseCells cells
  simp only [sum_filter,sum_product,Nat.cast_mul]
  rw [Nat.cast_div hphase hgR.ne']
  simp only [intervalWordTest,phaseOutputTest]
  simp_rw [← sum_div]
  field_simp
  <;> ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the unchanged
AP source expectation of the actual phase-cell test. -/
def phaseOutputSampleMean (a : ℕ → ℝ) (N : ℝ) (Q : ℕ)
    (ds : Finset ℕ) (x₀ ell g : ℕ) (b : Fin g) : ℝ :=
  samplesMean N Q (fun n => phaseOutputCellMean a ds x₀ ell n g b)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), exact
conversion from the real arithmetic phase average to the already proved
restricted word position interface. -/
theorem phaseOutputSampleMeanEq (a : ℕ → ℝ) {D Q x₀ ell g : ℕ} {η Y : ℝ}
    (hD : 0 < D) (hQ : 0 < Q) (hη : 0 < η) (hη1 : η ≤ 1)
    (hx : x₀ < ell) (hg : 0 < g) (hphase : g ∣ ell-x₀) (b : Fin g) :
    phaseOutputSampleMean a ((D : ℝ)*Y) Q (dilations D η) x₀ ell g b =
      (g : ℝ) * sampleRestrictedWordMean (phaseOutputTest a g b) D Q x₀ ell η Y := by
  unfold phaseOutputSampleMean
  simp_rw [phaseOutputCellMeanEq a (dilations D η)
    (dilations_nonempty hD hη hη1) hx hg hphase]
  rw [← sum_point_mass_mul hQ]
  unfold sampleRestrictedWordMean
  simp_rw [← sum_point_mass_mul hQ]
  simp_rw [← mul_div_assoc,mul_sum,← sum_div]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro n hn
  ring

namespace Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the real
phase-output sample has exactly the required factor g at the actual
active parameters, with no change of source or averaging measure. -/
theorem activePhaseOutputSampleMeanEq {w : ℕ → ℕ} {C' : ℝ} {g : ℕ}
    {η Y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hg : 0 < g)
    (hx : margin w C' Y < wordLength w C' g Y) (a : ℕ → ℝ) (b : Fin g) :
    phaseOutputSampleMean a (sampleScale w Y) (modulus w Y)
      (dilations (dilation w Y) η) (margin w C' Y) (wordLength w C' g Y) g b =
      (g : ℝ) * outputWordMean w C' g η Y (phaseOutputTest a g b) :=
  phaseOutputSampleMeanEq a (dilationPos w Y) (modulusPos w Y) hη hη1 hx hg
    (phaseLengthDivisible w C' g Y) b

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
phase-output transfer on every real scale, uniform over the bounded test. -/
theorem phaseOutputSampleUpperEventually {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C' : ℝ} (hC' : 0 ≤ C') {g : ℕ} (hg : 0 < g)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → (∀ n, a n ≤ 1) → ∀ b : Fin g,
      phaseOutputSampleMean a (sampleScale w Y) (modulus w Y)
        (dilations (dilation w Y) η) (margin w C' Y) (wordLength w C' g Y) g b ≤
        (g : ℝ) * dyadicMean (phaseOutputTest a g b) Y + 4*(g : ℝ)*η + (g : ℝ)*ε := by
  filter_upwards [outputWordMeanUpperEventually hdiv hC' hg ε hε,
    phaseLengthPositiveEventually hdiv C' hg] with Y hY hx η hη hη1 a ha0 ha1 b
  rw [activePhaseOutputSampleMeanEq hη hη1 hg hx]
  have h := hY η hη hη1 (phaseOutputTest a g b)
    (fun n => (phaseOutputTestBounds a ha0 ha1 g b n).1)
    (fun n => (phaseOutputTestBounds a ha0 ha1 g b n).2)
  have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g)
  nlinarith

end Active
end LambertDigits.Additive
#print axioms LambertDigits.Additive.Active.phaseOutputSampleUpperEventually
