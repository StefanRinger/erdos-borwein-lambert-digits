import LambertDigits.Profiles.Adaptive.PositiveFrameworkCore

/-! # Canonical digit normality from the isolated itinerary frame

Selective proof copy of section 007 of the canonical complete framework.
The arithmetic normality example is deliberately not copied.
-/

open LambertDigits.Foundations.Entropy LambertDigits.Foundations.Entropy.FrameworkData

/-!
# The itinerary frame for the actual digits of a real number

Frame names are tuples of natural number symbols, whereas the given
normality predicate counts integer floor/fractional-part word codes.
The two observations determine each other exactly. The transfer therefore
establishes ordinary normality of the actual real number.
-/

open Finset Real Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace LambertDigits.Profiles.Adaptive.PositiveFramework

/-- Paper: lem:deficit (Lemma A.2).
Equality of the actual digit tuples is exactly equality of the
floor/fractional-part word codes; word length zero is also included. -/
theorem digitNameEqIffWordAtEq {B : ℕ} (hB : 0 < B)
    (r : ℕ) (x : ℝ) (m n : ℕ) :
    name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r m =
        name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r n ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r x m = LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r x n := by
  change _ ↔ LambertDigits.Averages.wordCode B r ((B : ℝ) ^ m * x) =
    LambertDigits.Averages.wordCode B r ((B : ℝ) ^ n * x)
  rw [LambertDigits.Averages.wordCode_eq_iff_digit_eq hB]
  constructor
  · intro h j hj
    have hh := congrFun h ⟨j, hj⟩
    simpa only [name, LambertDigits.Digits.Foundation.BinaryObstruction.digitAt, LambertDigits.Averages.digit,
      pow_add, mul_left_comm, mul_assoc] using hh
  · intro h
    funext j
    have hh := h j.val j.isLt
    simpa only [name, LambertDigits.Digits.Foundation.BinaryObstruction.digitAt, LambertDigits.Averages.digit,
      pow_add, mul_left_comm, mul_assoc] using hh

/-- Paper: lem:deficit (Lemma A.2).
The framework names and canonical digit-word codes have exactly the
same entropy in bits on every finite weighted sample. -/
theorem digitNameEntropyEq {B : ℕ} (hB : 0 < B)
    (S : LambertDigits.Averages.Sample ℕ) (r : ℕ) (x : ℝ) :
    S.H (name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r) =
      S.H (LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r x) := by
  apply le_antisymm
  · apply S.H_le_of_determined
    intro m _ n _ h
    exact (digitNameEqIffWordAtEq hB r x n m).mpr h
  · apply S.H_le_of_determined
    intro m _ n _ h
    exact (digitNameEqIffWordAtEq hB r x n m).mp h

/-- Paper: lem:deficit (Lemma A.2).
The dyadic framework entropy of the actual digits is exactly the
word entropy in Lemma, at the same real scale.
-/
theorem empiricalDigitEntropyEq {B : ℕ} (hB : 0 < B)
    (r : ℕ) (x Y : ℝ) (hY : 1 ≤ Y) :
    empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r Y =
      wordEntropy B r x Y := by
  rw [empirical_names_entropy_eq_dyadic_sample _ _ _ hY,
    digitNameEntropyEq hB]
  unfold wordEntropy
  rw [LambertDigits.Averages.blockEntropy_dyadicFreq_eq hB r x Y hY]
  rfl

/-- Paper: lem:deficit (Lemma A.2).
A full entropy lower bound for the actual digit names gives ordinary
normality. The trivial alphabet upper bound supplies the missing
limsup bound and hence the full limit. -/
theorem normalityFromDigitEntropyLiminf {B : ℕ} (hB : 2 ≤ B)
    (x : ℝ)
    (hH : ∀ r : ℕ, 1 ≤ r → logb 2 B ≤
      liminf (fun Y : ℝ =>
        empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r Y / (r : ℝ)) atTop) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  apply (lem_deficit hB x).mpr
  intro r hr
  have hB0 : 0 < B := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from hr)
  let H : ℝ → ℝ := fun Y =>
    empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r Y / (r : ℝ)
  have hbounds : ∀ᶠ Y : ℝ in atTop, 0 ≤ H Y ∧ H Y ≤ logb 2 B := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    dsimp only [H]
    rw [empiricalDigitEntropyEq hB0 r x Y hY]
    refine ⟨div_nonneg (LambertDigits.Averages.blockEntropy_dyadicFreq_nonneg
      hB0 r x Y hY) hr0.le, ?_⟩
    exact (div_le_iff₀ hr0).mpr (by
      simpa only [wordEntropy, mul_comm] using
        LambertDigits.Averages.blockEntropy_dyadicFreq_le hB0 r x Y hY)
  have hupper : atTop.IsBoundedUnder (· ≤ ·) H :=
    ⟨logb 2 B, hbounds.mono fun _ h => h.2⟩
  have hlower : atTop.IsBoundedUnder (· ≥ ·) H :=
    ⟨0, hbounds.mono fun _ h => h.1⟩
  have hlimsup : limsup H atTop ≤ logb 2 B :=
    limsup_le_of_le hlower.isCoboundedUnder_le (hbounds.mono fun _ h => h.2)
  have hrate : Tendsto H atTop (𝓝 (logb 2 B)) :=
    tendsto_of_le_liminf_of_limsup_le (hH r hr) hlimsup hupper hlower
  have hc : 0 < (r : ℝ) * logb 2 B := word_capacity_pos hB hr
  have hcode : Tendsto (fun Y : ℝ => wordEntropy B r x Y)
      atTop (𝓝 ((r : ℝ) * logb 2 B)) := by
    have hmul := hrate.mul_const (r : ℝ)
    have heq : (fun Y : ℝ => H Y * (r : ℝ)) =ᶠ[atTop]
        fun Y : ℝ => wordEntropy B r x Y := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
      dsimp only [H]
      rw [div_mul_cancel₀ _ hr0.ne', empiricalDigitEntropyEq hB0 r x Y hY]
    simpa only [mul_comm] using hmul.congr' heq
  have ht := (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
      (hcode.div_const ((r : ℝ) * logb 2 B))
  simpa only [wordDeficit, div_self hc.ne', sub_self] using ht

/-- Paper: prop:positive (Proposition F.32).
The full connection of Proposition to the actual real number.
The parameter space may be arbitrary, provided every itinerary reads
the same canonical digit sequence of the specified number.
-/
theorem normalityFromFrame {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {F : FrameworkData Θ}
    {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    (hF : F.Assumptions μ Set.univ)
    (ha : ∀ θ, F.a θ = LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x)
    (hh : F.h = logb 2 B) : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  apply normalityFromDigitEntropyLiminf hB x
  intro r hr
  have h := itineraryFrameConclusion hF r hr
  have hident (Y : ℝ) : F.H μ r Y =
      empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r Y := by
    unfold FrameworkData.H
    simp_rw [ha]
    simp only [integral_const, probReal_univ, one_smul]
  simpa only [hh, FrameworkData.scalesFilter, Filter.principal_univ,
    inf_top_eq, hident] using h

end LambertDigits.Profiles.Adaptive.PositiveFramework

end
noncomputable section
open Filter Real MeasureTheory
open scoped Topology

namespace LambertDigits.Profiles.Adaptive.PositiveFramework

/-- Paper: prop:positive (Proposition F.32), the general final frame implication.
-/
theorem normalityAndDeficitsFromFrame {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {F : FrameworkData Θ}
    {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    (hF : F.Assumptions μ Set.univ)
    (ha : ∀ θ, F.a θ = LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x)
    (hh : F.h = logb 2 B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x ∧
      ∀ r : ℕ, 1 ≤ r → Tendsto (wordDeficit B r x) atTop (𝓝 0) := by
  have hn := normalityFromFrame hB x hF ha hh
  exact ⟨hn, (lem_deficit hB x).mp hn⟩

end LambertDigits.Profiles.Adaptive.PositiveFramework
