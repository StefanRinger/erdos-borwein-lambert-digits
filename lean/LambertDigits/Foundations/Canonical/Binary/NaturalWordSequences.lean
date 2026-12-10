import LambertDigits.Foundations.Canonical.Binary.SequenceCircle
import LambertDigits.Arithmetic.Model.Globalization

/-!
# Natural word frequencies from actual circle limits on every scale

This is the analytic final step in both conditional natural-frequency
corollaries. No collision assumption is strengthened here. The arithmetic
input remains the actual all-scale weak circle limit; separate endpoint
files must supply that limit from their exact stated collision hypotheses.
The dyadic-to-prefix argument uses the existing finite-dyadic globalization
lemma, once for the nonnegative prefix and once for its bounded complement.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical

namespace LambertDigits.Binary
open LambertDigits.Digits.Laws

/-- A bounded nonnegative sequence whose means on every real dyadic scale
converge has the same natural mean. -/
theorem naturalMean_of_realScaleMean_tendsto (a : ℕ → ℝ) {C b : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ C)
    (h : Tendsto (realScaleMean a) atTop (𝓝 b)) :
    Tendsto (fun X : ℝ => scalePrefix a X / X) atTop (𝓝 b) := by
  let A := scalePrefix a
  have hA (x : ℝ) : 0 ≤ A x := sum_nonneg fun n _ => (ha n).1
  have hAbound (x : ℝ) : A x ≤ C * max x 0 := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx]
      exact (le_abs_self (A x)).trans
        (scalePrefix_bound a hC (fun n => by rw [abs_of_nonneg (ha n).1]; exact (ha n).2) hx)
    · have hf : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      simp only [A, scalePrefix, hf, Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1),
        sum_empty, max_eq_right (le_of_not_ge hx), mul_zero, le_refl]
  let A' := fun x : ℝ => C * max x 0 - A x
  have hA' (x : ℝ) : 0 ≤ A' x := sub_nonneg.mpr (hAbound x)
  have hlow : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → (b - ε) * X ≤ A X := by
    apply LambertDigits.Arithmetic.Model.global_lower_of_dyadic_increment A b hA
    intro ε hε
    obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 ((tendsto_order.1 h).1 (b - ε) (by linarith))
    refine ⟨max 1 Y₀, le_max_left _ _, ?_⟩
    intro Y hY
    have hY1 : 1 ≤ Y := (le_max_left _ _).trans hY
    have hh := (hY₀ Y ((le_max_right _ _).trans hY)).le
    rw [realScaleMean_eq_prefix a (by linarith : 0 ≤ Y)] at hh
    exact (le_div_iff₀ (by linarith : 0 < Y)).mp hh
  have hupp : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → (C - b - ε) * X ≤ A' X := by
    apply LambertDigits.Arithmetic.Model.global_lower_of_dyadic_increment A' (C - b) hA'
    intro ε hε
    obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 (b + ε) (by linarith))
    refine ⟨max 1 Y₀, le_max_left _ _, ?_⟩
    intro Y hY
    have hY1 : 1 ≤ Y := (le_max_left _ _).trans hY
    have hY0 : 0 ≤ Y := by linarith
    have hh := (hY₀ Y ((le_max_right _ _).trans hY)).le
    rw [realScaleMean_eq_prefix a hY0] at hh
    have hh' := (div_le_iff₀ (by linarith : 0 < Y)).mp hh
    dsimp only [A']
    rw [max_eq_left hY0, max_eq_left (by positivity : (0 : ℝ) ≤ 2 * Y)]
    dsimp only [A]
    nlinarith
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨X₁, hX₁, hl⟩ := hlow (ε / 2) (by positivity)
  obtain ⟨X₂, hX₂, hu⟩ := hupp (ε / 2) (by positivity)
  refine ⟨max X₁ X₂, ?_⟩
  intro X hX
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX2 : X₂ ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hlo := (le_div_iff₀ hX0).mpr (hl X hX1)
  have hhi := hu X hX2
  dsimp only [A'] at hhi
  rw [max_eq_left hX0.le] at hhi
  have hhi' : A X / X ≤ b + ε / 2 := (div_le_iff₀ hX0).mpr (by nlinarith)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The paper's q/X-normalized count of words in a fixed position phase. -/
def phaseWordNaturalFrequency (B q ψ : ℕ) (α : ℝ) (L v : ℕ) (X : ℝ) : ℝ :=
  (q : ℝ) / X *
    (((Ioc 0 ⌊X⌋₊).filter (fun m => m % q = ψ ∧
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| m = v)).card : ℝ)

/-- The unrestricted natural frequency, counted from the first position. -/
def wordNaturalFrequency (B : ℕ) (α : ℝ) (L v : ℕ) (X : ℝ) : ℝ :=
  (((Ioc 0 ⌊X⌋₊).filter (fun m =>
    LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| m = v)).card : ℝ) / X

theorem phase_word_natural_eq (B q ψ : ℕ) (α : ℝ) (L v : ℕ) (X : ℝ) :
    scalePrefix (fun m => if m % q = ψ ∧
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| m = v then (q : ℝ) else 0) X / X =
      phaseWordNaturalFrequency B q ψ α L v X := by
  have hI : Icc 1 ⌊X⌋₊ = Ioc 0 ⌊X⌋₊ := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  unfold scalePrefix phaseWordNaturalFrequency
  rw [hI, ← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  ring

/-- All-scale atomless weak convergence gives the literal conditional
natural word frequencies, including the reflection for a negative series. -/
theorem phase_word_natural_limit_of_weak {B : ℕ} (hB : 0 < B)
    (q ψ : ℕ) (α : ℝ) {ν : FiniteMeasure UnitAddCircle}
    [NullSingletonClass (ν : Measure UnitAddCircle)]
    (h : Tendsto (phaseEmpirical B q ψ α) atTop (𝓝 ν)) (L v : ℕ) :
    Tendsto (phaseWordNaturalFrequency B q ψ α L v) atTop
      (𝓝 (((signedCircleLaw α ν
        (circleCylinder ((v : ℝ) / (B : ℝ) ^ L)
          (((v : ℝ) + 1) / (B : ℝ) ^ L))) : ℝ≥0) : ℝ)) := by
  have hw := absolute_word_frequency_of_circle_limit hB α
    (phasePositions q ψ) (fun Y _ => Real.toNNReal ((q : ℝ) / Y)) h L v
  have hs : Tendsto (realScaleMean (fun m => if m % q = ψ ∧
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| m = v then (q : ℝ) else 0)) atTop
      (𝓝 (((signedCircleLaw α ν
        (circleCylinder ((v : ℝ) / (B : ℝ) ^ L)
          (((v : ℝ) + 1) / (B : ℝ) ^ L))) : ℝ≥0) : ℝ)) := by
    apply hw.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact phase_word_scale_eq B q ψ α L v hY
  have hn := naturalMean_of_realScaleMean_tendsto _ (Nat.cast_nonneg q)
    (fun n => by split_ifs <;> simp) hs
  exact hn.congr (phase_word_natural_eq B q ψ α L v)

theorem natural_word_phase_average (B : ℕ) {q : ℕ} (hq : 0 < q)
    (α : ℝ) (L v : ℕ) (X : ℝ) :
    (∑ ψ : Fin q, phaseWordNaturalFrequency B q ψ.val α L v X) / (q : ℝ) =
      wordNaturalFrequency B α L v X := by
  have hpart :
      (∑ ψ : Fin q, (((Ioc 0 ⌊X⌋₊).filter (fun m => m % q = ψ.val ∧
        LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| m = v)).card : ℝ)) =
        (((Ioc 0 ⌊X⌋₊).filter (fun m =>
          LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| m = v)).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    have he (ψ : Fin q) : m % q = ψ.val ↔ (⟨m % q, Nat.mod_lt m hq⟩ : Fin q) = ψ :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp_rw [he]
    by_cases hw : LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| m = v
    · simp only [hw, and_true, ite_true]
      simp
    · simp only [hw, and_false, ite_false, sum_const_zero]
  unfold phaseWordNaturalFrequency wordNaturalFrequency
  rw [← mul_sum, hpart]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

/-- Averaging the finitely many conditional natural laws gives the actual
unrestricted natural law. -/
theorem word_natural_limit_of_phase_limits {B q : ℕ} (hq : 0 < q)
    (α : ℝ) (L v : ℕ) (p : Fin q → ℝ)
    (h : ∀ ψ : Fin q, Tendsto (phaseWordNaturalFrequency B q ψ.val α L v)
      atTop (𝓝 (p ψ))) :
    Tendsto (wordNaturalFrequency B α L v) atTop
      (𝓝 ((∑ ψ : Fin q, p ψ) / (q : ℝ))) := by
  have hs := (tendsto_finset_sum univ (fun ψ _ => h ψ)).div_const (q : ℝ)
  exact hs.congr (natural_word_phase_average B hq α L v)

/-- General phase-conditioned conclusion after its exact arithmetic
all-scale circle input has been supplied. -/
theorem general_natural_word_law {c r t : ℕ} (hc : 2 ≤ c)
    (d : GeneralLocalData (c ^ t)) (hm : generalModelProperties (r := r) d)
    (hs : ∀ ψ : ℕ, ψ < phasePeriod r t →
      Tendsto (phaseEmpirical (c ^ r) (phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)) atTop
        (𝓝 (proxyCircleLaw (r := r) d ψ))) :
    ∀ ψ : ℕ, ψ < phasePeriod r t → ∀ L v : ℕ,
      Tendsto (phaseWordNaturalFrequency (c ^ r) (phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) L v) atTop
        (𝓝 (((signedCircleLaw (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)
          (proxyCircleLaw (r := r) d ψ))
          (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
            (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) := by
  intro ψ hψ L v
  letI : NullSingletonClass ((proxyCircleLaw (r := r) d ψ) : Measure UnitAddCircle) :=
    (hm ψ hψ).2.1
  exact phase_word_natural_limit_of_weak (pow_pos (by omega : 0 < c) r)
    (phasePeriod r t) ψ _ (hs ψ hψ) L v

#print axioms naturalMean_of_realScaleMean_tendsto
#print axioms phase_word_natural_limit_of_weak
#print axioms natural_word_phase_average
#print axioms general_natural_word_law

end LambertDigits.Binary
