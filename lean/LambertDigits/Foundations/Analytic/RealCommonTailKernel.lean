import LambertDigits.Foundations.Analytic.GeometricTailsRealScale
import LambertDigits.Normality.Divergence.WeightedMarkov

/-! Real-source the corresponding statement:
the floor is used only inside the uniform analytic tail estimate, never
in the original source or its sampling interval.
-/
noncomputable section
open Finset Filter Real LambertDigits.Normality.Divergence
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:tail (Lemma F.5), the original real source consumes the
uniform the corresponding statement kernel without changing its law or any actual cut.
-/
theorem realAbsoluteRowTailMoment (u : ℕ → ℝ) {b η : ℝ}
    (hb : 1 < b) (hη : 0 < η) (hη1 : η ≤ 1)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |u n| ≤ C * ((n : ℝ) + 1) ^ e) :
    ∃ K : ℝ, 0 < K ∧ ∃ error : ℝ → ℝ,
      (∀ N, 0 ≤ error N) ∧ Tendsto error atTop (𝓝 0) ∧
      ∀ {Ω : Type*} (S : LambertDigits.Averages.Sample Ω) (m : Ω → ℕ)
        (N : ℝ) (A : ℝ) (r : ℕ),
        2 ≤ N → 0 ≤ A → 2 * r ≤ ⌊N⌋₊ + 1 →
        (∀ ω ∈ S.s, 1 ≤ m ω ∧ (m ω : ℝ) ≤ 2 * N) →
        integerLocalShiftMomentBound S u m η A N →
        (∑ ω ∈ S.s, S.w ω * (forwardGeometricTail u b (m ω) r 0) ^ η) ≤
          K * A + error N := by
  obtain ⟨K, hK, e, he0, he, hfinite⟩ :=
    geometricTailsUniformFinite u hb (ρ := 1/2) (by norm_num) (by norm_num)
      hη hη1 (C₀ := 4) (by norm_num) hgrowth
  refine ⟨K, hK, (fun N => e ⌊N⌋₊), (fun N => he0 _),
    he.comp tendsto_nat_floor_atTop, ?_⟩
  intro Ω S m N A r hN hA hr hm hmoment
  have hpos : ∀ ω ∈ S.s, 1 ≤ m ω := fun ω hω => (hm ω hω).1
  have hbound : ∀ ω ∈ S.s, 1 ≤ m ω ∧ (m ω : ℝ) ≤ 4 * (⌊N⌋₊ : ℝ) := by
    intro ω hω
    refine ⟨hpos ω hω, ?_⟩
    convert realPositionBound_floor (by norm_num : (0 : ℝ) ≤ 2) hN (hm ω hω).2 using 1 <;> norm_num
  have hmom := realLocalShiftMomentBound_floor S u m (by linarith : 0 ≤ N)
    (realLocalShiftMomentBound_of_integer S u m hpos hmoment)
  have hh := (hfinite S m ⌊N⌋₊ A r 0 hA (by positivity) (by norm_num)
    (by simpa using hr) hbound hmom).1
  simpa using hh

/-- Paper: lem:tail (Lemma F.5), union and fractional Markov for every
actual row on the same real source, with one common row error. -/
theorem finiteCommonAbsoluteTailBound {Ω : Type*}
    (S : LambertDigits.Averages.Sample Ω) (D : ℕ) (F : ℕ → Ω → ℝ)
    {η δ C M E : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hF : ∀ d ∈ Ioc (D / 2) D, ∀ ω ∈ S.s, 0 ≤ F d ω)
    (hmoment : ∀ d ∈ Ioc (D / 2) D,
      (∑ ω ∈ S.s, S.w ω * (F d ω) ^ η) ≤ C * d * M + E) :
    (∑ ω ∈ S.s.filter (fun ω => ∃ d ∈ Ioc (D / 2) D, δ ≤ F d ω), S.w ω) ≤
      (C * (D : ℝ)^2 * M + (D : ℝ) * E) / δ ^ η := by
  have hnum :
      (∑ d ∈ Ioc (D/2) D, ∑ ω ∈ S.s, S.w ω * (F d ω) ^ η) / δ ^ η ≤
        (C * (D : ℝ)^2 * M + (D : ℝ) * E) / δ ^ η := by
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hδ.le _)
    calc
      _ ≤ ∑ _d ∈ Ioc (D/2) D, (C * (D : ℝ) * M + E) := by
        apply sum_le_sum
        intro d hd
        apply (hmoment d hd).trans
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Ioc.mp hd).2) hC) hM) le_rfl
      _ = ((Ioc (D/2) D).card : ℝ) * (C * (D : ℝ) * M + E) := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * (C * (D : ℝ) * M + E) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show (Ioc (D/2) D).card ≤ D by simpa only [Nat.card_Ioc] using Nat.sub_le D (D/2))
      _ = _ := by ring
  have hh := (weighted_exists_fractionalMarkov_le S.s (Ioc (D/2) D) S.w F
    S.w_nonneg hF hη hδ).trans hnum
  convert hh using 1
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : ∃ d ∈ Ioc (D/2) D, δ ≤ F d ω
  · simp only [if_pos h]
  · simp only [if_neg h]

end LambertDigits.Foundations.Analytic
