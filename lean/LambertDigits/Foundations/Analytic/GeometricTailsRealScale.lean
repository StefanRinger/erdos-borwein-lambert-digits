
import LambertDigits.Foundations.Analytic.GeometricTailsUniform

noncomputable section
open Finset Filter LambertDigits.Normality.Divergence
open scoped Classical BigOperators Topology

namespace LambertDigits.Foundations.Analytic

/-- Paper: transfer:geometric-tails (Lemma A.8), the original real
coefficient at an integer shift, extended by zero at nonpositive indices. -/
def integerShiftCoefficient (u : ℕ → ℝ) (m : ℕ) (j : ℤ) : ℝ :=
  if 0 < (m : ℤ) + j then u ((m : ℤ) + j).toNat else 0

/-- Paper: transfer:geometric-tails (Lemma A.8), literal positive shifts. -/
theorem integerShiftCoefficient_ofNat (u : ℕ → ℝ) (m j : ℕ) (hm : 1 ≤ m) :
    integerShiftCoefficient u m (j : ℤ) = u (m + j) := by
  unfold integerShiftCoefficient
  rw [if_pos (show (0 : ℤ) < (m : ℤ) + j by omega)]
  congr 1

/-- Paper: transfer:geometric-tails (Lemma A.8), literal negative shifts,
including those crossing the left boundary of the original sequence. -/
theorem integerShiftCoefficient_negNat (u : ℕ → ℝ) (m j : ℕ) :
    integerShiftCoefficient u m (-(j : ℤ)) = previousRealCoefficient u m j := by
  unfold integerShiftCoefficient previousRealCoefficient
  by_cases hj : j < m
  · rw [if_pos hj, if_pos (show (0 : ℤ) < (m : ℤ) + -(j : ℤ) by omega)]
    congr 1
    omega
  · rw [if_neg hj, if_neg (show ¬ (0 : ℤ) < (m : ℤ) + -(j : ℤ) by omega)]

/-- Paper: transfer:geometric-tails (Lemma A.8), all original integer
shifts |j|≤X in one predicate, without changing either endpoint. -/
def integerLocalShiftMomentBound {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    (u : ℕ → ℝ) (m : Ω → ℕ) (η A X : ℝ) : Prop :=
  ∀ j : ℤ, |(j : ℝ)| ≤ X →
    (∑ ω ∈ S.s, S.w ω * |integerShiftCoefficient u (m ω) j| ^ η) ≤ A

/-- Paper: transfer:geometric-tails (Lemma A.8), the full original
moment window at a real scale X, in its two natural-index directions. -/
def realLocalShiftMomentBound {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    (u : ℕ → ℝ) (m : Ω → ℕ) (η A X : ℝ) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ X →
    (∑ ω ∈ S.s, S.w ω * |u (m ω + j)| ^ η) ≤ A ∧
    (∑ ω ∈ S.s, S.w ω * |previousRealCoefficient u (m ω) j| ^ η) ≤ A

/-- Paper: transfer:geometric-tails (Lemma A.8), consumption of the
original two-sided integer moment window by the natural tail kernels. -/
theorem realLocalShiftMomentBound_of_integer {Ω : Type*}
    (S : LambertDigits.Averages.Sample Ω) (u : ℕ → ℝ) (m : Ω → ℕ)
    {η A X : ℝ} (hm : ∀ ω ∈ S.s, 1 ≤ m ω)
    (h : integerLocalShiftMomentBound S u m η A X) :
    realLocalShiftMomentBound S u m η A X := by
  intro j hj
  have hp := h (j : ℤ) (by simpa using hj)
  have hn := h (-(j : ℤ)) (by simpa using hj)
  constructor
  · convert hp using 1
    apply sum_congr rfl
    intro ω hω
    rw [integerShiftCoefficient_ofNat u (m ω) j (hm ω hω)]
  · simpa only [integerShiftCoefficient_negNat] using hn

/-- Paper: transfer:geometric-tails (Lemma A.8), flooring consumes
only permitted moments; it does not shrink the real cut r+H. -/
theorem realLocalShiftMomentBound_floor {Ω : Type*}
    (S : LambertDigits.Averages.Sample Ω) (u : ℕ → ℝ) (m : Ω → ℕ)
    {η A X : ℝ} (hX : 0 ≤ X) (h : realLocalShiftMomentBound S u m η A X) :
    localShiftMomentBound S u m η A ⌊X⌋₊ := by
  intro j hj
  apply h j
  exact (by exact_mod_cast hj : (j : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le hX)

/-- Paper: transfer:geometric-tails (Lemma A.8), a fixed factor two
absorbs real scales into the natural kernel scale without restricting
the original law of m. -/
theorem realPositionBound_floor {C₀ X : ℝ} {m : ℕ}
    (hC₀ : 0 ≤ C₀) (hX : 2 ≤ X) (hm : (m : ℝ) ≤ C₀ * X) :
    (m : ℝ) ≤ (2 * C₀) * (⌊X⌋₊ : ℝ) := by
  have hfloor1 : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff X).mpr (by linarith)
  have hf1 : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hfloor1
  have hfloor := Nat.lt_floor_add_one X
  have hXfloor : X ≤ 2 * (⌊X⌋₊ : ℝ) := by linarith
  have hh := mul_le_mul_of_nonneg_left hXfloor hC₀
  nlinarith only [hm, hh]

/-- Paper: transfer:geometric-tails (Lemma A.8), a sublinear real
shift is absorbed at the floored real scale. -/
theorem sublinearRealScaleShiftCeiling (r : ℝ → ℝ)
    (hr0 : ∀ᶠ X in atTop, 0 ≤ r X)
    (hr : Tendsto (fun X => r X / X) atTop (𝓝 0)) :
    ∀ᶠ X : ℝ in atTop, 2 * ⌈r X⌉₊ ≤ ⌊X⌋₊ + 1 := by
  filter_upwards [hr.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8),
    eventually_ge_atTop (8 : ℝ), hr0] with X hratio hX hrX
  have hX0 : 0 < X := by linarith
  have hrXsmall : r X < X / 8 := by
    have hh := (div_lt_iff₀ hX0).mp hratio
    nlinarith
  have hceil := Nat.ceil_lt_add_one hrX
  have hfloor := Nat.lt_floor_add_one X
  have hresult : (2 : ℝ) * (⌈r X⌉₊ : ℝ) ≤ (⌊X⌋₊ : ℝ) + 1 := by nlinarith
  exact_mod_cast hresult

/-- Paper: transfer:geometric-tails (Lemma A.8), the full statement
at every real scale. u, r, H and X are real-valued; the law of the
integer position m is arbitrary under the original bound m≤C₀X.
K and error precede every source, every local moment majorant, and
every cut. The original boundary r+H≤X is retained. -/
theorem geometricTailsRealScale (u : ℕ → ℝ) {b ρ η C₀ : ℝ}
    (hb : 1 < b) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (hC₀ : 0 ≤ C₀)
    (hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |u n| ≤ C * ((n : ℝ) + 1) ^ e) :
    ∃ K : ℝ, 0 < K ∧ ∃ error : ℝ → ℝ,
      (∀ X, 0 ≤ error X) ∧ Tendsto error atTop (𝓝 0) ∧
      ∀ r H : ℝ → ℝ,
        (∀ᶠ X in atTop, 0 ≤ r X ∧ 0 ≤ H X ∧ r X + H X ≤ X) →
        Tendsto (fun X => r X / X) atTop (𝓝 0) →
        ∀ᶠ X : ℝ in atTop,
          ∀ {Ω : Type*} (S : LambertDigits.Averages.Sample Ω) (m : Ω → ℕ) (A : ℝ),
            0 ≤ A →
            (∀ ω ∈ S.s, 1 ≤ m ω ∧ (m ω : ℝ) ≤ C₀ * X) →
            integerLocalShiftMomentBound S u m η A X →
            (∑ ω ∈ S.s, S.w ω * (forwardGeometricTail u b (m ω) (r X) (H X)) ^ η) ≤
              K * A * b ^ (-η * H X) + error X ∧
            (∑ ω ∈ S.s, S.w ω * (backwardGeometricTail u ρ (m ω) (H X)) ^ η) ≤
              K * A * ρ ^ (η * H X) + error X := by
  obtain ⟨K, hK, errorNat, herr0, herr, hfinite⟩ :=
    geometricTailsUniformFinite u hb hρ0 hρ1 hη hη1
      (C₀ := 2 * C₀) (by positivity) hgrowth
  let error : ℝ → ℝ := fun X => errorNat ⌊X⌋₊
  have herrReal : Tendsto error atTop (𝓝 0) := herr.comp tendsto_nat_floor_atTop
  refine ⟨K, hK, error, (fun X => herr0 ⌊X⌋₊), herrReal, ?_⟩
  intro r H hcuts hr
  have hceil := sublinearRealScaleShiftCeiling r (hcuts.mono (fun X hX => hX.1)) hr
  filter_upwards [hcuts, hceil, eventually_ge_atTop (2 : ℝ)] with X hX hc hX2
  intro Ω S m A hA hm hmom
  apply hfinite S m ⌊X⌋₊ A (r X) (H X) hA hX.1 hX.2.1 hc
  · intro ω hω
    exact ⟨(hm ω hω).1, realPositionBound_floor hC₀ hX2 (hm ω hω).2⟩
  · exact realLocalShiftMomentBound_floor S u m (by linarith)
      (realLocalShiftMomentBound_of_integer S u m (fun ω hω => (hm ω hω).1) hmom)

end LambertDigits.Foundations.Analytic

#check @LambertDigits.Foundations.Analytic.integerShiftCoefficient_ofNat
#print axioms LambertDigits.Foundations.Analytic.integerShiftCoefficient_ofNat
#check @LambertDigits.Foundations.Analytic.integerShiftCoefficient_negNat
#print axioms LambertDigits.Foundations.Analytic.integerShiftCoefficient_negNat
#check @LambertDigits.Foundations.Analytic.realLocalShiftMomentBound_of_integer
#print axioms LambertDigits.Foundations.Analytic.realLocalShiftMomentBound_of_integer
#check @LambertDigits.Foundations.Analytic.realLocalShiftMomentBound_floor
#print axioms LambertDigits.Foundations.Analytic.realLocalShiftMomentBound_floor
#check @LambertDigits.Foundations.Analytic.realPositionBound_floor
#print axioms LambertDigits.Foundations.Analytic.realPositionBound_floor
#check @LambertDigits.Foundations.Analytic.sublinearRealScaleShiftCeiling
#print axioms LambertDigits.Foundations.Analytic.sublinearRealScaleShiftCeiling
#check @LambertDigits.Foundations.Analytic.geometricTailsRealScale
#print axioms LambertDigits.Foundations.Analytic.geometricTailsRealScale
