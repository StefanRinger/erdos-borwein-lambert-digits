import LambertDigits.Normality.Divergence.ActiveMean
import LambertDigits.Normality.Divergence.SourceMoment
import LambertDigits.Normality.Divergence.MomentGrowth

/-! # Explicit fractional-moment constants

`thm:rate`, using the actual finite argument for `lem:active-mean`.
The constants are finite expressions in the supplied local growth data.
No existential moment-bound witness occurs in their definitions.
-/

noncomputable section
open Finset Real LambertDigits.Normality.Divergence
open scoped Classical BigOperators

namespace LambertDigits.Rates.Effective

/-- The explicit coefficient in the pointwise linear moment bound. -/
def momentConstant {a : ℕ} (d : MStarDataDiv a) : ℝ :=
  (∏ p ∈ d.S₀, d.C p) ^ d.tailExponent

/-- The explicit mean constant from the finite Euler-profile proof. -/
def meanConstant {a : ℕ} (d : MStarDataDiv a) : ℝ :=
  momentConstant d * exp ((∑ p ∈ d.S₀, 1 / (2 * (p : ℝ))) + 9)

/-- The actual weighted-source moment constant. -/
def sourceMomentConstant {a : ℕ} (d : MStarDataDiv a) : ℝ := 8 * meanConstant d

theorem momentConstant_pos {a : ℕ} (d : MStarDataDiv a) : 0 < momentConstant d := by
  exact Real.rpow_pos_of_pos
    (prod_pos (fun p hp => lt_of_lt_of_le zero_lt_one (d.one_le_C p hp))) _

theorem meanConstant_pos {a : ℕ} (d : MStarDataDiv a) : 0 < meanConstant d :=
  mul_pos (momentConstant_pos d) (exp_pos _)

theorem sourceMomentConstant_pos {a : ℕ} (d : MStarDataDiv a) :
    0 < sourceMomentConstant d := mul_pos (by norm_num) (meanConstant_pos d)

/-- `thm:rate`: the prefix moment has the displayed constant for
all cutoffs, with no eventual or existential constant. The proof is the
unchanged finite Euler-profile argument with its constant exposed.
-/
theorem activeMeanBound_explicit {a : ℕ} (d : MStarDataDiv a) :
    ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        |(d.coeff n : ℝ)| ^ (Real.log (3 / 2) / Real.log d.K)) ≤
        meanConstant d * x * Real.exp (activeMass d.P₀ x / 2) := by
  let c0 : ℝ := ∏ p ∈ d.S₀, d.C p
  let E : ℝ := ∑ p ∈ d.S₀, 1 / (2 * (p : ℝ))
  let C : ℝ := c0 ^ d.tailExponent * Real.exp (E + 9)
  have hc0 : 0 < c0 := by
    exact prod_pos (fun p hp => lt_of_lt_of_le zero_lt_one (d.one_le_C p hp))
  have hmoment0 : 0 < c0 ^ d.tailExponent := Real.rpow_pos_of_pos hc0 _
  have hC : 0 < C := mul_pos hmoment0 (Real.exp_pos _)
  have hnat (N : ℕ) :
      (∑ n ∈ Ioc 0 N, |(d.coeff n : ℝ)| ^ d.tailExponent) ≤
        C * (N : ℝ) * Real.exp (activeMass d.P₀ (N : ℝ) / 2) := by
    let S : Set ℕ := (d.S₀ : Set ℕ) ∪ d.P₀
    have hlinear := activeLinearSum_le d.S₀ d.P₀ N
    have hprof := activeProfileMeanBound S N
    have hsum :
        (∑ p ∈ N.primesLE,
          @ite ℝ (p ∈ S) (Classical.propDecidable _)
            (1 / (2 * (p : ℝ))) 0) =
        (∑ p ∈ N.primesLE,
          if p ∈ S then 1 / (2 * (p : ℝ)) else 0) := by
      apply sum_congr rfl
      intro p _
      split_ifs <;> rfl
    rw [hsum] at hprof
    calc
      _ ≤ ∑ n ∈ Ioc 0 N,
          c0 ^ d.tailExponent * primeProfile (activeWeight S) n := by
        apply sum_le_sum
        intro n hn
        exact coefficientMoment_le_activeProfile d (mem_Ioc.mp hn).1
      _ = c0 ^ d.tailExponent *
          ∑ n ∈ Ioc 0 N, primeProfile (activeWeight S) n :=
        (mul_sum _ _ _).symm
      _ ≤ c0 ^ d.tailExponent *
          ((N : ℝ) * Real.exp
            ((∑ p ∈ N.primesLE,
              if p ∈ S then 1 / (2 * (p : ℝ)) else 0) + 9)) :=
        mul_le_mul_of_nonneg_left hprof hmoment0.le
      _ ≤ c0 ^ d.tailExponent *
          ((N : ℝ) * Real.exp
            (E + LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum d.P₀ (N : ℝ) / 2 + 9)) := by
        apply mul_le_mul_of_nonneg_left _ hmoment0.le
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
        exact Real.exp_le_exp.mpr (add_le_add hlinear le_rfl)
      _ = C * (N : ℝ) * Real.exp
          (LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum d.P₀ (N : ℝ) / 2) := by
        dsimp only [C]
        rw [show E + LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum d.P₀ (N : ℝ) / 2 + 9 =
          (E + 9) + LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum d.P₀ (N : ℝ) / 2 by ring,
          Real.exp_add]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg hC.le (Nat.cast_nonneg N))
        apply Real.exp_le_exp.mpr
        unfold activeMass
        linarith
  intro x hx
  change (∑ n ∈ Ioc 0 ⌊x⌋₊, |(d.coeff n : ℝ)| ^ d.tailExponent) ≤
    C * x * Real.exp (activeMass d.P₀ x / 2)
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hcut : activeMass d.P₀ (⌊x⌋₊ : ℝ) = activeMass d.P₀ x := by
    simp [activeMass, LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum]
  change (∑ n ∈ Ioc 0 ⌊x⌋₊, |(d.coeff n : ℝ)| ^ d.tailExponent) ≤ _
  calc
    _ ≤ C * (⌊x⌋₊ : ℝ) * Real.exp (activeMass d.P₀ (⌊x⌋₊ : ℝ) / 2) :=
      hnat ⌊x⌋₊
    _ = C * (⌊x⌋₊ : ℝ) * Real.exp (activeMass d.P₀ x / 2) := by rw [hcut]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.floor_le hx0) hC.le) (Real.exp_pos _).le

/-- The same explicit mean bound for any represented coefficient sequence. -/
theorem activeMeanBound_representation_explicit {a : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n)
    (x : ℝ) (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, |(u n : ℝ)| ^ d.tailExponent) ≤
      meanConstant d * x * exp (activeMass d.P₀ x / 2) := by
  have heq : (∑ n ∈ Ioc 0 ⌊x⌋₊, |(u n : ℝ)| ^ d.tailExponent) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, |(d.coeff n : ℝ)| ^ d.tailExponent := by
    apply sum_congr rfl
    intro n hn
    rw [hu n (mem_Ioc.mp hn).1]
  rw [heq]
  exact activeMeanBound_explicit d x hx

/-- The supplied local factors give the explicit pointwise tail constant. -/
theorem coefficientMoment_linear_explicit {a : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n)
    (n : ℕ) (hn : 0 < n) :
    |(u n : ℝ)| ^ d.tailExponent ≤ momentConstant d * (n : ℝ) := by
  rw [hu n hn]
  exact coefficientMoment_le_linear d hn

/-- `thm:rate`: the explicit mean constant controls every finite
weighted source with the given weight and fiber bounds.
-/
theorem activeSourceMomentBound_explicit {a : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n)
    {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
    (m : Ω → ℕ) (D : ℕ) (N : ℝ) (hN : 1 ≤ N)
    (hw : ∀ ω ∈ s, w ω ≤ 2 / N)
    (hm : ∀ ω ∈ s, m ω ∈ Finset.Ioc 0 ⌊4 * N⌋₊)
    (hfiber : ∀ n ∈ Finset.Ioc 0 ⌊4 * N⌋₊,
      (s.filter (fun ω => m ω = n)).card ≤ D) :
    (∑ ω ∈ s, w ω * |(u (m ω) : ℝ)| ^ d.tailExponent) ≤
      sourceMomentConstant d * (D : ℝ) * exp (activeMass d.P₀ (4 * N) / 2) := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hmean4 := activeMeanBound_representation_explicit d hu (4 * N) (by linarith)
  calc
    _ ≤ (2 / N) * (D : ℝ) *
        ∑ n ∈ Ioc 0 ⌊4 * N⌋₊, |(u n : ℝ)| ^ d.tailExponent :=
      weighted_sum_comp_le_of_fiberBound s _ w m _ D
        (by positivity) (fun n _ => Real.rpow_nonneg (abs_nonneg _) _)
        hw hm hfiber
    _ ≤ (2 / N) * (D : ℝ) *
        (meanConstant d * (4 * N) * exp (activeMass d.P₀ (4 * N) / 2)) :=
      mul_le_mul_of_nonneg_left hmean4 (by positivity)
    _ = _ := by unfold sourceMomentConstant; field_simp; ring

end LambertDigits.Rates.Effective
