import LambertDigits.Foundations.Analytic.IntegerResidueSampling
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualPaddingIntegerBounds

/-! A common literal finite-sampling theorem with one absolute interval exponent.
Literal finite sampling ( as:sampling, Lemma).
-/

noncomputable section
open Filter Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical Topology BigOperators

namespace LambertDigits.Foundations.Analytic

/-- Paper: as:sampling, all three printed conclusions
at one common scale. This is the conclusion record, not an assumption
contract: literalFiniteSampling proves it from the closed provider.
-/
structure LiteralFiniteSamplingBounds (A : ℕ) (C L : ℝ) : Prop where
  circuit : ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
    (m : ℝ) ≤ Real.exp L + 1 →
    Pairwise (fun i j => (s i).Coprime (s j)) →
    (∀ i, (s i : ℝ) ≤ Real.exp L) →
    ∀ (n : ℕ) (coord : Fin n → Fin m)
      (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n),
    c.depth ≤ 20 → (c.size : ℝ) ≤ Real.exp (L ^ 6) →
    ∀ (a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
    |uniformAverage (fun x : Fin N =>
        eventIndicator (residueCircuitEvent s coord test c)
          (fun i => ((a + (x.val : ℤ) : ℤ) : ZMod (s i)))) -
      uniformAverage (eventIndicator (residueCircuitEvent s coord test c))| ≤
        Real.exp (-(L ^ 10))
  scalar : ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
    (m : ℝ) ≤ Real.exp L + 1 →
    Pairwise (fun i j => (s i).Coprime (s j)) →
    (∀ i, (s i : ℝ) ≤ Real.exp L) →
    ∀ (ι : Type) [Fintype ι] (n : ι → ℕ)
      (coord : ∀ i, Fin (n i) → Fin m)
      (test : ∀ i j, ZMod (s (coord i j)) → Bool)
      (c : ∀ i, AC0Circuit (n i)) (coeff : ι → ℂ),
    (∀ i, (c i).depth ≤ 20) → (∀ i, ((c i).size : ℝ) ≤ Real.exp (L ^ 6)) →
    (∑ i, ‖coeff i‖) ≤ Real.exp (C * L ^ 5) →
    ∀ (a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
    ‖complexUniformAverage (fun x : Fin N => ∑ i, coeff i *
        (eventIndicator (residueCircuitEvent s (coord i) (test i) (c i))
          (fun j => ((a + (x.val : ℤ) : ℤ) : ZMod (s j))) : ℂ)) -
      complexUniformAverage (fun r => ∑ i, coeff i *
        (eventIndicator (residueCircuitEvent s (coord i) (test i) (c i)) r : ℂ))‖ ≤
          Real.exp (-(L ^ 9))
  padding : ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
    (∀ p ∈ Q, (p : ℝ) ≤ Real.exp L) →
    ∀ (a site : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
    uniformAverage (fun x : Fin N =>
      actualPaddingWeight Q (a + (x.val : ℤ) + site) *
        if actualPaddingDegreeCut Q L (a + (x.val : ℤ) + site) then 1 else 0) ≤
      2 * paddingTiltNormalizer Q

/-- Paper: as:sampling, one absolute interval exponent
and a common threshold before every modulus list, circuit, complex
expansion, integer origin, and translate. The fixed absolute coefficient
mass constant affects only the outer L threshold.
-/
theorem literalFiniteSampling :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ C : ℝ, 0 ≤ C →
      ∀ᶠ L : ℝ in atTop, LiteralFiniteSamplingBounds A C L := by
  obtain ⟨Ac, hAc, hcircuits⟩ := literalIntegerResidueComparison
  obtain ⟨Ap, hAp, hpadding⟩ := bravermanDepth22Input.eventually_actual_padding_weight
  refine ⟨max Ac Ap, hAc.trans (le_max_left _ _), ?_⟩
  intro C hC
  filter_upwards [hcircuits, hpadding, eventually_scalar_error C hC,
    eventually_ge_atTop (1 : ℝ)] with L hcircuits hpadding herror hL
  have hNc (N : ℕ) (hN : Real.exp (L ^ max Ac Ap / 2) ≤ (N : ℝ)) :
      Real.exp (L ^ Ac / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (le_max_left _ _)) (by norm_num))).trans hN
  have hNp (N : ℕ) (hN : Real.exp (L ^ max Ac Ap / 2) ≤ (N : ℝ)) :
      Real.exp (L ^ Ap / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (le_max_right _ _)) (by norm_num))).trans hN
  constructor
  · intro m s _ hm hcop hs n coord test c hc hsize a N hN
    exact hcircuits m s hm hcop hs n coord test c hc hsize a N (hNc N hN)
  · intro m s _ hm hcop hs ι _ n coord test c coeff hc hsize hcoeff a N hN
    have hfinite := complexScalarAverageComparisonUniform
      (fun i (x : Fin N) => eventIndicator (residueCircuitEvent s (coord i) (test i) (c i))
        (fun j => ((a + (x.val : ℤ) : ℤ) : ZMod (s j))))
      (fun i r => eventIndicator (residueCircuitEvent s (coord i) (test i) (c i)) r)
      coeff (Real.exp (-(L ^ 10)))
      (fun i => hcircuits m s hm hcop hs (n i) (coord i) (test i) (c i)
        (hc i) (hsize i) a N (hNc N hN))
    exact hfinite.trans
      ((mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le).trans herror)
  · intro Q hQ hupper a site N hN
    have hh := (hpadding Q hQ hupper (a + site) 0 N (hNp N hN)).2
    simpa only [zero_add, add_zero, actualPaddingVertex_sq, add_assoc, add_comm, add_left_comm]
      using hh

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.literalFiniteSampling
