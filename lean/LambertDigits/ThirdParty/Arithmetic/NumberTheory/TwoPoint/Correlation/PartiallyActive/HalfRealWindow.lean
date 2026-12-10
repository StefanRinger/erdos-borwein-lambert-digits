/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfSquareWindow
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCutoff

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface

/-- Paper: lem:half-distance (Lemma E.15), changing the small real height costs its absolute phase. -/
theorem twist_numerator_perturbation {z : ℂ} (hz : ‖z‖ ≤ 1) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) :
    1 - (z * star (χ (p : ZMod q))).re - |t * Real.log (p : ℝ)| ≤
      1 - (z * star (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p)).re := by
  have hb : ‖z * star (χ (p : ZMod q))‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_mul hz (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans (by norm_num)
  have he : ‖LambertDigits.PrimeInputs.archPhase t p - 1‖ ≤ |t * Real.log (p : ℝ)| := by
    simpa only [LambertDigits.PrimeInputs.archPhase, mul_comm, Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * Real.log (p : ℝ)))
  have hdiff : ‖z * star (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p) -
      z * star (χ (p : ZMod q))‖ ≤ |t * Real.log (p : ℝ)| := by
    calc
      _ = ‖(z * star (χ (p : ZMod q))) * star (LambertDigits.PrimeInputs.archPhase t p - 1)‖ := by
        congr 1
        simp only [star_mul, star_sub, star_one]
        ring
      _ ≤ ‖LambertDigits.PrimeInputs.archPhase t p - 1‖ := by
        rw [norm_mul, norm_star]
        exact mul_le_of_le_one_left (norm_nonneg _) hb
      _ ≤ _ := he
  have hre := Complex.re_le_norm
    (z * star (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p) - z * star (χ (p : ZMod q)))
  rw [Complex.sub_re] at hre
  linarith

/-- Paper: lem:half-distance (Lemma E.15), each real-character mismatch contributes at least one before the height perturbation. -/
theorem realCharacter_mismatch_numerator {P₀ : Set ℕ} {g : ℕ → ℂ}
    {q p : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
    {θ : ℝ} (hphase : (ePhase θ).re ≤ 0)
    (hg : g p = if p ∈ P₀ then ePhase θ else 1)
    (hmismatch : (p ∈ P₀ ∧ χ (p : ZMod q) ≠ -1) ∨
      (p ∉ P₀ ∧ χ (p : ZMod q) = -1)) :
    1 ≤ 1 - (g p * star (χ (p : ZMod q))).re := by
  rcases hmismatch with ⟨hp, hne⟩ | ⟨hp, heq⟩
  · rw [hg, if_pos hp]
    rcases hχ (p : ZMod q) with hzero | hone | hminus
    · simp [hzero]
    · simpa only [hone, star_one, mul_one, le_sub_self_iff] using hphase
    · exact (hne hminus).elim
  · rw [hg, if_neg hp, heq]
    norm_num

/-- Paper: lem:half-distance (Lemma E.15), the complete literal mismatch block gives the real small-height bound. -/
theorem halfReal_window_lower {P₀ : Set ℕ} {A X θ δ ε t : ℝ}
    {g : ℕ → ℂ} (hg : PositiveBoundedMultiplicative g)
    (hprime : PartialPrimeValues P₀ A X g θ)
    (hnear : PhaseDistanceAtMost δ (θ - 1 / 2)) (hδ : δ ≤ 1 / 4)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
    (hupper : halfMismatchUpper X ≤ X ^ (2 : ℕ)) (hε : 0 ≤ ε)
    (hphase : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ halfMismatchUpper X →
      |t * Real.log (p : ℝ)| ≤ ε) :
    halfMismatchSum P₀ A X χ - ε * LambertDigits.Arithmetic.Model.primeReciprocal (halfMismatchUpper X) ≤
      distQ g χ t (X ^ (2 : ℕ)) := by
  let P := (⌊halfMismatchUpper X⌋₊).primesLE.filter
    (fun p : ℕ => lam X ^ A < (p : ℝ) ∧
      ((p ∈ P₀ ∧ χ (p : ZMod q) ≠ -1) ∨ (p ∉ P₀ ∧ χ (p : ZMod q) = -1)))
  have hP : P ⊆ (⌊X ^ (2 : ℕ)⌋₊).primesLE := fun p hp =>
    Nat.primesLE_mono (Nat.floor_mono hupper) (Finset.mem_filter.mp hp).1
  have hcost : halfMismatchSum P₀ A X χ = ∑ p ∈ P, (p : ℝ)⁻¹ := by
    simp only [halfMismatchSum, P, Nat.primesLE_eq_filter_range, Finset.filter_filter, one_div]
  have hbase := halfPhase_re_nonpos hnear hδ
  have hpoint : ∀ p ∈ P, (p : ℝ)⁻¹ ≤
      LambertDigits.PrimeInputs.distanceSummand g χ t p + ε * (p : ℝ)⁻¹ := by
    intro p hp
    obtain ⟨hpp, hpA, hpM⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpU, hpprime⟩ := Nat.mem_primesLE.mp hpp
    have hpU' : (p : ℝ) ≤ halfMismatchUpper X := (Nat.le_floor_iff' hpprime.ne_zero).mp hpU
    have hgp := partialPrimeValues_twoPhase hprime hpprime hpA (hpU'.trans hupper)
    have hb := realCharacter_mismatch_numerator χ hχ hbase hgp hpM
    have he := twist_numerator_perturbation (hg.1 p hpprime.pos) χ t p
    have hh := hphase p hpprime hpU'
    have hnum : 1 ≤ (1 - (g p * star (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p)).re) + ε := by linarith
    have hd := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    simpa only [LambertDigits.PrimeInputs.distanceSummand, div_eq_mul_inv, one_mul, add_mul] using hd
  have hsum := Finset.sum_le_sum hpoint
  have hmass : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ LambertDigits.Arithmetic.Model.primeReciprocal (halfMismatchUpper X) := by
    change (∑ p ∈ P, (p : ℝ)⁻¹) ≤ ∑ p ∈ (⌊halfMismatchUpper X⌋₊).primesLE, (p : ℝ)⁻¹
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro p _ _
    positivity
  have hfull := finitePrimeDistance_le_full hg χ t (X ^ (2 : ℕ)) P hP
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hcost]
  nlinarith [mul_le_mul_of_nonneg_left hmass hε]

#print axioms twist_numerator_perturbation
#print axioms realCharacter_mismatch_numerator
#print axioms halfReal_window_lower
end LambertDigits.Correlation.Construction
