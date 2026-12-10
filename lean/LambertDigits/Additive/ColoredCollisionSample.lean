import LambertDigits.Additive.ColoredCollisionSources

/-! # The original AP sample sends window pairs to a literal cumulative increment -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive
open LambertDigits.Arithmetic.Model LambertDigits.Additive.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine cumulative ordered pair count on real source scales. -/
def cumulativeOrderedPairs (w : ℕ → ℕ) (X : ℝ) : ℝ := (G w ⌊X⌋₊ : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), exact source-window pair transfer under the unchanged AP source law, before any active-scale limit. -/
theorem sampleSourcePairSumLePrefixIncrement (w : ℕ → ℕ) {N : ℝ} {Q D : ℕ}
    (hQ : 0 < Q) (hN : 4*(Q : ℝ) ≤ N) (ds : Finset ℕ) (L a b : ℕ)
    (hab : a ≤ b) (hpos : ∀ d ∈ ds, 0 < d) (hD : ∀ d ∈ ds, d ≤ D)
    (hwindow : ∀ d ∈ ds, ∀ n ∈ sample N,
      a ≤ coverIndex d n ∧ coverIndex d n+L ≤ b) :
    samplesMean N Q (fun n =>
      ∑ d ∈ ds, ((orderedSourcePairs w (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)) ≤
        (ds.card : ℝ)*L*D*((1+4*Q/N)/N)*((G w b : ℝ)-G w a) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hN0 : 0 < N := by linarith
  have hnew : ((orderedSourcePairs w (Ioc a b)).card : ℝ)+(G w a : ℝ) ≤ G w b := by
    exact_mod_cast orderedSourcePairsIntervalAddPrefixLe w hab
  have hΔ : 0 ≤ (G w b : ℝ)-G w a := by
    have hc : (0 : ℝ) ≤ (orderedSourcePairs w (Ioc a b)).card := Nat.cast_nonneg _
    linarith
  rw [←sum_point_mass_mul hQ]
  calc
    _ = ∑ d ∈ ds, ∑ n ∈ sample N, pointMass N Q n *
        (orderedSourcePairs w (Ioc (coverIndex d n) (coverIndex d n+L))).card := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ d ∈ ds, (L : ℝ)*(d*((1+4*Q/N)/N))*((G w b : ℝ)-G w a) := by
      apply sum_le_sum
      intro d hd
      have hm := orderedWindowPairMeanLe w (sample N) (coverIndex d)
        (pointMass N Q) L a b (d*((1+4*Q/N)/N)) (by positivity)
        (fun n _ => point_mass_nonneg _ _ _) (hwindow d hd)
        (point_mass_cover_atom_le hQ hN (hpos d hd))
      exact hm.trans (mul_le_mul_of_nonneg_left (by linarith :
        ((orderedSourcePairs w (Ioc a b)).card : ℝ) ≤ (G w b : ℝ)-G w a) (by positivity))
    _ ≤ ∑ _d ∈ ds, (L : ℝ)*(D*((1+4*Q/N)/N))*((G w b : ℝ)-G w a) := by
      apply sum_le_sum
      intro d hd
      have hdD : (d : ℝ) ≤ D := by exact_mod_cast hD d hd
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdD (by positivity)) (Nat.cast_nonneg L)) hΔ
    _ = _ := by simp; ring

end LambertDigits.Additive
#print axioms LambertDigits.Additive.sampleSourcePairSumLePrefixIncrement
