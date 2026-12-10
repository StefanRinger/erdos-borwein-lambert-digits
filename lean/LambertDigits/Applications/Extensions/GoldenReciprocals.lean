import LambertDigits.Applications.Extensions.QuadraticReciprocals
import LambertDigits.NumberFields.Quadratic.Fibonacci
import LambertDigits.NumberFields.Quadratic.TorusRectangles
import LambertDigits.Pisot.Transfer.GoldenParry
/-! Exact golden full-greedy and pair laws. -/
noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical goldenRatio
namespace LambertDigits.Applications.Extensions
private theorem lambertTorus
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hβint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Transfer.erdosBorweinBeta β) (LambertDigits.Pisot.Geometry.pisotDegree β)) :=
  LambertDigits.Normality.Divergence.pisotLambertTorus β hβ (LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer hβ hβint)

private theorem lambertNormal
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hβint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Transfer.erdosBorweinBeta β) :=
  LambertDigits.Normality.Divergence.pisotLambertNormal β hβ (LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer hβ hβint)

/-- Paper: cor:golden / cor:psi / cor:tauphi (Corollary 9.17).
The reciprocal Fibonacci sum and the golden Erdős–Borwein series
are treated unconditionally.
-/
theorem goldenReciprocalLaws
    (t : ℝ)
    (ht : t = (∑' n : ℕ+, (1 : ℝ) / (Nat.fib (n : ℕ) : ℝ)) ∨
      t = (∑' n : ℕ+, (1 : ℝ) / (Real.goldenRatio ^ (n : ℕ) - 1))) :
    LambertDigits.Pisot.Geometry.IsBetaNormal Real.goldenRatio t ∧
    (∀ n : ℕ, LambertDigits.Pisot.Geometry.fullGreedyDigits Real.goldenRatio t n = 0 ∨
      LambertDigits.Pisot.Geometry.fullGreedyDigits Real.goldenRatio t n = 1) ∧
    (∀ n : ℕ, ¬ (LambertDigits.Pisot.Geometry.fullGreedyDigits Real.goldenRatio t n = 1 ∧
      LambertDigits.Pisot.Geometry.fullGreedyDigits Real.goldenRatio t (n + 1) = 1)) ∧
    (∀ (r : ℕ) (w : Fin r → ℕ),
      Tendsto
        (LambertDigits.Pisot.Geometry.greedyFrequency Real.goldenRatio
          (LambertDigits.Pisot.Geometry.normalizedValue Real.goldenRatio t) r w)
        atTop
        (𝓝 ((LambertDigits.Pisot.Geometry.parryMeasure Real.goldenRatio).real
          (LambertDigits.Pisot.Geometry.greedyCylinder Real.goldenRatio r w)))) ∧
    Tendsto (LambertDigits.Pisot.Transfer.goldenOneFrequency t) atTop
      (𝓝 ((5 - Real.sqrt 5) / 10)) ∧
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit Real.goldenRatio t 2) ∧
    (∀ (a b : Fin 2 → ℝ), (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) →
      (∀ i, b i ≤ 1) →
      Tendsto
        (LambertDigits.NumberFields.Quadratic.fractionalBoxFrequency
          (fun n i => Real.goldenRatio ^ (n + i.val) * t) a b)
        atTop (𝓝 (∏ i, (b i - a i)))) ∧
    (5 - Real.sqrt 5) / 10 = 1 / (Real.goldenRatio ^ 2 + 1) := by
  have hnormal_and_torus : LambertDigits.Pisot.Geometry.IsBetaNormal φ t ∧
      LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit φ t 2) := by
    rcases ht with rfl | rfl
    · have hc := quadraticReciprocalLaws 1 (-1) (Or.inl ⟨rfl, by norm_num⟩)
      have h1 : LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta 1 (-1))
          (LambertDigits.Pisot.Transfer.quadraticUSeries 1 (-1)) 2) := hc.1
      have h2 : LambertDigits.Pisot.Geometry.IsBetaNormal (LambertDigits.Pisot.Transfer.quadraticBeta 1 (-1))
          (LambertDigits.Pisot.Transfer.quadraticUSeries 1 (-1)) := hc.2.1
      rw [LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one,
        LambertDigits.NumberFields.Quadratic.quadraticUSeries_one_neg_one] at h1 h2
      exact ⟨h2, h1⟩
    · have hH := lambertTorus φ LambertDigits.Pisot.Transfer.goldenRatio_isPisot
        LambertDigits.Pisot.Transfer.goldenRatio_not_integer
      have hN := lambertNormal φ LambertDigits.Pisot.Transfer.goldenRatio_isPisot
        LambertDigits.Pisot.Transfer.goldenRatio_not_integer
      exact ⟨hN, LambertDigits.Pisot.Transfer.goldenRatio_pisotDegree ▸ hH⟩
  exact ⟨hnormal_and_torus.1, LambertDigits.Pisot.Transfer.golden_fullGreedyDigits_binary t,
    LambertDigits.Pisot.Transfer.golden_fullGreedyDigits_no11 t, hnormal_and_torus.1.2,
    LambertDigits.Pisot.Transfer.goldenOneFrequency_tendsto_of_normal hnormal_and_torus.1,
    hnormal_and_torus.2,
    fun a b ha hab hb => LambertDigits.NumberFields.Quadratic.powerBoxFrequency_tendsto hnormal_and_torus.2 a b ha hab hb,
    LambertDigits.Pisot.Transfer.golden_one_frequency_inverse_square⟩

end LambertDigits.Applications.Extensions
#print axioms LambertDigits.Applications.Extensions.goldenReciprocalLaws
