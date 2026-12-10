import LambertDigits.Pisot.Transfer.TorusEntropyConclusion
import LambertDigits.Pisot.Transfer.AdditiveFrameworkClosure
import LambertDigits.Pisot.Transfer.MultiplicativeFrameworkClosure
import LambertDigits.Pisot.Transfer.TracePoint

/-! # Section and Theorem: explicit, presently conditional endpoints

The endpoints use the proved torus geometry results and the
entropy frame. The separate standard maximum-entropy and algebraic-logarithm
inputs remain visible in every affected head. Both frames and the paper
entropy passage are proved. The integer additive case and all necessary implications reuse the
unconditional results on torus geometry.
-/

namespace LambertDigits.Pisot.Transfer

theorem haarGeneric_of_cubeFrame
    (hStandard : standardTorusMaximalEntropy)
    {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) {x : UnitAddTorus (Fin q)}
    (hframe : HasCubeFrame A β x) : LambertDigits.Pisot.Geometry.HaarGeneric (matrixOrbit A x) := by
  obtain ⟨J, hJ, _hg, he⟩ := cubeFullEntropy_of_frame hframe
  exact lemma_9_2_i_torus hStandard hA x J hJ he

/-- Theorem, torus formulation. Bertrand--Mathis is absent.
-/
theorem theorem_9_5_torus
    (hStandard : standardTorusMaximalEntropy)
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ)) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Geometry.betaSeries β f) (LambertDigits.Pisot.Geometry.pisotDegree β)) ↔
      LambertDigits.Pisot.Geometry.ActivePrimeDivergence f := by
  classical
  constructor
  · exact LambertDigits.Pisot.Geometry.activePrimeDivergence_of_powerOrbit_haar hβ f hf hgrowth
  · intro hdiv
    by_cases hInt : LambertDigits.Pisot.Geometry.IsIntegerBase β
    · obtain ⟨B, hB, rfl⟩ := LambertDigits.Pisot.Geometry.exists_natCast_of_isIntegerBase hβ hInt
      exact (LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_natCast_iff B hB _).mpr
        ((LambertDigits.Pisot.Geometry.theorem_E_ii_integer B hB f hf hgrowth).mpr hdiv)
    · obtain ⟨C, hC⟩ := hgrowth
      have hp : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C := by
        intro p hp
        simpa only [pow_one, Nat.cast_one, mul_one] using hC p 1 hp le_rfl
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hp 2 Nat.prime_two)
      have hH := haarGeneric_of_cubeFrame hStandard (companion_isPisotMatrix hβ)
        (additive_hasCubeFrame hβ f ⟨C, hp⟩ hdiv)
      rw [matrixOrbit_powerPoint hβ.2.1] at hH
      exact (LambertDigits.Pisot.Geometry.haarGeneric_additive_iff_stronglyAdditive hβ hf hC0 hC).mpr hH

/-- Theorem for arbitrary matrices in the paper's setting, q >= 2.
-/
theorem theorem_9_3_torus
    (hStandard : standardTorusMaximalEntropy)
    (hBaker : standardBakerAlgebraicLogarithms)
    (q : ℕ) (hq : 2 ≤ q) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ)
    (hA : IsPisotMatrix A β) (v : Fin q → ℤ) (hv : v ≠ 0)
    (a : ℕ) (u : ℕ → ℤ) (hu : LambertDigits.Resonance.ZeroBlocks.IsMStar a u) :
    LambertDigits.Pisot.Geometry.HaarGeneric (matrixOrbit A (matrixSeriesPoint A β v u)) :=
  haarGeneric_of_cubeFrameOnNat hStandard hA
    (multiplicative_hasCubeFrameOnNat hBaker hq hA v hv hu)

theorem theorem_E_ii
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger)
    (hStandard : standardTorusMaximalEntropy)
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ)) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β f) ↔
      LambertDigits.Pisot.Geometry.ActivePrimeDivergence f :=
  (LambertDigits.Pisot.Geometry.lemma_9_2_ii hBM hβ _).trans
    (theorem_9_5_torus hStandard β hβ f hf hgrowth)

theorem theorem_E_i
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger)
    (hStandard : standardTorusMaximalEntropy)
    (hBaker : standardBakerAlgebraicLogarithms)
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hβint : ¬ LambertDigits.Pisot.Geometry.IsIntegerBase β)
    (a : ℕ) (g : ℕ → ℤ) (hg : LambertDigits.Resonance.ZeroBlocks.IsM a g) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β g) := by
  have hH := theorem_9_3_torus hStandard hBaker (LambertDigits.Pisot.Geometry.pisotDegree β)
    (LambertDigits.Pisot.Geometry.two_le_pisotDegree_of_not_integer hβ hβint)
    (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)) β (companion_isPisotMatrix hβ)
    (LambertDigits.Pisot.Geometry.pisotTraceVector hβ) (LambertDigits.Pisot.Geometry.pisotTraceVector_ne_zero hβ)
    a g hg.isMStar
  exact (hBM β hβ hβint _).mpr ((matrixOrbit_companion_trace hβ g) ▸ hH)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.theorem_9_5_torus
#print axioms LambertDigits.Pisot.Transfer.theorem_9_3_torus
#print axioms LambertDigits.Pisot.Transfer.theorem_E_ii
#print axioms LambertDigits.Pisot.Transfer.theorem_E_i
