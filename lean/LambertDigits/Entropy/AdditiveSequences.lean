import LambertDigits.Entropy.DirectSequences
import LambertDigits.Pisot.Transfer.AdditiveFrameworkClosure

/-! # Theorem and Theorem after the direct entropy conclusion

The existing additive framework applies to every Pisot base. The new
Haar conclusion includes q = 1, so assembly needs no separate integer
case split. No literature parameter remains for the torus statements.
Only transfer to greedy Parry normality uses the explicit
Bertrand–Mathis input.
-/

namespace LambertDigits.Entropy

/-- Theorem on the actual consecutive-power orbit,
including integer Pisot bases.
-/
theorem theorem_9_5_torus
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ)) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Geometry.betaSeries β f) (LambertDigits.Pisot.Geometry.pisotDegree β)) ↔
      LambertDigits.Pisot.Geometry.ActivePrimeDivergence f := by
  constructor
  · exact LambertDigits.Pisot.Geometry.activePrimeDivergence_of_powerOrbit_haar hβ f hf hgrowth
  · intro hdiv
    obtain ⟨C, hC⟩ := hgrowth
    have hp : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C := by
      intro p hp
      simpa only [pow_one, Nat.cast_one, mul_one] using hC p 1 hp le_rfl
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hp 2 Nat.prime_two)
    have hH := haarGeneric_of_cubeFrame (LambertDigits.Pisot.Transfer.companion_isPisotMatrix hβ)
      (LambertDigits.Pisot.Transfer.additive_hasCubeFrame hβ f ⟨C, hp⟩ hdiv)
    rw [LambertDigits.Pisot.Transfer.matrixOrbit_powerPoint hβ.2.1] at hH
    exact (LambertDigits.Pisot.Geometry.haarGeneric_additive_iff_stronglyAdditive hβ hf hC0 hC).mpr hH

/-- The torus part of E(ii) is exactly the completed criterion from 9.5. -/
theorem theorem_E_ii_torus
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ)) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Geometry.betaSeries β f) (LambertDigits.Pisot.Geometry.pisotDegree β)) ↔
      LambertDigits.Pisot.Geometry.ActivePrimeDivergence f :=
  theorem_9_5_torus β hβ f hf hgrowth

/-- E(ii) with full greedy Parry normality. Only Bertrand–Mathis
for noninteger bases remains as a named literature parameter. -/
theorem theorem_E_ii
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger)
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ)) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β f) ↔
      LambertDigits.Pisot.Geometry.ActivePrimeDivergence f :=
  (LambertDigits.Pisot.Geometry.lemma_9_2_ii hBM hβ _).trans
    (theorem_9_5_torus β hβ f hf hgrowth)

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.theorem_9_5_torus
#print axioms LambertDigits.Entropy.theorem_E_ii_torus
#print axioms LambertDigits.Entropy.theorem_E_ii
