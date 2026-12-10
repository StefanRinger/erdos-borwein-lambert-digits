import LambertDigits.Applications.Extensions.TwistFrames
import LambertDigits.Pisot.Twist.BasicData
import LambertDigits.Pisot.Twist.Reduction
import LambertDigits.Entropy.DirectSequences
import LambertDigits.Pisot.Parry.Endpoints

/-! Periodic-twist applications of the Pisot theorem, with no
maximal-entropy or Bertrand--Mathis premise.
-/
noncomputable section
namespace LambertDigits.Applications.Extensions

private theorem twistStronglyAdditiveHaar
    {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) {χ : ℤ → ℤ} {k₀ : ℕ}
    (hk : 0 < k₀) (hχ : Function.Periodic χ (k₀ : ℤ))
    (hunit : LambertDigits.Pisot.Twist.ReducedNonzero k₀ χ)
    (f : ℕ → ℤ)
    (hbound : ∃ C : ℝ, ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β (LambertDigits.Pisot.Twist.primeTwistSeries β χ f)
      (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  have h := LambertDigits.Entropy.haarGeneric_of_cubeFrame (LambertDigits.Pisot.Transfer.companion_isPisotMatrix hβ)
    (LambertDigits.Pisot.Twist.twist_hasCubeFrame hβ hk hχ hunit f hbound hdiv)
  rwa [LambertDigits.Pisot.Transfer.matrixOrbit_powerPoint hβ.2.1] at h

/-- Paper: thm:addpisot-twist (Theorem 7.5), the actual torus criterion. -/
theorem periodicTwistTorus
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
    (χ π : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
    (hχ : Function.Periodic χ (k₀ : ℤ)) (hπ : Function.Periodic π (k₀ : ℤ))
    (hχnz : LambertDigits.Pisot.Twist.ReducedNonzero k₀ χ) :
    LambertDigits.Pisot.Geometry.ActivePrimeDivergence f ↔
      LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
        (LambertDigits.Pisot.Twist.twistSeries β χ f c π) (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  have hbound : ∃ C : ℝ, ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C := by
    obtain ⟨C, hC⟩ := hgrowth
    exact ⟨C, fun p hp => by simpa using hC p 1 hp le_rfl⟩
  have hred := LambertDigits.Pisot.Twist.haarGeneric_twist_iff_stronglyAdditive
    β hβ f hf hgrowth c hc χ π k₀ hk hχ hπ
  constructor
  · intro hd
    exact hred.mpr (twistStronglyAdditiveHaar hβ hk hχ hχnz f hbound hd)
  · intro hH
    by_contra hn
    exact LambertDigits.Pisot.Geometry.not_haarGeneric_of_powerOrbit_meanPeriodic hβ
      (LambertDigits.Pisot.Twist.meanPeriodicApproximation_twist_of_not_active
        β hβ f hf hgrowth c hc χ π k₀ hk hχ hπ hn) hH

/-- Paper: thm:addpisot-twist (Theorem 7.5), torus and full greedy normality. -/
theorem periodicTwistCriterion
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
    (χ π : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
    (hχ : Function.Periodic χ (k₀ : ℤ)) (hπ : Function.Periodic π (k₀ : ℤ))
    (hχnz : LambertDigits.Pisot.Twist.ReducedNonzero k₀ χ) :
    (LambertDigits.Pisot.Geometry.ActivePrimeDivergence f ↔
      LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
        (LambertDigits.Pisot.Twist.twistSeries β χ f c π) (LambertDigits.Pisot.Geometry.pisotDegree β))) ∧
    (LambertDigits.Pisot.Geometry.ActivePrimeDivergence f ↔
      LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Twist.twistSeries β χ f c π)) := by
  have ht := periodicTwistTorus β hβ f hf hgrowth c hc χ π k₀ hk hχ hπ hχnz
  exact ⟨ht, ht.trans (LambertDigits.Pisot.Parry.lemma_9_2_ii hβ _).symm⟩

/-- Paper: thm:addpisot-twist (Theorem 7.5), exclusion from the original Pisot field. -/
theorem periodicTwistNotMem
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
    (χ π : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
    (hχ : Function.Periodic χ (k₀ : ℤ)) (hπ : Function.Periodic π (k₀ : ℤ))
    (hχnz : LambertDigits.Pisot.Twist.ReducedNonzero k₀ χ)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    LambertDigits.Pisot.Twist.twistSeries β χ f c π ∉ IntermediateField.adjoin ℚ ({β} : Set ℝ) :=
  LambertDigits.Pisot.Geometry.not_mem_adjoin_of_powerOrbit_haar hβ
    ((periodicTwistTorus β hβ f hf hgrowth c hc χ π k₀ hk hχ hπ hχnz).mp hdiv)

/-- Paper: thm:addpisot-twist (Theorem 7.5), failure of divergence
excludes full normality for every periodic multiplier, including one that
vanishes on reduced residues. -/
theorem periodicTwistNonnormal
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
    (χ π : ℤ → ℤ) (k₀ : ℕ) (hk : 0 < k₀)
    (hχ : Function.Periodic χ (k₀ : ℤ)) (hπ : Function.Periodic π (k₀ : ℤ))
    (hnd : ¬ LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ¬ LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Twist.twistSeries β χ f c π) := by
  intro hn
  exact LambertDigits.Pisot.Geometry.not_haarGeneric_of_powerOrbit_meanPeriodic hβ
    (LambertDigits.Pisot.Twist.meanPeriodicApproximation_twist_of_not_active
      β hβ f hf hgrowth c hc χ π k₀ hk hχ hπ hnd)
    ((LambertDigits.Pisot.Parry.lemma_9_2_ii hβ _).mp hn)

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.periodicTwistTorus
#print axioms LambertDigits.Applications.Extensions.periodicTwistCriterion
#print axioms LambertDigits.Applications.Extensions.periodicTwistNotMem
#print axioms LambertDigits.Applications.Extensions.periodicTwistNonnormal
