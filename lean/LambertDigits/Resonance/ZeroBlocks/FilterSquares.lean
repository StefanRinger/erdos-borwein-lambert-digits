import LambertDigits.Resonance.ZeroBlocks.FilterCoefficients

/-! # Finite prime-square filters, including the literal 4/9 example -/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Resonance.ZeroBlocks

/-- Exclude prime squares at a fixed finite set of primes. -/
def finiteSquareFilterTauCoefficients (S : Finset ℕ) (n : ℕ) : ℤ :=
  if ∀ p ∈ S, n.factorization p ≤ 1 then tauCoefficients n else 0

/-- Exceptional local factors one, two, zero, zero,... at the filtered primes.
-/
def finiteSquareFilterTauData (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) : MStarData 2 where
  two_le_a := by decide
  S₀ := S
  S₀_prime := hS
  P₀ := primesOutside S
  P₀_prime := fun _ hp => hp.1
  P₀_disjoint := fun _ hp => hp.2
  G := fun _ v => v + 1
  H := fun _ v => if v ≤ 1 then (v + 1 : ℕ) else 0
  G_zero := by intros; rfl
  G_one_active := by intros; rfl
  G_one_inactive := by intro p hp hnot hP; exact (hP ⟨hp, hnot⟩).elim
  H_zero := by intros; norm_num
  K := 2
  two_le_K := le_rfl
  C := fun _ => 1
  one_le_C := by intros; exact le_rfl
  G_growth := by intro p hp hnot v; exact tauData.growth v
  H_growth := by
    intro p hp v
    by_cases hv : v ≤ 1
    · simp only [if_pos hv, Int.cast_natCast, one_mul]
      rw [abs_of_nonneg (show (0 : ℝ) ≤ ((v + 1 : ℕ) : ℝ) from Nat.cast_nonneg _)]
      exact tauData.growth v
    · simp only [if_neg hv, Int.cast_zero, abs_zero, one_mul]
      positivity
  κ₀ := 1
  κ₀_pos := by norm_num
  active_mertens := activeMertens_primesOutside S hS

private theorem factorization_add_one_prod_split (S : Finset ℕ) (n : ℕ) :
    (∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℤ)) *
      (∏ p ∈ n.factorization.support \ S, ((n.factorization p + 1 : ℕ) : ℤ)) =
        ∏ p ∈ n.factorization.support, ((n.factorization p + 1 : ℕ) : ℤ) := by
  classical
  have hsmall : (∏ p ∈ S ∩ n.factorization.support, ((n.factorization p + 1 : ℕ) : ℤ)) =
      ∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℤ) := by
    apply prod_subset inter_subset_left
    intro p hp hnot
    have hpnot : p ∉ n.factorization.support :=
      fun h => hnot (mem_inter.mpr ⟨hp, h⟩)
    simp only [Finsupp.notMem_support_iff.mp hpnot, zero_add, Nat.cast_one]
  rw [← hsmall, inter_comm]
  exact prod_inter_mul_prod_sdiff _ _ _

theorem finiteSquareFilterTauCoefficients_isMStar
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    IsMStar 2 (finiteSquareFilterTauCoefficients S) := by
  classical
  refine ⟨finiteSquareFilterTauData S hS, fun n hn => ?_⟩
  by_cases hall : ∀ p ∈ S, n.factorization p ≤ 1
  · rw [finiteSquareFilterTauCoefficients, if_pos hall]
    have hh : (∏ p ∈ S,
        (if n.factorization p ≤ 1 then ((n.factorization p + 1 : ℕ) : ℤ) else 0)) =
        ∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℤ) := by
      apply prod_congr rfl
      intro p hp
      exact if_pos (hall p hp)
    simp only [MStarData.coeff, finiteSquareFilterTauData, hh,
      factorization_add_one_prod_split, tauCoefficients, LambertDigits.Digits.Foundation.BinaryObstruction.tau]
    rw [Nat.card_divisors (Nat.ne_of_gt hn), Nat.cast_prod, Nat.support_factorization]
  · have hex : ∃ p ∈ S, ¬n.factorization p ≤ 1 := by
      by_contra hnexist
      apply hall
      intro p hp
      by_contra hv
      exact hnexist ⟨p, hp, hv⟩
    obtain ⟨p, hp, hv⟩ := hex
    have hh : (∏ p ∈ S,
        (if n.factorization p ≤ 1 then ((n.factorization p + 1 : ℕ) : ℤ) else 0)) = 0 :=
      prod_eq_zero hp (if_neg hv)
    simp only [finiteSquareFilterTauCoefficients, if_neg hall,
      MStarData.coeff, finiteSquareFilterTauData, hh, zero_mul]

/-- The explicit two-prime filter used to obtain the elementary bound 2/3. -/
def fourNineTauCoefficients (n : ℕ) : ℤ :=
  if ¬4 ∣ n ∧ ¬9 ∣ n then tauCoefficients n else 0

theorem fourNineTau_eq_finiteSquareFilter {n : ℕ} (hn : 0 < n) :
    fourNineTauCoefficients n = finiteSquareFilterTauCoefficients {2, 3} n := by
  classical
  have htwo : n.factorization 2 ≤ 1 ↔ ¬4 ∣ n := by
    have hh : 4 ∣ n ↔ 2 ≤ n.factorization 2 := by
      simpa using ((show Nat.Prime 2 by decide).pow_dvd_iff_le_factorization
        (k := 2) (Nat.ne_of_gt hn))
    omega
  have hthree : n.factorization 3 ≤ 1 ↔ ¬9 ∣ n := by
    have hh : 9 ∣ n ↔ 2 ≤ n.factorization 3 := by
      simpa using ((show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization
        (k := 2) (Nat.ne_of_gt hn))
    omega
  have hcond : (∀ p ∈ ({2, 3} : Finset ℕ), n.factorization p ≤ 1) ↔ ¬4 ∣ n ∧ ¬9 ∣ n := by
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, htwo, hthree]
  simp only [fourNineTauCoefficients, finiteSquareFilterTauCoefficients, hcond]

theorem fourNineTauCoefficients_isMStar : IsMStar 2 fourNineTauCoefficients := by
  classical
  obtain ⟨d, hd⟩ := finiteSquareFilterTauCoefficients_isMStar {2, 3} (by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide)
  exact ⟨d, fun n hn => (fourNineTau_eq_finiteSquareFilter hn).trans (hd n hn)⟩

theorem fourNineTauCoefficients_nonneg (n : ℕ) : 0 ≤ fourNineTauCoefficients n := by
  unfold fourNineTauCoefficients
  split_ifs
  · exact tauCoefficients_nonneg n
  · exact le_rfl

theorem fourNineTau_support (n : ℕ) (hn : fourNineTauCoefficients n ≠ 0) :
    ¬4 ∣ n ∧ ¬9 ∣ n := by
  by_contra h
  simp [fourNineTauCoefficients, h] at hn

#print axioms finiteSquareFilterTauCoefficients_isMStar
#print axioms fourNineTauCoefficients_isMStar

end LambertDigits.Resonance.ZeroBlocks
