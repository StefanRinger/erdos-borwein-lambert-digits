import LambertDigits.Thin.SparseConditionalMean

/-! # Arithmetic and conditional compatibility for events (c1) and (c2) -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

def excessPrimeIndices (a M z : ℕ) : Finset (smallPrimes z) :=
  univ.filter fun p => M.factorization p.val < a.factorization p.val

def excessCoordinateLoss (a M z : ℕ) : ℝ :=
  ∏ p ∈ excessPrimeIndices a M z, (1 : ℝ) / ((p.val : ℝ) - 1)

theorem excessPrimeIndices_prod {R : Type*} [CommMonoid R]
    (a M z : ℕ) (f : ℕ → R) :
    (∏ p ∈ excessPrimeIndices a M z, f p.val) =
      ∏ p ∈ excessSmallPrimes a M z, f p := by
  apply prod_bij (fun p _ => p.val)
  · intro p hp
    exact mem_filter.mpr ⟨p.property, (mem_filter.mp hp).2⟩
  · intro p hp q hq he
    exact Subtype.ext he
  · intro p hp
    refine ⟨⟨p, (mem_filter.mp hp).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩
  · intro p hp
    rfl

theorem excessCoordinateLoss_nonneg (a M z : ℕ) : 0 ≤ excessCoordinateLoss a M z := by
  apply prod_nonneg
  intro p hp
  have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast (mem_smallPrimes.mp p.property).1.two_le
  exact div_nonneg (by norm_num) (by linarith)

theorem excessPrimePower_dvd_gcd {a M z p : ℕ} (ha : 0 < a)
    (hp : p ∈ excessSmallPrimes a M z) :
    p ^ (M.factorization p + 1) ∣ Nat.gcd a (M * smallPrimeProduct z) := by
  have hp' := (mem_smallPrimes.mp (mem_filter.mp hp).1).1
  apply Nat.dvd_gcd
  · exact (hp'.pow_dvd_iff_le_factorization ha.ne').mpr (mem_filter.mp hp).2
  · rw [pow_succ]
    exact Nat.mul_dvd_mul (Nat.ordProj_dvd M p) (dvd_smallPrimeProduct (mem_filter.mp hp).1)

theorem excessPrimeWeight_le {a M z : ℕ} (ha : 0 < a) :
    (∏ p ∈ excessSmallPrimes a M z, (p : ℝ) / ((p : ℝ) - 1)) ≤
      smallPrimeWeight z a := by
  apply nat_weight_prod_mono
  · intro p hp
    obtain ⟨hpz, hcmp⟩ := mem_filter.mp hp
    have hpp := (mem_smallPrimes.mp hpz).1
    have hdiv : p ∣ a := (hpp.dvd_iff_one_le_factorization ha.ne').mpr (by omega)
    exact mem_filter.mpr ⟨hpz, hdiv⟩
  · intro p hp
    exact (mem_smallPrimes.mp (mem_filter.mp hp).1).1.two_le

theorem excessProduct_mul_coordinateLoss (a M z : ℕ) :
    (excessSmallPrimeProduct a M z : ℝ) * excessCoordinateLoss a M z =
      ∏ p ∈ excessSmallPrimes a M z, (p : ℝ) / ((p : ℝ) - 1) := by
  have hp : (∏ p ∈ excessPrimeIndices a M z, (p.val : ℝ)) =
      (excessSmallPrimeProduct a M z : ℝ) := by
    rw [excessPrimeIndices_prod (R := ℝ) a M z (fun p : ℕ => (p : ℝ))]
    simp only [excessSmallPrimeProduct, Nat.cast_prod]
  rw [← hp, excessCoordinateLoss, ← prod_mul_distrib]
  simp only [mul_one_div]
  exact excessPrimeIndices_prod (R := ℝ) a M z (fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1))

theorem gcd_mul_coordinateLoss_le {a M z : ℕ} (ha : 0 < a) (hM : 0 < M) :
    (Nat.gcd a (M * smallPrimeProduct z) : ℝ) * excessCoordinateLoss a M z ≤
      (Nat.gcd a M : ℝ) * smallPrimeWeight z a := by
  rw [gcd_mul_smallPrimeProduct ha hM z, Nat.cast_mul, mul_assoc,
    excessProduct_mul_coordinateLoss]
  exact mul_le_mul_of_nonneg_left (excessPrimeWeight_le ha) (Nat.cast_nonneg _)

theorem large_gcd_compatibility_implies_small {a M z : ℕ} (N i σ : ℤ)
    (h : (Nat.gcd a (M * smallPrimeProduct z) : ℤ) ∣ N + (M : ℤ) * σ + i) :
    (Nat.gcd a M : ℤ) ∣ N + i := by
  have hgg : Nat.gcd a M ∣ Nat.gcd a (M * smallPrimeProduct z) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left a M)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a M) (smallPrimeProduct z))
  have hsmall := (Int.natCast_dvd_natCast.mpr hgg).trans h
  have he : N + (M : ℤ) * σ + i = (N + i) + (M : ℤ) * σ := by ring
  rw [he] at hsmall
  exact (int_dvd_add_mul_iff (Nat.gcd_dvd_right a M) (N + i) σ).mp hsmall

/-- The conditional g₂-event uses only the selected extra prime-power levels.
Its dependence on N is retained as the exact g_M compatibility indicator. -/
theorem sigma_large_gcd_compatibility_proportion_le {a M z : ℕ}
    (ha : 0 < a) (hM : 0 < M) (N i : ℤ) :
    (((allowedSigma M z N).filter fun σ =>
      (Nat.gcd a (M * smallPrimeProduct z) : ℤ) ∣ N + (M : ℤ) * σ + i).card : ℝ) /
      (allowedSigma M z N).card ≤
      (if (Nat.gcd a M : ℤ) ∣ N + i then 1 else 0) * excessCoordinateLoss a M z := by
  by_cases hsmall : (Nat.gcd a M : ℤ) ∣ N + i
  · rw [if_pos hsmall, one_mul]
    have hsub : ((allowedSigma M z N).filter fun σ =>
        (Nat.gcd a (M * smallPrimeProduct z) : ℤ) ∣ N + (M : ℤ) * σ + i) ⊆
        (allowedSigma M z N).filter fun σ => ∀ p ∈ excessPrimeIndices a M z,
          (p.val : ℤ) ^ (M.factorization p.val + 1) ∣ N + (M : ℤ) * σ + i := by
      intro σ hσ
      obtain ⟨hσA, hdiv⟩ := mem_filter.mp hσ
      refine mem_filter.mpr ⟨hσA, ?_⟩
      intro p hp
      have hpNat : p.val ∈ excessSmallPrimes a M z :=
        mem_filter.mpr ⟨p.property, (mem_filter.mp hp).2⟩
      have hpow : (p.val : ℤ) ^ (M.factorization p.val + 1) ∣
          (Nat.gcd a (M * smallPrimeProduct z) : ℤ) := by
        exact_mod_cast excessPrimePower_dvd_gcd ha hpNat
      exact hpow.trans hdiv
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
      (Nat.cast_nonneg _)).trans (allowedSigma_primePower_proportion_le hM N i _)
  · have he : ((allowedSigma M z N).filter fun σ =>
        (Nat.gcd a (M * smallPrimeProduct z) : ℤ) ∣ N + (M : ℤ) * σ + i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      exact hsmall (large_gcd_compatibility_implies_small N i σ (mem_filter.mp hσ).2)
    rw [he, card_empty, Nat.cast_zero, zero_div, if_neg hsmall, zero_mul]

/-- Averaging the conditional sigma bound over N; no independence of sigma and N
is asserted or used. -/
theorem sparseCompatibilityMean_le_initial {a b M z T : ℕ}
    (ha : 0 < a) (hM : 0 < M) (i : ℤ) :
    sparseCompatibilityMean b M z T (Nat.gcd a (M * smallPrimeProduct z)) i ≤
      sparseInitialProbability b M z T (fun N => (Nat.gcd a M : ℤ) ∣ N + i) *
        excessCoordinateLoss a M z := by
  calc
    _ ≤ finiteMean (sparseInitialSample M z T) (fun w =>
        (if (Nat.gcd a M : ℤ) ∣ sparseInitialPosition b M z w + i then 1 else 0) *
          excessCoordinateLoss a M z) := by
      apply finiteMean_mono
      intro w hw
      rw [finiteMean_indicator]
      exact sigma_large_gcd_compatibility_proportion_le ha hM _ i
    _ = _ := by
      rw [finiteMean_mul_const]
      congr 1
      unfold sparseInitialProbability sparseInitialMean
      apply finiteMean_congr
      intro w hw
      dsimp only
      split_ifs <;> rfl

/-- K2 forces the quotient a/gcd(a,M) to be z-rough whenever a divides N′. -/
theorem rough_div_gcd_of_dvd_sparseNextPosition {a M z : ℕ}
    (ha : 0 < a) (hM : 0 < M) {N σ t' : ℤ}
    (hσ : σ ∈ allowedSigma M z N)
    (hdiv : (a : ℤ) ∣ sparseNextPosition M (smallPrimeProduct z) N σ t') :
    IsZRough z (a / Nat.gcd a M) := by
  apply (isZRough_div_gcd_iff_factorization_le ha hM z).mpr
  intro p hp
  by_contra hle
  have hcmp : M.factorization p + 1 ≤ a.factorization p := by omega
  have hpa := ((mem_smallPrimes.mp hp).1.pow_dvd_iff_le_factorization ha.ne').mpr hcmp
  have hpaZ : (p : ℤ) ^ (M.factorization p + 1) ∣ (a : ℤ) := by exact_mod_cast hpa
  exact sparseNextPosition_not_dvd_primePower hM hσ hp (hpaZ.trans hdiv)

end LambertDigits.Thin

#print axioms LambertDigits.Thin.sigma_large_gcd_compatibility_proportion_le
#print axioms LambertDigits.Thin.sparseCompatibilityMean_le_initial
#print axioms LambertDigits.Thin.rough_div_gcd_of_dvd_sparseNextPosition
