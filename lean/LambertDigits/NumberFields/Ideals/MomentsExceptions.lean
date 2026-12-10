import LambertDigits.NumberFields.Ideals.MomentsPrime

/-! # Finite exceptional primes in the moment argument

The difference series of two bounded prime weights agreeing outside a
finite set is a genuine finite sum, uniformly bounded for real `s ≥ 1`.
For `s > 1` this also bounds the difference of the two convergent Dirichlet
series.  Thus ramified primes and index primes do not alter any of the
moment coefficients or extracted class coefficients.
-/
noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Ideals

/-- The actual prime Dirichlet series with a real weight. -/
def primeWeightedDirichletSum (weight : Nat.Primes → ℝ) (s : ℝ) : ℝ :=
  ∑' p : Nat.Primes, weight p * ((p : ℕ) : ℝ) ^ (-s)

/-- Every bounded prime weight is summable to the right of one. -/
theorem summable_prime_weighted {weight : Nat.Primes → ℝ} {M s : ℝ}
    (hweight : ∀ p, |weight p| ≤ M) (hs : 1 < s) :
    Summable (fun p : Nat.Primes => weight p * ((p : ℕ) : ℝ) ^ (-s)) := by
  apply ((summable_prime_weight hs).mul_left M).of_norm_bounded
  intro p
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact mul_le_mul_of_nonneg_right (hweight p) (Real.rpow_nonneg (by positivity) _)

/-- The finite difference series is uniformly bounded, including at `s = 1`. -/
theorem primeWeighted_difference_series_bound
    (u v : Nat.Primes → ℝ) (S : Finset ℕ) {C s : ℝ}
    (hC : 0 ≤ C) (hs : 1 ≤ s)
    (hout : ∀ p : Nat.Primes, (p : ℕ) ∉ S → u p = v p)
    (hlocal : ∀ p : Nat.Primes, (p : ℕ) ∈ S → |u p - v p| ≤ C) :
    |∑' p : Nat.Primes, (u p - v p) * ((p : ℕ) : ℝ) ^ (-s)| ≤ S.card * C := by
  let T : Finset Nat.Primes := S.subtype Nat.Prime
  have hmem (p : Nat.Primes) : p ∈ T ↔ (p : ℕ) ∈ S :=
    Finset.mem_subtype (a := (⟨p.val, p.property⟩ : {q : ℕ // q.Prime}))
  have hcard : T.card = (S.filter Nat.Prime).card := Finset.card_subtype Nat.Prime S
  have hfinite : (∑' p : Nat.Primes, (u p - v p) * ((p : ℕ) : ℝ) ^ (-s)) =
      ∑ p ∈ T, (u p - v p) * ((p : ℕ) : ℝ) ^ (-s) := by
    apply tsum_eq_sum
    intro p hp
    have hpS : (p : ℕ) ∉ S := fun h => hp ((hmem p).mpr h)
    rw [hout p hpS, sub_self, zero_mul]
  rw [hfinite]
  calc
    _ ≤ ∑ p ∈ T, |(u p - v p) * ((p : ℕ) : ℝ) ^ (-s)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ T, C := by
      apply sum_le_sum
      intro p hp
      have hpS : (p : ℕ) ∈ S := (hmem p).mp hp
      have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.one_lt.le
      have hw0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-s) := Real.rpow_nonneg (by positivity) _
      have hw1 : ((p : ℕ) : ℝ) ^ (-s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
      rw [abs_mul, abs_of_nonneg hw0]
      calc
        _ ≤ C * ((p : ℕ) : ℝ) ^ (-s) := mul_le_mul_of_nonneg_right (hlocal p hpS) hw0
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hw1 hC
        _ = C := mul_one _
    _ = (T.card : ℝ) * C := by simp
    _ ≤ (S.card : ℝ) * C := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast (show T.card ≤ S.card by rw [hcard]; exact card_filter_le _ _)

/-- Finite changes of bounded weights have a uniformly bounded difference
of the actual convergent prime Dirichlet series. -/
theorem primeWeightedDirichletSum_finite_change
    (u v : Nat.Primes → ℝ) (S : Finset ℕ) {M N C s : ℝ}
    (hu : ∀ p, |u p| ≤ M) (hv : ∀ p, |v p| ≤ N)
    (hC : 0 ≤ C) (hs : 1 < s)
    (hout : ∀ p : Nat.Primes, (p : ℕ) ∉ S → u p = v p)
    (hlocal : ∀ p : Nat.Primes, (p : ℕ) ∈ S → |u p - v p| ≤ C) :
    |primeWeightedDirichletSum u s - primeWeightedDirichletSum v s| ≤ S.card * C := by
  rw [primeWeightedDirichletSum, primeWeightedDirichletSum,
    ← (summable_prime_weighted hu hs).tsum_sub (summable_prime_weighted hv hs)]
  simpa only [sub_mul] using
    primeWeighted_difference_series_bound u v S hC hs.le hout hlocal

/-- The literal count-power moment is one of these weighted sums. -/
theorem primeCountMoment_eq_weighted {n : ℕ} (value : Nat.Primes → CountValue n)
    (s : ℝ) (k : ℕ) :
    primeCountMoment value s k =
      primeWeightedDirichletSum (fun p => ((value p).val : ℝ) ^ k) s := by
  unfold primeCountMoment primeWeightedDirichletSum
  apply tsum_congr
  intro p
  exact mul_comm _ _

/-- Removing or changing finitely many prime count values preserves every
bounded-error moment coefficient; both finite count bounds are explicit. -/
theorem primeCountMoment_finite_change {n m : ℕ}
    (u : Nat.Primes → CountValue n) (v : Nat.Primes → CountValue m)
    (S : Finset ℕ) (k : ℕ) {s : ℝ} (hs : 1 < s)
    (hout : ∀ p : Nat.Primes, (p : ℕ) ∉ S → (u p).val = (v p).val) :
    |primeCountMoment u s k - primeCountMoment v s k| ≤
      S.card * ((n : ℝ) ^ k + (m : ℝ) ^ k) := by
  have hu (p : Nat.Primes) : |((u p).val : ℝ) ^ k| ≤ (n : ℝ) ^ k := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_of_lt_succ (u p).isLt) _
  have hv (p : Nat.Primes) : |((v p).val : ℝ) ^ k| ≤ (m : ℝ) ^ k := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_of_lt_succ (v p).isLt) _
  rw [primeCountMoment_eq_weighted, primeCountMoment_eq_weighted]
  apply primeWeightedDirichletSum_finite_change _ _ S hu hv (by positivity) hs
  · intro p hp
    rw [hout p hp]
  · intro p _
    exact (abs_sub _ _).trans (add_le_add (hu p) (hv p))

/-- A selected-prime series is the actual zero-one weighted series. -/
theorem selectedPrimeDirichletSum_eq_weighted (P : Set ℕ) (s : ℝ) :
    selectedPrimeDirichletSum P s =
      primeWeightedDirichletSum (fun p => if (p : ℕ) ∈ P then 1 else 0) s := by
  unfold selectedPrimeDirichletSum primeWeightedDirichletSum
  apply tsum_congr
  intro p
  change (if (p : ℕ) ∈ P then ((p : ℕ) : ℝ) ^ (-s) else 0) =
    (if (p : ℕ) ∈ P then (1 : ℝ) else 0) * ((p : ℕ) : ℝ) ^ (-s)
  split_ifs <;> simp_all

/-- The exact class Dirichlet sum changes by at most the number of exceptional primes. -/
theorem selectedPrimeDirichletSum_finite_change (P Q : Set ℕ) (S : Finset ℕ)
    (hout : ∀ p : Nat.Primes, (p : ℕ) ∉ S → ((p : ℕ) ∈ P ↔ (p : ℕ) ∈ Q))
    {s : ℝ} (hs : 1 < s) :
    |selectedPrimeDirichletSum P s - selectedPrimeDirichletSum Q s| ≤ S.card := by
  have hw (R : Set ℕ) (p : Nat.Primes) : |if (p : ℕ) ∈ R then (1 : ℝ) else 0| ≤ 1 := by
    split_ifs <;> norm_num
  rw [selectedPrimeDirichletSum_eq_weighted, selectedPrimeDirichletSum_eq_weighted]
  have h := primeWeightedDirichletSum_finite_change
    (fun p => if (p : ℕ) ∈ P then 1 else 0)
    (fun p => if (p : ℕ) ∈ Q then 1 else 0) S (hw P) (hw Q)
    (C := 1) (by norm_num) hs
    (fun p hp => by simp only [hout p hp])
    (fun p _ => by split_ifs <;> norm_num)
  simpa using h

/-- A finite exceptional-prime change preserves the exact Abel coefficient. -/
theorem primeAbelBound_finite_change (P Q : Set ℕ) (S : Finset ℕ) (κ : ℝ)
    (hout : ∀ p : Nat.Primes, (p : ℕ) ∉ S → ((p : ℕ) ∈ P ↔ (p : ℕ) ∈ Q))
    (hP : PrimeAbelBound P κ) : PrimeAbelBound Q κ := by
  obtain ⟨C, hC, hP⟩ := hP
  refine ⟨C + S.card, by positivity, ?_⟩
  filter_upwards [hP, self_mem_nhdsWithin] with s hPs hs
  have he := selectedPrimeDirichletSum_finite_change P Q S hout hs
  calc
    |selectedPrimeDirichletSum Q s - κ * Real.log (1 / (s - 1))| ≤
        |selectedPrimeDirichletSum P s - κ * Real.log (1 / (s - 1))| +
          |selectedPrimeDirichletSum P s - selectedPrimeDirichletSum Q s| := by
      calc
        _ = |(selectedPrimeDirichletSum P s - κ * Real.log (1 / (s - 1))) +
            (selectedPrimeDirichletSum Q s - selectedPrimeDirichletSum P s)| := by
          congr 1; ring
        _ ≤ _ := by
          simpa only [abs_sub_comm (selectedPrimeDirichletSum Q s)
            (selectedPrimeDirichletSum P s)] using abs_add_le
            (selectedPrimeDirichletSum P s - κ * Real.log (1 / (s - 1)))
            (selectedPrimeDirichletSum Q s - selectedPrimeDirichletSum P s)
    _ ≤ C + S.card := add_le_add hPs he

/-- The Abel coefficient is unchanged when a finite set is removed. -/
theorem primeAbelBound_remove_finite (P : Set ℕ) (S : Finset ℕ) (κ : ℝ)
    (hP : PrimeAbelBound P κ) : PrimeAbelBound {p | p ∈ P ∧ p ∉ S} κ := by
  apply primeAbelBound_finite_change P _ S κ _ hP
  intro p hp
  simp only [Set.mem_setOf_eq, hp, not_false_eq_true, and_true]

/-- The actual prime count classes outside a finite exceptional set have
precisely the finite distribution's Mertens coefficients. -/
theorem primeCountClass_mertens_outside_of_moments {n : ℕ}
    (value : Nat.Primes → CountValue n) (law : CountValue n → ℝ) (S : Finset ℕ)
    (hmoment : ∀ k : CountValue n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ s : ℝ in 𝓝[>] 1,
        |primeCountMoment value s k.val -
          finiteMoment law k.val * Real.log (1 / (s - 1))| ≤ C) :
    ∀ f : CountValue n, LambertDigits.Resonance.ZeroBlocks.ActiveMertens
      {p | p ∈ primeCountClass value f ∧ p ∉ S} (law f) := by
  intro f
  apply activeMertens_of_primeAbelBound
  exact primeAbelBound_remove_finite _ S _
    (primeCountClass_abelBound_of_moments value law hmoment f)

/-- Burnside's literal fixed-count distribution is retained after removing
ramified primes, index primes, or any other finite exceptional set. -/
theorem primeCountClass_mertens_outside_of_orbit_moments
    (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (value : Nat.Primes → CountValue (Fintype.card X)) (S : Finset ℕ)
    (hmoment : ∀ k : CountValue (Fintype.card X), ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ s : ℝ in 𝓝[>] 1,
        |primeCountMoment value s k.val -
          (tupleOrbitCount G X k.val : ℝ) * Real.log (1 / (s - 1))| ≤ C) :
    ∀ f : CountValue (Fintype.card X), LambertDigits.Resonance.ZeroBlocks.ActiveMertens
      {p | p ∈ primeCountClass value f ∧ p ∉ S} (fixedPointDistribution G X f) := by
  apply primeCountClass_mertens_outside_of_moments value (fixedPointDistribution G X) S
  simpa only [fixedPointDistribution_moment] using hmoment

#print axioms primeWeighted_difference_series_bound
#print axioms primeWeightedDirichletSum_finite_change
#print axioms primeCountMoment_finite_change
#print axioms primeAbelBound_finite_change
#print axioms primeCountClass_mertens_outside_of_orbit_moments
end LambertDigits.NumberFields.Ideals
