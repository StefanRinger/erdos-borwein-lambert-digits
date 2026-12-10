import LambertDigits.Primes.Shifted.FibonacciParity
import LambertDigits.Primes.Shifted.EvenLambertRational

/-! # The nonzero total of a finite doubling difference

The total is a shell count. An infinite original set contributes an
index in that shell beyond the entire finite difference support.
-/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Twist LambertDigits.Divisors
open scoped Classical BigOperators Topology goldenRatio symmDiff
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false

/-- The positive finite sum of a twofold zero-padded sequence is the
original positive prefix at half the upper bound. -/
theorem sum_dilate_two_Icc (c : ℕ → ℤ) (N : ℕ) :
    (∑ a ∈ Icc 1 N, dilateCoefficient 2 c a)=∑ a ∈ Icc 1 (N/2), c a := by
  simp only [dilateCoefficient]
  rw [← sum_filter]
  symm
  apply sum_bij (fun a _=>2*a)
  · intro a ha
    have ha1 := (mem_Icc.mp ha).1
    have haN := (Nat.le_div_iff_mul_le (by norm_num : 0<2)).mp (mem_Icc.mp ha).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,dvd_mul_right _ _⟩
  · intro a ha b hb he
    omega
  · intro a ha
    have haI := (mem_filter.mp ha).1
    have hd := (mem_filter.mp ha).2
    refine ⟨a/2,mem_Icc.mpr ⟨?_,Nat.div_le_div_right (mem_Icc.mp haI).2⟩,?_⟩
    · have hp := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp haI).1 hd) (by norm_num : 0<2)
      exact hp
    · exact Nat.mul_div_cancel' hd
  · intro a ha
    simp

/-- The finite total of the doubling difference is an exact difference
of the two ordinary indicator prefix sums. -/
theorem sum_fibonacciDoublingDifference (A : Set ℕ) (N : ℕ) :
    (∑ a ∈ Icc 1 N, fibonacciDoublingDifference A a)=
      (∑ a ∈ Icc 1 N, indicatorCoefficients A a)-
        ∑ a ∈ Icc 1 (N/2), indicatorCoefficients A a := by
  simp only [fibonacciDoublingDifference, sum_sub_distrib, sum_dilate_two_Icc]

/-- A positive original index at the top of the prefix gives a
strictly positive total doubling difference. -/
theorem sum_fibonacciDoublingDifference_pos {A : Set ℕ} {N : ℕ}
    (hN : 0<N) (hNA : N∈A) :
    0<(∑ a ∈ Icc 1 N, fibonacciDoublingDifference A a : ℤ) := by
  have hsmall : N/2<N := Nat.div_lt_self hN (by norm_num)
  have hnot : N∉Icc 1 (N/2) := by simp only [mem_Icc]; omega
  have hsub : insert N (Icc 1 (N/2))⊆Icc 1 N := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact mem_Icc.mpr ⟨hN,le_rfl⟩
    · exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1,(mem_Icc.mp ha).2.trans (Nat.div_le_self _ _)⟩
  have hle := sum_le_sum_of_subset_of_nonneg hsub
    (fun a _ _=>show (0 : ℤ) ≤ indicatorCoefficients A a from by
      dsimp [indicatorCoefficients,LambertDigits.Applications.Classical.setCoefficients]; split_ifs <;> norm_num)
  rw [sum_insert hnot] at hle
  have htop : indicatorCoefficients A N=1 := by
    simp [indicatorCoefficients,LambertDigits.Applications.Classical.setCoefficients,hNA]
  rw [htop] at hle
  rw [sum_fibonacciDoublingDifference]
  omega

/-- A finite support and an infinite original set give a positive
prefix containing the entire difference support and having positive total. -/
theorem exists_positive_total_doubling_cutoff {A : Set ℕ}
    (hA : A.Infinite) (hfin : (Function.support (fibonacciDoublingDifference A)).Finite) :
    ∃ N : ℕ, 0<N ∧ (∀ a : ℕ, N<a → fibonacciDoublingDifference A a=0) ∧
      0<(∑ a ∈ Icc 1 N, fibonacciDoublingDifference A a : ℤ) := by
  obtain ⟨Q,hQ,hcut⟩ := finite_support_cutoff hfin
  obtain ⟨N,hNA,hN⟩ := Set.infinite_iff_exists_gt.mp hA Q
  have hNp : 0<N := by omega
  exact ⟨N,hNp,fun a ha=>hcut a (hN.trans ha),sum_fibonacciDoublingDifference_pos hNp hNA⟩

/-- A Lambert series with a genuine positive support cutoff is
literally its corresponding finite natural-index sum. -/
theorem lambertValue_eq_sum_Icc_of_cutoff (β : ℝ) (c : ℕ → ℤ) (N : ℕ)
    (hcut : ∀ a : ℕ, N<a → c a=0) :
    lambertValue β c=∑ a ∈ Icc 1 N, (c a : ℝ)/(β^a-1) := by
  unfold lambertValue
  rw [tsum_pnat_eq_tsum_succ (f := fun a : ℕ=>(c a : ℝ)/(β^a-1))]
  rw [tsum_eq_sum (s := range N)]
  · apply sum_bij (fun n _=>n+1)
    · intro n hn
      exact mem_Icc.mpr ⟨by omega,by have := mem_range.mp hn; omega⟩
    · intro n hn m hm he
      omega
    · intro a ha
      refine ⟨a-1,mem_range.mpr (by have := mem_Icc.mp ha; omega),?_⟩
      have := mem_Icc.mp ha
      omega
    · intro n hn
      rfl
  · intro n hn
    have hNn : N<n+1 := by simp only [mem_range] at hn; omega
    simp [hcut (n+1) hNn]

/-- The exact irrational part of every infinite even Fibonacci set
whose doubling difference has finite support. -/
theorem fibonacciValue_even_finite_difference_irrational {A : Set ℕ}
    (hA : A.Infinite) (he : ∀ a∈A, Even a)
    (hfin : (Function.support (fibonacciDoublingDifference A)).Finite) :
    Irrational (fibonacciValue A) := by
  obtain ⟨N,hN,hcut,hs⟩ := exists_positive_total_doubling_cutoff hA hfin
  have hce (a : ℕ) (ha : 0<a) (hc : fibonacciDoublingDifference A a≠0) : Even a := by
    by_contra hn
    exact hc (fibonacciDoublingDifference_odd_zero A he (Nat.not_even_iff_odd.mp hn))
  rw [fibonacciValue_even A he]
  change Irrational (Real.sqrt 5*lambertValue φ (fibonacciDoublingDifference A))
  rw [lambertValue_eq_sum_Icc_of_cutoff φ _ N hcut, mul_sum]
  have heq : (∑ a ∈ Icc 1 N, Real.sqrt 5*((fibonacciDoublingDifference A a : ℝ)/(φ^a-1)))=
      ∑ a ∈ Icc 1 N, (fibonacciDoublingDifference A a : ℝ)*(Real.sqrt 5/(φ^a-1)) := by
    apply sum_congr rfl
    intro a ha
    ring
  rw [heq]
  exact finite_even_lambert_irrational _ N hce hs.ne'

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.sum_dilate_two_Icc
#print axioms LambertDigits.Primes.Shifted.sum_fibonacciDoublingDifference
#print axioms LambertDigits.Primes.Shifted.sum_fibonacciDoublingDifference_pos
#print axioms LambertDigits.Primes.Shifted.exists_positive_total_doubling_cutoff
#print axioms LambertDigits.Primes.Shifted.lambertValue_eq_sum_Icc_of_cutoff
#print axioms LambertDigits.Primes.Shifted.fibonacciValue_even_finite_difference_irrational
