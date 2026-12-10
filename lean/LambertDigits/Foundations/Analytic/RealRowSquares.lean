import LambertDigits.Foundations.Analytic.RealAPDivisibility
import LambertDigits.Foundations.Analytic.RealOutsideStatistics
import LambertDigits.Pisot.Transfer.ActiveStructure
import LambertDigits.Arithmetic.Model.Exceptions

/-! literal cofactor square estimate.  The event is the actual row m_d+j.
Its physical source offset t_d+d*j is unrestricted; in particular this
file does not apply the square-root shift hypothesis of Lemma to it.
-/
noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Q (Lemma F.9), the literal conditional probability
of a large prime square in the integer m_d+j on the real source. -/
def realRowSquareProbability (N : ℝ) (D d s : ℕ) (j : ℤ) : ℝ :=
  LambertDigits.Arithmetic.Model.classesMean N (LambertDigits.Foundations.Entropy.frameworkModulus D) s (fun n =>
    if ∃ p : ℕ, p.Prime ∧ D < p ∧ (p : ℤ) ^ 2 ∣ LambertDigits.Pisot.Transfer.activeRowsValue d n j
    then 1 else 0)

/-- Paper: lem:Q (Lemma F.9), the literal j-window controls the
actual row, without imposing the false same window on t_d+d*j. -/
theorem realRowSqrtArgumentBounds {N : ℝ} {D d n : ℕ}
    (hN : 1 ≤ N) (hd : 0 < d) (hdD : d ≤ D)
    (hD : (D : ℝ) ≤ sqrt N) (s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D))
    (hn : n ∈ probe N (LambertDigits.Foundations.Entropy.frameworkModulus D) s) (j : ℤ)
    (hj : |(j : ℝ)| ≤ sqrt N) :
    0 < LambertDigits.Pisot.Transfer.activeRowsValue d n j ∧
    ((LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat : ℝ) ≤ 3 * N := by
  have hN0 : 0 ≤ N := by linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdsqrt : (d : ℝ) ≤ sqrt N := (by exact_mod_cast hdD : (d : ℝ) ≤ D).trans hD
  have hnlo : N < (n : ℝ) := LambertDigits.Sieve.sample_source_gt_scale hn
  have hnhi : (n : ℝ) ≤ 2 * N := by
    have hnat := (mem_Ioc.mp (mem_filter.mp hn).1).2
    exact (by exact_mod_cast hnat : (n : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans
      (Nat.floor_le (by linarith : 0 ≤ 2 * N))
  have hsd : sqrt N * (d : ℝ) ≤ N := by
    nlinarith [mul_le_mul_of_nonneg_left hdsqrt (sqrt_nonneg N), sq_sqrt hN0]
  have hdiv : sqrt N < (n : ℝ) / d := (lt_div_iff₀ hdR).mpr (hsd.trans_lt hnlo)
  have hceil : (n : ℝ) / d ≤ (LambertDigits.Foundations.Entropy.Roughness.ceilIndex d n : ℝ) :=
    Nat.le_ceil _
  have hceilNat : LambertDigits.Foundations.Entropy.Roughness.ceilIndex d n ≤ n := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hdR).mpr
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hceilHi : (LambertDigits.Foundations.Entropy.Roughness.ceilIndex d n : ℝ) ≤ 2 * N :=
    (by exact_mod_cast hceilNat : (LambertDigits.Foundations.Entropy.Roughness.ceilIndex d n : ℝ) ≤ n).trans hnhi
  have hrowR : 0 < (LambertDigits.Foundations.Entropy.Roughness.ceilIndex d n : ℝ) + (j : ℝ) := by
    linarith [(abs_le.mp hj).1]
  have hrow : 0 < LambertDigits.Pisot.Transfer.activeRowsValue d n j := by
    change (0 : ℤ) < (LambertDigits.Foundations.Entropy.Roughness.ceilIndex d n : ℤ) + j
    exact_mod_cast hrowR
  refine ⟨hrow, ?_⟩
  have hcast : ((LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat : ℝ) =
      (LambertDigits.Foundations.Entropy.Roughness.ceilIndex d n : ℝ) + (j : ℝ) := by
    have hc := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hrow.le)
    simpa only [LambertDigits.Pisot.Transfer.activeRowsValue, Int.cast_add, Int.cast_natCast] using hc
  rw [hcast]
  linarith [(abs_le.mp hj).2, (sqrt_le_self_iff.mpr (Or.inr hN) : sqrt N ≤ N)]

/-- Paper: lem:Q (Lemma F.9), the positive signed cofactor and the
original source numerator agree exactly under the existing row map. -/
theorem realRowNumeratorNat {D d n s : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hns : Nat.ModEq (LambertDigits.Foundations.Entropy.frameworkModulus D) n s) (j : ℤ)
    (hrow : 0 ≤ LambertDigits.Pisot.Transfer.activeRowsValue d n j) :
    LambertDigits.Pisot.Transfer.signedArithmeticValue n (LambertDigits.Pisot.Transfer.activeRowsOffset d s j) =
      d * (LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat := by
  have hnum := LambertDigits.Pisot.Transfer.active_rows_offset_source_identity hd hdD hns j
  have hnum0 : 0 ≤ (n : ℤ) + LambertDigits.Pisot.Transfer.activeRowsOffset d s j := by
    rw [hnum]
    exact mul_nonneg (Int.natCast_nonneg d) hrow
  have he : (LambertDigits.Pisot.Transfer.signedArithmeticValue n
      (LambertDigits.Pisot.Transfer.activeRowsOffset d s j) : ℤ) =
      (d : ℤ) * ((LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat : ℤ) := by
    rw [LambertDigits.Pisot.Transfer.signed_arithmetic_value_cast hnum0, hnum,
      Int.toNat_of_nonneg hrow]
  exact_mod_cast he

/-- Paper: lem:Q (Lemma F.9), converting the positive cofactor to
Nat changes neither its square-divisibility event nor its source probability. -/
theorem realRowSquareProbabilityEq {N : ℝ} {D d : ℕ}
    (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N)
    (s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D)) (j : ℤ)
    (hrow : ∀ n ∈ probe N (LambertDigits.Foundations.Entropy.frameworkModulus D) s,
      0 ≤ LambertDigits.Pisot.Transfer.activeRowsValue d n j) :
    realRowSquareProbability N D d s.val j =
      (realAPSample N (LambertDigits.Foundations.Entropy.frameworkModulus D) s
        (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).expectation (fun n =>
          if ∃ p : ℕ, p.Prime ∧ D < p ∧
            p ^ 2 ∣ (LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat then 1 else 0) := by
  rw [realAPSampleExpectationClassMean]
  unfold realRowSquareProbability LambertDigits.Arithmetic.Model.classesMean
  congr 1
  apply sum_congr rfl
  intro n hn
  have he (p : ℕ) : (p : ℤ) ^ 2 ∣ LambertDigits.Pisot.Transfer.activeRowsValue d n j ↔
      p ^ 2 ∣ (LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat := by
    have hcast : ((LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat : ℤ) =
        LambertDigits.Pisot.Transfer.activeRowsValue d n j := Int.toNat_of_nonneg (hrow n hn)
    nth_rw 1 [← hcast]
    exact_mod_cast (Iff.rfl : p ^ 2 ∣ (LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat ↔
      p ^ 2 ∣ (LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat)
  simp_rw [he]

/-- Paper: lem:Q (Lemma F.9), the actual finite union estimate on
one original real AP class. Only the arithmetic argument bound X is a
natural cutoff; the scale N and its normalization are unchanged. -/
theorem realRowLargeSquareMassLe {N : ℝ} {D d X : ℕ}
    (hD : 0 < D) (hd : 0 < d) (hdD : d ≤ D)
    (hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus D : ℝ) ≤ N)
    (s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus D)) (j : ℤ)
    (hrow : ∀ n ∈ probe N (LambertDigits.Foundations.Entropy.frameworkModulus D) s,
      0 < LambertDigits.Pisot.Transfer.activeRowsValue d n j ∧
      (LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat ≤ X) :
    (realAPSample N (LambertDigits.Foundations.Entropy.frameworkModulus D) s
      (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN).expectation (fun n =>
        if ∃ p : ℕ, p.Prime ∧ D < p ∧
          p ^ 2 ∣ (LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat then 1 else 0) ≤
      1 / (D : ℝ) + 2 * (Nat.sqrt X : ℝ) /
        (probe N (LambertDigits.Foundations.Entropy.frameworkModulus D) s).card := by
  let Q := LambertDigits.Foundations.Entropy.frameworkModulus D
  let S := realAPSample N Q s (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN
  let P := (Ioc D (Nat.sqrt X)).filter Nat.Prime
  let t := LambertDigits.Pisot.Transfer.activeRowsOffset d s.val j
  let f := fun n => LambertDigits.Pisot.Transfer.signedArithmeticValue n t
  have hnum (n : ℕ) (hn : n ∈ S.s) :
      f n = d * (LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat :=
    realRowNumeratorNat hd hdD (mem_filter.mp hn).2 j (hrow n hn).1.le
  have hnum0 (n : ℕ) (hn : n ∈ probe N Q s) : 0 ≤ (n : ℤ) + t := by
    rw [LambertDigits.Pisot.Transfer.active_rows_offset_source_identity hd hdD (mem_filter.mp hn).2 j]
    exact mul_nonneg (Int.natCast_nonneg d) (hrow n hn).1.le
  have hpoint (n : ℕ) (hn : n ∈ S.s) :
      (if ∃ p : ℕ, p.Prime ∧ D < p ∧
        p ^ 2 ∣ (LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat then (1 : ℝ) else 0) ≤
      ∑ p ∈ P, if p ^ 2 ∣ f n then (1 : ℝ) else 0 := by
    split_ifs with he
    · obtain ⟨p, hp, hpD, hdiv⟩ := he
      have hval0 : 0 < (LambertDigits.Pisot.Transfer.activeRowsValue d n j).toNat := by
        have := (hrow n hn).1
        omega
      have hbound : p ≤ Nat.sqrt X := Nat.le_sqrt'.mpr
        ((Nat.le_of_dvd hval0 hdiv).trans (hrow n hn).2)
      have hpP : p ∈ P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpD, hbound⟩, hp⟩
      have hdiv' : p ^ 2 ∣ f n := by
        rw [hnum n hn]
        exact dvd_mul_of_dvd_right hdiv d
      have hs := single_le_sum (f := fun q : ℕ => if q ^ 2 ∣ f n then (1 : ℝ) else 0)
        (fun q _ => by split_ifs <;> norm_num) hpP
      simpa only [if_pos hdiv'] using hs
    · exact sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hmean := sum_le_sum (fun n hn =>
    mul_le_mul_of_nonneg_left (hpoint n hn) (S.w_nonneg n hn))
  change S.expectation _ ≤ S.expectation (fun n =>
    ∑ p ∈ P, if p ^ 2 ∣ f n then (1 : ℝ) else 0) at hmean
  rw [S.expectation_finset_sum_exact] at hmean
  have hsingle (p : ℕ) (hp : p ∈ P) :
      S.expectation (fun n => if p ^ 2 ∣ f n then (1 : ℝ) else 0) ≤
        1 / (p : ℝ) ^ 2 + 2 / (probe N Q s).card := by
    obtain ⟨hpI, hpprime⟩ := mem_filter.mp hp
    have hcop : Q.Coprime p :=
      (LambertDigits.Pisot.Transfer.prime_coprime_framework_modulus hpprime (mem_Ioc.mp hpI).1).symm
    rw [← S.arithmeticDivisibilityMass_eq_indicator]
    simpa only [Nat.cast_pow] using realAPSignedDivisibilityMassLeCoprime
      (LambertDigits.Foundations.Entropy.framework_modulus_pos D) hN (pow_pos hpprime.pos 2)
      (hcop.pow_right 2) s t hnum0
  have htail : (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 1 / (D : ℝ) := by
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (LambertDigits.Arithmetic.Model.inverse_square_tail_le hD _)
  have hcard : (P.card : ℝ) ≤ Nat.sqrt X := by
    have hnat : P.card ≤ Nat.sqrt X :=
      (card_le_card (filter_subset _ _)).trans (by simp only [Nat.card_Ioc]; omega)
    exact_mod_cast hnat
  apply hmean.trans
  apply (sum_le_sum hsingle).trans
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  calc
    _ ≤ 1 / (D : ℝ) + (Nat.sqrt X : ℝ) *
        (2 / (probe N Q s).card) := add_le_add htail
      (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = _ := by ring

end LambertDigits.Foundations.Analytic
