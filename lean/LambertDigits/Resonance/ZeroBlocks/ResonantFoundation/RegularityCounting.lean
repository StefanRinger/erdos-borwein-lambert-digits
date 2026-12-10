import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.APAverage
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallProfile
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.BArithmeticData
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Global exceptional-divisibility counts without a conditional AP loss

For n in (N,2N] and j <= N, translation injects the exceptional set into
the positive multiples up to 3N. The exact floor count gives 3/d after
normalization. There is no spurious +1 per prime and no assumed exception
probability on individual residue classes.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem shifted_divisibility_fraction_le {N j d : ℕ}
    (hN : 0 < N) (hj : j ≤ N) (hd : 0 < d) :
    ((((Ioc N (2 * N)).filter (fun n => d ∣ n + j)).card : ℝ) / N) ≤ 3 / (d : ℝ) := by
  let S := (Ioc N (2 * N)).filter (fun n => d ∣ n + j)
  let T := (Ioc 0 (3 * N)).filter (fun m => d ∣ m)
  have hsub : S.image (fun n => n + j) ⊆ T := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hnI, hdn⟩ := mem_filter.mp hn
    have hnB := mem_Ioc.mp hnI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hdn⟩
  have hinj : Function.Injective (fun n : ℕ => n + j) := fun n m h => Nat.add_right_cancel h
  have hc : S.card ≤ T.card := by
    rw [← card_image_of_injective S hinj]
    exact card_le_card hsub
  change S.card ≤ ((Ioc 0 (3 * N)).filter (fun m => d ∣ m)).card at hc
  rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
  have hcr : (S.card : ℝ) ≤ (3 * (N : ℝ)) / d := by
    calc
      _ ≤ ((3 * N / d : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ _ := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        (Nat.cast_div_le (m := 3 * N) (n := d) : ((3 * N / d : ℕ) : ℝ) ≤ (3 * N : ℕ) / (d : ℝ))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  change (S.card : ℝ) / N ≤ _
  calc
    _ ≤ (3 * (N : ℝ) / d) / N := div_le_div_of_nonneg_right hcr hNr.le
    _ = _ := by field_simp

theorem divisibility_union_fraction_le {N : ℕ} (hN : 0 < N)
    (J P : Finset ℕ) (d : ℕ → ℕ) (hJ : ∀ j ∈ J, j ≤ N)
    (hd : ∀ p ∈ P, 0 < d p) :
    ((((Ioc N (2 * N)).filter (fun n => ∃ j ∈ J, ∃ p ∈ P, d p ∣ n + j)).card : ℝ) / N) ≤
      3 * (J.card : ℝ) * (∑ p ∈ P, 1 / (d p : ℝ)) := by
  let S := (Ioc N (2 * N)).filter (fun n => ∃ j ∈ J, ∃ p ∈ P, d p ∣ n + j)
  let U := fun j p => (Ioc N (2 * N)).filter (fun n => d p ∣ n + j)
  have heq : S = J.biUnion (fun j => P.biUnion (U j)) := by
    ext n
    simp only [S, U, mem_filter, mem_biUnion]
    tauto
  have hc : S.card ≤ ∑ j ∈ J, ∑ p ∈ P, (U j p).card := by
    rw [heq]
    apply card_biUnion_le.trans
    exact sum_le_sum fun j hj => card_biUnion_le
  have hcr : (S.card : ℝ) ≤ ∑ j ∈ J, ∑ p ∈ P, ((U j p).card : ℝ) := by
    exact_mod_cast hc
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  change (S.card : ℝ) / N ≤ _
  calc
    _ ≤ (∑ j ∈ J, ∑ p ∈ P, ((U j p).card : ℝ)) / N := div_le_div_of_nonneg_right hcr hNr
    _ = ∑ j ∈ J, ∑ p ∈ P, ((U j p).card : ℝ) / N := by simp only [sum_div]
    _ ≤ ∑ _j ∈ J, ∑ p ∈ P, 3 / (d p : ℝ) := by
      apply sum_le_sum
      intro j hj
      exact sum_le_sum fun p hp => shifted_divisibility_fraction_le hN (hJ j hj) (hd p hp)
    _ = _ := by
      simp only [div_eq_mul_inv, one_mul, ← mul_sum, sum_const, nsmul_eq_mul]
      ring

theorem not_regularAbove_iff_square {m T : ℕ} (hm : m ≠ 0) :
    ¬regularAbove m T ↔ ∃ p ∈ m.primeFactors, T < p ∧ p ^ 2 ∣ m := by
  constructor
  · intro h
    unfold regularAbove at h
    push Not at h
    obtain ⟨p, hp, hT, hne⟩ := h
    have hprime := (Nat.mem_primeFactors_of_ne_zero hm).mp hp |>.1
    have hpos : 1 ≤ m.factorization p := hprime.dvd_iff_one_le_factorization hm |>.mp
      ((Nat.mem_primeFactors_of_ne_zero hm).mp hp).2
    exact ⟨p, hp, hT, (hprime.pow_dvd_iff_le_factorization hm).mpr (by omega)⟩
  · rintro ⟨p, hp, hT, hsq⟩ hreg
    have hprime := (Nat.mem_primeFactors_of_ne_zero hm).mp hp |>.1
    have hv := (hprime.pow_dvd_iff_le_factorization hm).mp hsq
    rw [hreg p hp hT] at hv
    omega

theorem regularity_exception_fraction_le {N : ℕ} (hN : 0 < N)
    (T : ℕ) (J : Finset ℕ) (e : ℕ → ℕ) (hJ : ∀ j ∈ J, j ≤ N) :
    dyadicMean N (fun n => if ¬bRegular T e J n then 1 else 0) ≤
      3 * (J.card : ℝ) *
        ((∑ p ∈ middleWindow T (3 * N), 1 / (p : ℝ) ^ 2) +
          ∑ p ∈ smallPrimeWindow T, 1 / ((p ^ e p : ℕ) : ℝ)) := by
  let A := (Ioc N (2 * N)).filter (fun n => ¬bRegular T e J n)
  let S := (Ioc N (2 * N)).filter
    (fun n => ∃ j ∈ J, ∃ p ∈ middleWindow T (3 * N), p ^ 2 ∣ n + j)
  let U := (Ioc N (2 * N)).filter
    (fun n => ∃ j ∈ J, ∃ p ∈ smallPrimeWindow T, p ^ e p ∣ n + j)
  have hsub : A ⊆ S ∪ U := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnI, hbad⟩
    unfold bRegular at hbad
    push Not at hbad
    obtain ⟨j, hj, hbad⟩ := hbad
    have hnB := mem_Ioc.mp hnI
    have hjN := hJ j hj
    have hnj : n + j ≠ 0 := by omega
    by_cases hs : ¬regularAbove (n + j) T
    · obtain ⟨p, hp, hpT, hsq⟩ := (not_regularAbove_iff_square hnj).mp hs
      have hpf := (Nat.mem_primeFactors_of_ne_zero hnj).mp hp
      have hple : p ≤ n + j := Nat.le_of_dvd (by omega) hpf.2
      have hpW : p ∈ middleWindow T (3 * N) :=
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpT, by omega⟩, hpf.1⟩
      exact mem_union_left _ (mem_filter.mpr ⟨hnI, j, hj, p, hpW, hsq⟩)
    · have hu := hbad (not_not.mp hs)
      unfold NoSmallOverflow at hu
      push Not at hu
      obtain ⟨p, hp, hdiv⟩ := hu
      exact mem_union_right _ (mem_filter.mpr ⟨hnI, j, hj, p, hp, hdiv⟩)
  have hc : (A.card : ℝ) ≤ (S.card : ℝ) + (U.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le S U)
  have hs := divisibility_union_fraction_le hN J (middleWindow T (3 * N))
    (fun p => p ^ 2) hJ (fun p hp => pow_pos (middleWindow_prime hp).pos _)
  have hu := divisibility_union_fraction_le hN J (smallPrimeWindow T)
    (fun p => p ^ e p) hJ (fun p hp => pow_pos (mem_smallPrimeWindow.mp hp).1.pos _)
  have hm : dyadicMean N (fun n => if ¬bRegular T e J n then (1 : ℝ) else 0) =
      (A.card : ℝ) / N := by
    unfold dyadicMean
    rw [← sum_filter]
    simp only [A, sum_const, nsmul_eq_mul, mul_one]
  rw [hm]
  have hsum := div_le_div_of_nonneg_right hc (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  change (S.card : ℝ) / N ≤ _ at hs
  change (U.card : ℝ) / N ≤ _ at hu
  simp only [Nat.cast_pow] at hs
  rw [add_div] at hsum
  linarith

private theorem finite_inv_sq_tail {T U : ℕ} (hT : 0 < T) (hTU : T ≤ U) :
    (∑ p ∈ Ioc T U, ((p : ℝ) ^ 2)⁻¹) ≤ (T : ℝ)⁻¹ - (U : ℝ)⁻¹ := by
  refine Nat.le_induction ?_ ?_ U hTU
  · simp
  intro n hn ih
  rw [sum_Ioc_succ_top hn]
  grw [ih]
  push_cast
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hT.trans_le hn
  field_simp
  linarith

theorem prime_square_tail_le {T z : ℕ} (hT : 0 < T) :
    (∑ p ∈ middleWindow T z, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (T : ℝ) := by
  have hsub : middleWindow T z ⊆ Ioc T (max T z) := by
    intro p hp
    have h := mem_Ioc.mp (mem_filter.mp hp).1
    exact mem_Ioc.mpr ⟨h.1, h.2.trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ p ∈ Ioc T (max T z), (1 : ℝ) / (p : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p hp hnot => by positivity)
    _ ≤ (T : ℝ)⁻¹ - ((max T z : ℕ) : ℝ)⁻¹ := by
      simpa only [one_div] using
        (finite_inv_sq_tail hT (le_max_left T z))
    _ ≤ _ := by
      have h : (0 : ℝ) ≤ ((max T z : ℕ) : ℝ)⁻¹ := by positivity
      simpa [one_div] using sub_le_self (T : ℝ)⁻¹ h

theorem smallPrimeWindow_card_le (T : ℕ) : (smallPrimeWindow T).card ≤ T := by
  have h := card_filter_le (Ioc 0 T) Nat.Prime
  simpa [smallPrimeWindow, middleWindow] using h

theorem small_overflow_mass_le {T W : ℕ} (hW : 0 < W) (e : ℕ → ℕ)
    (he : ∀ p ∈ smallPrimeWindow T, W ≤ p ^ e p) :
    (∑ p ∈ smallPrimeWindow T, (1 : ℝ) / ((p ^ e p : ℕ) : ℝ)) ≤ (T : ℝ) / W := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  calc
    _ ≤ ∑ _p ∈ smallPrimeWindow T, (1 : ℝ) / W := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hWr (by exact_mod_cast he p hp)
    _ = ((smallPrimeWindow T).card : ℝ) / W := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast smallPrimeWindow_card_le T) hWr.le

theorem regularity_exception_simple_bound {N T W : ℕ}
    (hN : 0 < N) (hT : 0 < T) (hW : 0 < W)
    (J : Finset ℕ) (e : ℕ → ℕ) (hJ : ∀ j ∈ J, j ≤ N)
    (he : ∀ p ∈ smallPrimeWindow T, W ≤ p ^ e p) :
    dyadicMean N (fun n => if ¬bRegular T e J n then 1 else 0) ≤
      3 * (J.card : ℝ) * (1 / (T : ℝ) + (T : ℝ) / W) := by
  apply (regularity_exception_fraction_le hN T J e hJ).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (prime_square_tail_le hT) (small_overflow_mass_le hW e he)

end LambertDigits.Digits.Foundation.Resonant
