import LambertDigits.Rates.Parry.ReferenceBlocks
import LambertDigits.Rates.Positions

/-! # Sharp Pinsker for the actual average of gapped block laws -/
noncomputable section
open Finset Real LambertDigits.Probability LambertDigits.Averages LambertDigits.Foundations.Entropy
open scoped Classical BigOperators
namespace LambertDigits.Rates.Parry

/-- Averaging the actual relative-entropy budgets preserves the sharp
Pinsker factor. The reference law is arbitrary. -/
theorem mean_kl_event_bound {α : Type*} [Fintype α] {n : ℕ} (hn : 0<n)
    (p : Fin n → Law α) (q : Law α)
    (hac : ∀ i, absoluteContinuous (p i).mass q.mass) {E : ℝ}
    (hb : ((∑ i, kl (p i).mass q.mass)/log 2)/(n:ℝ)≤E) (A : Finset α) :
    |(∑ i, ∑ a∈A, (p i).mass a)/(n:ℝ)-(∑ a∈A,q.mass a)| ≤ sqrt (log 2/2*E) := by
  have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hl : (0:ℝ)<log 2 := log_pos (by norm_num)
  let d : Fin n → ℝ := fun i => (∑ a∈A,(p i).mass a)-(∑ a∈A,q.mass a)
  have hs : 2*(∑ i,d i^2)≤∑ i,kl (p i).mass q.mass := by
    have hh := sum_le_sum (s:=(univ:Finset (Fin n)))
      (fun i _ => sharp_event_sq_le_kl (p i) q (hac i) A)
    simpa only [d,←mul_sum] using hh
  have hc := sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin n)) (fun _ => (1:ℝ)) d
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hc
  have hb' : (∑ i,kl (p i).mass q.mass)≤E*(n:ℝ)*log 2 :=
    (div_le_iff₀ hl).mp ((div_le_iff₀ hnR).mp hb)
  have hns := mul_le_mul_of_nonneg_left hs hnR.le
  have hnb := mul_le_mul_of_nonneg_left hb' hnR.le
  have he : (∑ i,∑ a∈A,(p i).mass a)/(n:ℝ)-(∑ a∈A,q.mass a)=
      (∑ i,d i)/(n:ℝ) := by
    dsimp only [d]
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  rw [he]
  apply le_sqrt_of_sq_le
  rw [sq_abs,div_pow]
  apply (div_le_iff₀ (pow_pos hnR 2)).mpr
  nlinarith only [hc,hns,hnb]

theorem mean_kl_word_bound {α : Type*} [Fintype α] {n : ℕ} (hn : 0<n)
    (p : Fin n → Law α) (q : Law α)
    (hac : ∀ i, absoluteContinuous (p i).mass q.mass) {E : ℝ}
    (hb : ((∑ i,kl (p i).mass q.mass)/log 2)/(n:ℝ)≤E) (w : α) :
    |(∑ i,(p i).mass w)/(n:ℝ)-q.mass w|≤sqrt (log 2/2*E) := by
  simpa only [sum_singleton] using mean_kl_event_bound hn p q hac hb {w}

/-- A mean of actual shifted dyadic observations differs from the
original observation by at most the largest shift boundary. -/
theorem dyadic_shift_mean_close {α : Type*} [DecidableEq α] {n ell : ℕ}
    (hn : 0<n) (k : Fin n → ℕ) (hk : ∀ i,k i≤ell)
    {Y : ℝ} (hY : 2≤Y) (X : ℕ→α) (w : α) :
    |((∑ i,(dyadicSample Y (by linarith)).law (fun m => X (m+k i)) w)/(n:ℝ))-
      (dyadicSample Y (by linarith)).law X w|≤2*(ell:ℝ)/Y := by
  have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hY0 : 0<Y := by linarith
  let S := dyadicSample Y (by linarith : 1≤Y)
  have he : ((∑ i,S.law (fun m => X (m+k i)) w)/(n:ℝ))-S.law X w=
      (∑ i,(S.law (fun m => X (m+k i)) w-S.law X w))/(n:ℝ) := by
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  change |((∑ i,S.law (fun m => X (m+k i)) w)/(n:ℝ))-S.law X w|≤_
  rw [he,abs_div,abs_of_pos hnR]
  apply (div_le_iff₀ hnR).mpr
  calc
    _ ≤ ∑ i,|S.law (fun m => X (m+k i)) w-S.law X w| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n,2*(ell:ℝ)/Y := by
      apply sum_le_sum
      intro i _
      have hki := hk i
      exact (dyadic_law_shift hY (k i) X w).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast (show 2*k i≤2*ell by omega)) hY0.le)
    _ = _ := by simp; ring

#print axioms mean_kl_event_bound
#print axioms dyadic_shift_mean_close
end LambertDigits.Rates.Parry
