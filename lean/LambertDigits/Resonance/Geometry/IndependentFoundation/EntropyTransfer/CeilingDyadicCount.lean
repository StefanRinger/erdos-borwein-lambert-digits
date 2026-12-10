import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.DyadicScaleEntropy
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Genuine ceiling dilation and exact finite fibers

The dilation is literally the real ceiling `ceil(n/d)`. Complete blocks
have exactly `d` points per quotient. Replacing `(N,2N]` by the complete
blocks based at `d*(N/d)` costs at most `2*(N%d)` in every bounded count;
normalization costs at most `3*d/N` in every atom probability.
-/

open Finset Real
open scoped Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

/-- The actual ceiling map, not an abstract quotient surrogate. -/
def ceilIndex (d n : ℕ) : ℕ := ⌈(n : ℝ) / d⌉₊

def ceilBlockNat (d : ℕ) (p : ℕ × Fin d) : ℕ := d * p.1 - p.2.val

theorem ceilBlockNat_positive {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (r : Fin d) :
    0 < ceilBlockNat d (m,r) := by
  have hdm : d ≤ d*m := by simpa using Nat.mul_le_mul_left d hm
  have hr := r.isLt
  dsimp [ceilBlockNat]
  omega

theorem ceilIndex_ceilBlockNat {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (r : Fin d) :
    ceilIndex d (ceilBlockNat d (m,r)) = m := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdm : d ≤ d*m := by simpa using Nat.mul_le_mul_left d hm
  have hrle : r.val ≤ d*m := (Nat.le_of_lt r.isLt).trans hdm
  have hrR : (r.val : ℝ) < d := by exact_mod_cast r.isLt
  unfold ceilIndex ceilBlockNat
  apply (Nat.ceil_eq_iff hm.ne').mpr
  rw [Nat.cast_sub hrle, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  constructor
  · rw [lt_div_iff₀ hdR]
    nlinarith
  · rw [div_le_iff₀ hdR]
    have hr0 : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
    nlinarith

theorem ceilBlockNat_injOn {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    Set.InjOn (ceilBlockNat d) (↑((Ioc a b) ×ˢ (univ : Finset (Fin d))) : Set (ℕ × Fin d)) := by
  rintro ⟨m,r⟩ hm ⟨n,s⟩ hn h
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp (mem_product.mp hm).1).1
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp (mem_product.mp hn).1).1
  have hmn := congrArg (ceilIndex d) h
  rw [ceilIndex_ceilBlockNat hd hm0, ceilIndex_ceilBlockNat hd hn0] at hmn
  subst n
  have hdm : d ≤ d*m := by simpa using Nat.mul_le_mul_left d hm0
  have hrs : r = s := by
    apply Fin.ext
    have hr := r.isLt
    have hs := s.isLt
    dsimp [ceilBlockNat] at h
    omega
  subst s
  rfl

theorem image_ceilBlocks_nat {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    (((Ioc a b) ×ˢ (univ : Finset (Fin d))).image (ceilBlockNat d)) = Ioc (d*a) (d*b) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  ext n
  constructor
  · intro hn
    obtain ⟨⟨m,r⟩, hp, rfl⟩ := mem_image.mp hn
    have hm := mem_Ioc.mp (mem_product.mp hp).1
    have hr := r.isLt
    have hdam : d*a+d ≤ d*m := by
      simpa only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left d (Nat.succ_le_of_lt hm.1)
    have hdmb : d*m ≤ d*b := Nat.mul_le_mul_left d hm.2
    exact mem_Ioc.mpr ⟨by dsimp [ceilBlockNat]; omega, by dsimp [ceilBlockNat]; omega⟩
  · intro hn
    have hn' := mem_Ioc.mp hn
    let m := ceilIndex d n
    have hm : a < m ∧ m ≤ b := by
      constructor
      · apply Nat.lt_ceil.mpr
        rw [lt_div_iff₀ hdR]
        exact_mod_cast (by simpa only [Nat.mul_comm] using hn'.1 : a*d < n)
      · apply Nat.ceil_le.mpr
        rw [div_le_iff₀ hdR]
        exact_mod_cast (by simpa only [Nat.mul_comm] using hn'.2 : n ≤ b*d)
    have hndm : n ≤ d*m := by
      have hc := Nat.le_ceil ((n : ℝ)/d)
      have hmul := (div_le_iff₀ hdR).mp hc
      dsimp [m, ceilIndex]
      exact_mod_cast (by nlinarith : (n : ℝ) ≤ d * ⌈(n : ℝ)/d⌉₊)
    have hdmlt : d*m < n+d := by
      have hc := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hdR.le)
      have hmul := mul_lt_mul_of_pos_right hc hdR
      have hcancel := div_mul_cancel₀ (n : ℝ) hdR.ne'
      have hr : (d : ℝ) * m < n+d := by
        dsimp [m, ceilIndex]
        nlinarith
      exact_mod_cast hr
    let r : Fin d := ⟨d*m-n, by omega⟩
    apply mem_image.mpr
    refine ⟨(m,r), mem_product.mpr ⟨mem_Ioc.mpr hm, mem_univ _⟩, ?_⟩
    dsimp [ceilBlockNat, r]
    omega

/-- Summing over complete fibers repeats each actual quotient exactly `d` times. -/
theorem sum_ceilBlocks_nat {d : ℕ} (hd : 0 < d) (a b : ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ Ioc (d*a) (d*b), F (ceilIndex d n)) =
      d * ∑ m ∈ Ioc a b, F m := by
  rw [← image_ceilBlocks_nat hd, sum_image (ceilBlockNat_injOn hd a b), sum_product]
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hm).1
  simp only [ceilIndex_ceilBlockNat hd hm0, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- The unnormalized boundary loss is twice the endpoint displacement. -/
theorem abs_dyadicSum_sub_le (F : ℕ → ℝ)
    (hF0 : ∀ n, 0 ≤ F n) (hF1 : ∀ n, F n ≤ 1)
    {K N : ℕ} (hKN : K ≤ N) :
    |(∑ n ∈ Ioc N (2*N), F n) - ∑ n ∈ Ioc K (2*K), F n| ≤ 2 * ((N : ℝ)-K) := by
  let s := Ioc N (2*N)
  let t := Ioc K (2*K)
  have hs : s \ t ⊆ Ioc (2*K) (2*N) := by
    intro n hn
    simp only [s, t, mem_sdiff, mem_Ioc, not_and] at hn
    exact mem_Ioc.mpr ⟨by omega, hn.1.2⟩
  have ht : t \ s ⊆ Ioc K N := by
    intro n hn
    simp only [s, t, mem_sdiff, mem_Ioc, not_and] at hn
    exact mem_Ioc.mpr ⟨hn.1.1, by omega⟩
  have hsum0 (u : Finset ℕ) : 0 ≤ ∑ n ∈ u, F n := sum_nonneg fun n _ => hF0 n
  have hsum1 (u : Finset ℕ) : (∑ n ∈ u, F n) ≤ (u.card : ℝ) := by
    calc _ ≤ ∑ _n ∈ u, (1 : ℝ) := sum_le_sum fun n _ => hF1 n
      _ = _ := by simp
  have hcS : ((s \ t).card : ℝ) ≤ 2*((N : ℝ)-K) := by
    have hh : ((s \ t).card : ℝ) ≤ (Ioc (2*K) (2*N)).card := by
      exact_mod_cast card_le_card hs
    simpa only [Nat.card_Ioc, Nat.cast_sub (by omega : 2*K ≤ 2*N),
      Nat.cast_mul, Nat.cast_ofNat, mul_sub] using hh
  have hcT : ((t \ s).card : ℝ) ≤ (N : ℝ)-K := by
    have hh : ((t \ s).card : ℝ) ≤ (Ioc K N).card := by exact_mod_cast card_le_card ht
    simpa only [Nat.card_Ioc, Nat.cast_sub hKN] using hh
  change |(∑ n ∈ s, F n) - ∑ n ∈ t, F n| ≤ _
  rw [← sum_sdiff_sub_sum_sdiff]
  have hgap : (0 : ℝ) ≤ N-K := by
    have hh : (K : ℝ) ≤ N := by exact_mod_cast hKN
    linarith
  exact abs_le.mpr ⟨by linarith [hsum0 (s\t), hsum1 (t\s)],
    by linarith [hsum1 (s\t), hsum0 (t\s)]⟩

/-- The complete-block boundary cost is literally at most `2*(N%d)`. -/
theorem abs_ceil_dyadicSum_sub_le {d : ℕ} (hd : 0 < d) (N : ℕ)
    (F : ℕ → ℝ) (hF0 : ∀ n, 0 ≤ F n) (hF1 : ∀ n, F n ≤ 1) :
    |(∑ n ∈ Ioc N (2*N), F (ceilIndex d n)) -
      (d : ℝ) * ∑ m ∈ Ioc (N/d) (2*(N/d)), F m| ≤ 2 * (N%d : ℕ) := by
  have hKN : d*(N/d) ≤ N := Nat.mul_div_le N d
  have hsum := abs_dyadicSum_sub_le (fun n => F (ceilIndex d n))
    (fun n => hF0 _) (fun n => hF1 _) hKN
  have heq : 2*(d*(N/d)) = d*(2*(N/d)) := by ring
  rw [heq, sum_ceilBlocks_nat hd] at hsum
  have hdecomp := Nat.mod_add_div N d
  have hgap : (N : ℝ) - (d*(N/d) : ℕ) = (N%d : ℕ) := by
    have hh : (N%d : ℕ) + (d : ℝ)*(N/d : ℕ) = N := by exact_mod_cast hdecomp
    push_cast
    linarith
  simpa only [hgap] using hsum

theorem abs_ceil_dyadicMean_sub_le {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N)
    (F : ℕ → ℝ) (hF0 : ∀ n, 0 ≤ F n) (hF1 : ∀ n, F n ≤ 1) :
    |dyadicMean N (fun n => F (ceilIndex d n)) - dyadicMean (N/d) F| ≤
      3 * d / (N : ℝ) := by
  have hN : 0 < N := hd.trans_le hdN
  have hq : 0 < N/d := Nat.div_pos hdN hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hqR : (0 : ℝ) < (N/d : ℕ) := by exact_mod_cast hq
  let S := ∑ m ∈ Ioc (N/d) (2*(N/d)), F m
  let A := ∑ n ∈ Ioc N (2*N), F (ceilIndex d n)
  have hS0 : 0 ≤ S := sum_nonneg fun n _ => hF0 n
  have hS1 : S ≤ (N/d : ℕ) := by
    calc _ ≤ ∑ _m ∈ Ioc (N/d) (2*(N/d)), (1 : ℝ) := sum_le_sum fun m _ => hF1 m
      _ = _ := by simp; omega
  have hratio0 : 0 ≤ S/(N/d : ℕ) := div_nonneg hS0 hqR.le
  have hratio1 : S/(N/d : ℕ) ≤ 1 := (div_le_one hqR).mpr hS1
  have hraw := abs_ceil_dyadicSum_sub_le hd N F hF0 hF1
  have hdecomp : (d : ℝ)*(N/d : ℕ) + (N%d : ℕ) = N := by
    exact_mod_cast Nat.div_add_mod N d
  have heq : A/(N : ℝ)-S/(N/d : ℕ) =
      ((A-d*S) - (S/(N/d : ℕ))*(N%d : ℕ)) / N := by
    field_simp
    nlinarith [hdecomp]
  change |A/(N : ℝ)-S/(N/d : ℕ)| ≤ _
  rw [heq, abs_div, abs_of_pos hNR]
  apply div_le_div_of_nonneg_right _ hNR.le
  calc |(A-d*S) - (S/(N/d : ℕ))*(N%d : ℕ)|
      ≤ |A-d*S| + |(S/(N/d : ℕ))*(N%d : ℕ)| := abs_sub _ _
    _ ≤ 2*(N%d : ℕ) + (N%d : ℕ) := by
      apply add_le_add hraw
      rw [abs_of_nonneg (mul_nonneg hratio0 (Nat.cast_nonneg _))]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio1 (Nat.cast_nonneg _)
    _ ≤ 3*d := by
      have hrem : ((N%d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
      linarith

def ceilingDyadicLaw {α : Type*} [DecidableEq α]
    (X : ℕ → α) (d N : ℕ) : α → ℝ := dyadicLaw (fun n => X (ceilIndex d n)) N

def ceilingDyadicEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) (d N : ℕ) : ℝ := finiteEntropy (ceilingDyadicLaw X d N)

theorem abs_ceilingDyadicLaw_sub_le {α : Type*} [DecidableEq α]
    (X : ℕ → α) (a : α) {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    |ceilingDyadicLaw X d N a - dyadicLaw X (N/d) a| ≤ 3*d/(N : ℝ) := by
  simp only [ceilingDyadicLaw, dyadicLaw_eq_mean]
  exact abs_ceil_dyadicMean_sub_le hd hdN (fun n => if X n = a then 1 else 0)
    (fun n => by split <;> norm_num)
    (fun n => by split <;> norm_num)

end
end LambertDigits.Digits.Foundation.EntropyTransfer
