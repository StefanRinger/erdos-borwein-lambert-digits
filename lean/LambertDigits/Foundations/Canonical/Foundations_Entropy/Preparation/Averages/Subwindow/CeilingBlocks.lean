import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.IntervalComparison

/-! # Exact blocks for the ceiling map

For an integer `d>0`, the integers with `ceil(n/d)=m` are exactly
`d*m, d*m-1,..., d*m-(d-1)`. Complete blocks therefore push the uniform
integer law to the uniform quotient law, as required in Theorem.
-/

open Finset

namespace LambertDigits.Averages

/-- The integer in a ceiling block with quotient `m` and remainder `r`. -/
def ceilBlockMap (d : ℕ) (p : ℤ × Fin d) : ℤ := (d : ℤ) * p.1 - p.2.val

/-- Every member of the explicit ceiling block has the prescribed quotient. -/
theorem ceil_ceilBlockMap {d : ℕ} (hd : 0 < d) (m : ℤ) (r : Fin d) :
    ⌈(ceilBlockMap d (m, r) : ℝ) / d⌉ = m := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hr0 : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
  have hrd : (r.val : ℝ) < d := by exact_mod_cast r.isLt
  apply Int.ceil_eq_iff.mpr
  simp only [ceilBlockMap, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  constructor
  · rw [lt_div_iff₀ hdr]
    nlinarith
  · rw [div_le_iff₀ hdr]
    nlinarith

/-- Distinct quotient/remainder pairs give distinct integers. -/
theorem ceilBlockMap_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (ceilBlockMap d) := by
  rintro ⟨m, r⟩ ⟨n, s⟩ h
  have hmn := congrArg (fun z : ℤ => ⌈(z : ℝ) / d⌉) h
  rw [ceil_ceilBlockMap hd, ceil_ceilBlockMap hd] at hmn
  subst n
  have hrs : r = s := by
    apply Fin.ext
    have hval : (r.val : ℤ) = s.val := by
      dsimp only [ceilBlockMap] at h
      omega
    exact_mod_cast hval
  subst s
  rfl

/-- The ceiling remainder is a canonical element of `Fin d`. -/
noncomputable def ceilRemainder {d : ℕ} (hd : 0 < d) (n : ℤ) : Fin d :=
  ⟨((d : ℤ) * ⌈(n : ℝ) / d⌉ - n).toNat, by
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd
    have h₁ := (div_le_iff₀ hdr).mp (Int.le_ceil ((n : ℝ) / d))
    have h₂ := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((n : ℝ) / d)) hdr
    have h₃ : ((d : ℤ) * ⌈(n : ℝ) / d⌉ - n : ℤ) < d := by
      have hR : (d : ℝ) * ⌈(n : ℝ) / d⌉ - n < d := by
        nlinarith [div_mul_cancel₀ (n : ℝ) hdr.ne']
      exact_mod_cast hR
    have h₄ : (0 : ℤ) ≤ (d : ℤ) * ⌈(n : ℝ) / d⌉ - n := by
      have hR : (0 : ℝ) ≤ (d : ℝ) * ⌈(n : ℝ) / d⌉ - n := by nlinarith
      exact_mod_cast hR
    omega⟩

/-- Quotient and ceiling remainder reconstruct the original integer exactly. -/
theorem ceilBlockMap_ceilRemainder {d : ℕ} (hd : 0 < d) (n : ℤ) :
    ceilBlockMap d (⌈(n : ℝ) / d⌉, ceilRemainder hd n) = n := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ := (div_le_iff₀ hdr).mp (Int.le_ceil ((n : ℝ) / d))
  have h₄ : (0 : ℤ) ≤ (d : ℤ) * ⌈(n : ℝ) / d⌉ - n := by
    have hR : (0 : ℝ) ≤ (d : ℝ) * ⌈(n : ℝ) / d⌉ - n := by nlinarith
    exact_mod_cast hR
  simp only [ceilBlockMap, ceilRemainder, Int.toNat_of_nonneg h₄]
  ring

/-- A consecutive family of complete ceiling blocks is exactly an integer interval. -/
theorem image_ceilBlocks {d : ℕ} (hd : 0 < d) (a b : ℤ) :
    ((Ico (a + 1) (b + 1)) ×ˢ (univ : Finset (Fin d))).image (ceilBlockMap d) =
      Ico ((d : ℤ) * a + 1) ((d : ℤ) * b + 1) := by
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  ext n
  constructor
  · intro hn
    obtain ⟨⟨m, r⟩, hp, rfl⟩ := mem_image.mp hn
    have hm := mem_Ico.mp (mem_product.mp hp).1
    have hr0 : (0 : ℤ) ≤ r.val := by positivity
    have hrd : (r.val : ℤ) < d := by exact_mod_cast r.isLt
    apply mem_Ico.mpr
    dsimp only [ceilBlockMap]
    constructor <;> nlinarith
  · intro hn
    have hn' := mem_Ico.mp hn
    apply mem_image.mpr
    refine ⟨(⌈(n : ℝ) / d⌉, ceilRemainder hd n), ?_, ceilBlockMap_ceilRemainder hd n⟩
    apply mem_product.mpr
    refine ⟨mem_Ico.mpr ⟨?_, ?_⟩, mem_univ _⟩
    · have hna : (a : ℝ) < (n : ℝ) / d := by
        rw [lt_div_iff₀ hdR]
        exact_mod_cast (by nlinarith : a * (d : ℤ) < n)
      have hceil := Int.lt_ceil.mpr hna
      omega
    · have hnb : (n : ℝ) / d ≤ (b : ℝ) := by
        rw [div_le_iff₀ hdR]
        exact_mod_cast (by nlinarith : n ≤ b * (d : ℤ))
      have hceil := Int.ceil_le.mpr hnb
      omega

/-- Summing an observable over complete ceiling blocks repeats each quotient `d` times. -/
theorem sum_ceilBlocks {d : ℕ} (hd : 0 < d) (a b : ℤ) (F : ℤ → ℝ) :
    (∑ n ∈ Ico ((d : ℤ) * a + 1) ((d : ℤ) * b + 1), F ⌈(n : ℝ) / d⌉) =
      d * ∑ m ∈ Ico (a + 1) (b + 1), F m := by
  rw [← image_ceilBlocks hd, sum_image (fun _ _ _ _ h => ceilBlockMap_injective hd h),
    sum_product]
  simp only [ceil_ceilBlockMap hd, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sum]

/-- A positive number of complete ceiling blocks forms a nonempty interval. -/
theorem ceilBlock_interval_lt {d : ℕ} (hd : 0 < d) {a b : ℤ} (hab : a < b) :
    (d : ℤ) * a + 1 < (d : ℤ) * b + 1 := by
  have h := mul_lt_mul_of_pos_left hab (show (0 : ℤ) < d by exact_mod_cast hd)
  omega

/-- Uniform sampling on complete ceiling blocks gives the exact uniform quotient law. -/
theorem intervalSample_law_ceilBlocks {α : Type*} [DecidableEq α]
    {d : ℕ} (hd : 0 < d) (a b : ℤ) (hab : a < b) (X : ℤ → α) (v : α) :
    (intervalSample ((d : ℤ) * a + 1) ((d : ℤ) * b + 1)
      (ceilBlock_interval_lt hd hab)).law (fun n => X ⌈(n : ℝ) / d⌉) v =
        (intervalSample (a + 1) (b + 1) (by omega)).law X v := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  rw [intervalSample, intervalSample, Sample.uniformOn_law_eq_sum,
    Sample.uniformOn_law_eq_sum, sum_ceilBlocks hd a b (fun m => if X m = v then 1 else 0),
    card_Ico_real _ _ (ceilBlock_interval_lt hd hab).le,
    card_Ico_real _ _ (by omega : a + 1 ≤ b + 1)]
  push_cast
  have hgap : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr habR.ne'
  have hden : (d : ℝ) * b + 1 - (d * a + 1) = d * ((b : ℝ) - a) := by ring
  rw [hden, show (b : ℝ) + 1 - ((a : ℝ) + 1) = b - a by ring]
  field_simp

end LambertDigits.Averages
