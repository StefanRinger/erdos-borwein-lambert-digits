import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.FiniteModel
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Geometric
import Mathlib.Data.Int.CardIntervalMod

/-! # Uniform residue counts on finite progressions

Lemma and Proposition use the error `1 / J` for each residue class on an
interval of `J` consecutive integers. The modulus is unrestricted. An invertible
affine change of residue gives the same estimate on arithmetic progressions.
-/

open Finset

namespace LambertDigits.Averages

/-- The number of integers in `[a,b)` in one residue class (Lemma, Proposition).
-/
noncomputable def residueCount (a b v : ℤ) (d : ℕ) : ℕ :=
  ((Ico a b).filter fun k => k ≡ v [ZMOD d]).card

/-- Each residue count differs from interval length divided by the modulus by at
most one. There is no upper bound on the modulus (Lemma, Proposition).
-/
theorem abs_residueCount_sub_div_le_one (a b v : ℤ) (hab : a ≤ b)
    (d : ℕ) (hd : 0 < d) :
    |(residueCount a b v d : ℝ) - ((b : ℝ) - a) / d| ≤ 1 := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hceil : ⌈((a : ℚ) - v) / d⌉ ≤ ⌈((b : ℚ) - v) / d⌉ :=
    Int.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast sub_le_sub_right hab v) hdq.le)
  have hc := Int.Ico_filter_modEq_card a b (r := (d : ℤ)) (by exact_mod_cast hd) v
  simp only [Int.cast_natCast] at hc
  rw [max_eq_left (sub_nonneg.mpr hceil)] at hc
  have hcq : (residueCount a b v d : ℚ) =
      (⌈((b : ℚ) - v) / d⌉ : ℚ) - ⌈((a : ℚ) - v) / d⌉ := by
    exact_mod_cast hc
  have hq : |(residueCount a b v d : ℚ) - ((b : ℚ) - a) / d| ≤ 1 := by
    rw [hcq, show ((b : ℚ) - a) / d = ((b : ℚ) - v) / d - ((a : ℚ) - v) / d by ring]
    have ha₀ := Int.le_ceil (((a : ℚ) - v) / d)
    have ha₁ := Int.ceil_lt_add_one (((a : ℚ) - v) / d)
    have hb₀ := Int.le_ceil (((b : ℚ) - v) / d)
    have hb₁ := Int.ceil_lt_add_one (((b : ℚ) - v) / d)
    exact le_of_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
  exact_mod_cast hq

/-- Real cardinality of a nonempty integer interval (Lemma, Proposition).
-/
theorem card_Ico_real (a b : ℤ) (hab : a ≤ b) :
    ((Ico a b).card : ℝ) = (b : ℝ) - a := by
  rw [Int.card_Ico]
  have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg (sub_nonneg.mpr hab))
  simpa only [Int.cast_natCast, Int.cast_sub] using h

/-- Uniform sample on a nonempty interval of consecutive integers, as used in
Lemma and Proposition.
-/
noncomputable def intervalSample (a b : ℤ) (hab : a < b) : Sample ℤ :=
  Sample.uniformOn (Ico a b) (nonempty_Ico.mpr hab)

/-- The law of an observable on a uniform finite sample is its relative fibre size
(Lemma, Proposition).
-/
theorem Sample.law_uniformOn {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (hs : s.Nonempty) (X : ι → α) (v : α) :
    (Sample.uniformOn s hs).law X v = ((s.filter fun i => X i = v).card : ℝ) / s.card := by
  simp only [Sample.law, Sample.uniformOn, sum_const, nsmul_eq_mul]
  ring

/-- Uniform integers have atomwise residue discrepancy at most reciprocal interval
length, for every positive modulus (Lemma, Proposition).
-/
theorem intervalSample_law_zmod (a b : ℤ) (hab : a < b) (d : ℕ) (hd : 0 < d)
    (v : ZMod d) :
    |(intervalSample a b hab).law (fun k => (k : ZMod d)) v - 1 / d| ≤
      1 / ((b : ℝ) - a) := by
  let : NeZero d := ⟨hd.ne'⟩
  have hJ : (0 : ℝ) < (b : ℝ) - a := by exact_mod_cast sub_pos.mpr hab
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hiff (k : ℤ) : (k : ZMod d) = v ↔ k ≡ (v.val : ℤ) [ZMOD d] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [intervalSample, Sample.law_uniformOn, card_Ico_real a b hab.le]
  simp_rw [hiff]
  change |(residueCount a b v.val d : ℝ) / ((b : ℝ) - a) - 1 / d| ≤ _
  calc
    |(residueCount a b v.val d : ℝ) / ((b : ℝ) - a) - 1 / d| =
        |((residueCount a b v.val d : ℝ) - ((b : ℝ) - a) / d) / ((b : ℝ) - a)| := by
      congr 1
      field_simp
    _ = |(residueCount a b v.val d : ℝ) - ((b : ℝ) - a) / d| / ((b : ℝ) - a) := by
      rw [abs_div, abs_of_pos hJ]
    _ ≤ 1 / ((b : ℝ) - a) :=
      div_le_div_of_nonneg_right (abs_residueCount_sub_div_le_one a b v.val hab.le d hd) hJ.le

/-- Invertible affine residue maps preserve the residue discrepancy of an integer
interval (Lemma, Proposition).
-/
theorem intervalSample_law_equiv_zmod (a b : ℤ) (hab : a < b) (d : ℕ) (hd : 0 < d)
    (e : ZMod d ≃ ZMod d) (v : ZMod d) :
    |(intervalSample a b hab).law (fun k => e (k : ZMod d)) v - 1 / d| ≤
      1 / ((b : ℝ) - a) := by
  have heq : (intervalSample a b hab).law (fun k => e (k : ZMod d)) v =
      (intervalSample a b hab).law (fun k => (k : ZMod d)) (e.symm v) := by
    simp only [Sample.law, ← e.eq_symm_apply]
  rw [heq]
  exact intervalSample_law_zmod a b hab d hd (e.symm v)

/-- Multiplication by a unit followed by translation is the affine residue
permutation used in Lemma and Proposition.
-/
noncomputable def affineResidueEquiv (L d : ℕ) (s : ℤ) (hcop : Nat.Coprime L d) :
    ZMod d ≃ ZMod d :=
  (ZMod.unitOfCoprime L hcop).mulLeft.trans (Equiv.addRight (s : ZMod d))

/-- Explicit formula for the affine residue permutation (Lemma, Proposition).
-/
@[simp] theorem affineResidueEquiv_apply (L d : ℕ) (s : ℤ) (hcop : Nat.Coprime L d)
    (k : ZMod d) : affineResidueEquiv L d s hcop k = (L : ZMod d) * k + s := rfl

/-- On the progression `L*k+s`, each residue class modulo any modulus coprime to
`L` has probability error at most `1/J`, where `J=b-a` (Lemma, Proposition).
-/
theorem intervalSample_law_affine_zmod (a b : ℤ) (hab : a < b) (L d : ℕ)
    (s : ℤ) (hd : 0 < d) (hcop : Nat.Coprime L d) (v : ZMod d) :
    |(intervalSample a b hab).law (fun k => (((L : ℤ) * k + s : ℤ) : ZMod d)) v - 1 / d| ≤
      1 / ((b : ℝ) - a) := by
  simpa only [affineResidueEquiv_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
    intervalSample_law_equiv_zmod a b hab d hd (affineResidueEquiv L d s hcop) v

/-- The divisibility-indicator form of the unrestricted progression discrepancy,
used for prime and prime-power events in Proposition.
-/
theorem intervalSample_mean_dvd (a b : ℤ) (hab : a < b) (L d : ℕ) (s : ℤ)
    (hd : 0 < d) (hcop : Nat.Coprime L d) :
    |(intervalSample a b hab).mean
        (fun k => if (d : ℤ) ∣ (L : ℤ) * k + s then 1 else 0) - 1 / d| ≤
      1 / ((b : ℝ) - a) := by
  simpa only [Sample.mean, Sample.law, ZMod.intCast_zmod_eq_zero_iff_dvd, sum_filter,
    mul_ite, mul_one, mul_zero] using
    intervalSample_law_affine_zmod a b hab L d s hd hcop 0

/-- Uniform progression averages differ from the complete residue average by at
most `1/J` times the residue `L¹` norm.
-/
theorem norm_intervalSample_affine_sub_uniformMean_le (a b : ℤ) (hab : a < b)
    (L d : ℕ) [NeZero d] (s : ℤ) (hcop : Nat.Coprime L d) (f : ZMod d → ℂ) :
    ‖(intervalSample a b hab).complexMean
        (fun k => f (((L : ℤ) * k + s : ℤ) : ZMod d)) - uniformMean f‖ ≤
      (1 / ((b : ℝ) - a)) * ∑ v, ‖f v‖ := by
  apply Sample.norm_complexMean_sub_uniformMean_le
  intro v
  simpa only [ZMod.card] using
    intervalSample_law_affine_zmod a b hab L d s (NeZero.pos d) hcop v

/-- Any bijective coding of residues preserves their discrepancy bound. This
permits different affine maps on distinct CRT coordinates in Proposition.
-/
theorem intervalSample_law_residueEquiv {α : Type*} [DecidableEq α]
    (a b : ℤ) (hab : a < b) (d : ℕ) (hd : 0 < d) (e : ZMod d ≃ α) (v : α) :
    |(intervalSample a b hab).law (fun k => e (k : ZMod d)) v - 1 / d| ≤
      1 / ((b : ℝ) - a) := by
  have heq : (intervalSample a b hab).law (fun k => e (k : ZMod d)) v =
      (intervalSample a b hab).law (fun k => (k : ZMod d)) (e.symm v) := by
    simp only [Sample.law, ← e.eq_symm_apply]
  rw [heq]
  exact intervalSample_law_zmod a b hab d hd (e.symm v)

/-- Two coprime divisibility events with independent affine coefficients have
joint probability `1/(mn)` up to `1/J`. No modulus bound is imposed.
-/
theorem intervalSample_mean_dvd_mul (a b : ℤ) (hab : a < b) (A B m n : ℕ) (c d : ℤ)
    (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    (hA : Nat.Coprime A m) (hB : Nat.Coprime B n) :
    |(intervalSample a b hab).mean (fun k =>
        (if (m : ℤ) ∣ (A : ℤ) * k + c then 1 else 0) *
        (if (n : ℤ) ∣ (B : ℤ) * k + d then 1 else 0)) - 1 / (m * n : ℕ)| ≤
      1 / ((b : ℝ) - a) := by
  let e : ZMod (m * n) ≃ ZMod m × ZMod n :=
    (ZMod.chineseRemainder hmn).toEquiv.trans
      ((affineResidueEquiv A m c hA).prodCongr (affineResidueEquiv B n d hB))
  have he (k : ℤ) : e (k : ZMod (m * n)) =
      ((((A : ℤ) * k + c : ℤ) : ZMod m), (((B : ℤ) * k + d : ℤ) : ZMod n)) := by
    have hc : ZMod.chineseRemainder hmn (k : ZMod (m * n)) =
        ((k : ZMod m), (k : ZMod n)) := map_intCast (ZMod.chineseRemainder hmn) k
    simp only [e, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
      hc, Equiv.prodCongr_apply, Prod.map_apply, affineResidueEquiv_apply, Int.cast_add,
      Int.cast_mul, Int.cast_natCast]
  have h := intervalSample_law_residueEquiv a b hab (m * n) (Nat.mul_pos hm hn) e (0, 0)
  have hmean : (intervalSample a b hab).law (fun k => e (k : ZMod (m * n))) (0, 0) =
      (intervalSample a b hab).mean (fun k =>
        (if (m : ℤ) ∣ (A : ℤ) * k + c then 1 else 0) *
        (if (n : ℤ) ∣ (B : ℤ) * k + d then 1 else 0)) := by
    simp only [Sample.law, Sample.mean, sum_filter, he, Prod.mk.injEq,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp_all
  rw [hmean] at h
  exact h

end LambertDigits.Averages
