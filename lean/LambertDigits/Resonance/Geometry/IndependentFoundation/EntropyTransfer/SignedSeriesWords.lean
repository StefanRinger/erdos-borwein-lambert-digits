import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APSeriesNormality
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.SignedSmallTailCode
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FarTailMean

/-!
# Actual signed integer coefficient-series words

The coefficient sequence is literally `Nat -> Int`. A finite integer
prefix is removed exactly, leaving the actual finite truncation plus
the untouched infinite signed tail. The index-zero term is an integer
and has no effect on any ordinary word. The resulting entropy transfer
uses one ternary carry per coordinate on a common absolute-tail event.

The prefix/summability algebra is adapted from `Resonant.Series` and
`ASeriesBuffer`, with integer rather than natural coefficients. Absolute
summability may be supplied through the actual natural absolute values;
the signed far tail is bounded by that literal nonnegative far tail.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset Real LambertDigits.Digits.Foundation.Resonant
open scoped Classical
noncomputable section

def signedSeriesValue (g : ℕ → ℤ) (B : ℕ) : ℝ :=
  ∑' n : ℕ, (g n : ℝ)/(B : ℝ)^n

/-- The positive-index series, with genuinely signed integer coefficients. -/
def integerCoefficientSeries (g : ℕ → ℤ) (B : ℕ) : ℝ :=
  ∑' n : ℕ, (g (n+1) : ℝ)/(B : ℝ)^(n+1)

def signedSeriesPrefix (g : ℕ → ℤ) (B N : ℕ) : ℤ :=
  ∑ n ∈ range (N+1), g n*(B : ℤ)^(N-n)

def signedSeriesTail (g : ℕ → ℤ) (B N : ℕ) : ℝ :=
  ∑' j : ℕ, (g (N+j+1) : ℝ)/(B : ℝ)^(j+1)

def signedTruncatedSeriesTail (g : ℕ → ℤ) (B n J : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 J, (g (n+j) : ℝ)/(B : ℝ)^j

def signedSeriesFarTail (g : ℕ → ℤ) (B n J : ℕ) : ℝ :=
  ∑' q : ℕ, (g (n+J+q+1) : ℝ)/(B : ℝ)^(J+q+1)

private theorem signed_scale_div_pow_le {b : ℝ} (hb : b ≠ 0)
    (N n : ℕ) (hn : n ≤ N) (x : ℝ) :
    b^N*(x/b^n) = x*b^(N-n) := by
  have hp : b^N = b^(N-n)*b^n := by rw [← pow_add,Nat.sub_add_cancel hn]
  rw [hp]
  field_simp

private theorem signed_scale_div_pow_add {b : ℝ} (hb : b ≠ 0)
    (N j : ℕ) (x : ℝ) : b^N*(x/b^(N+j)) = x/b^j := by
  rw [pow_add]
  field_simp

theorem summable_signedSeriesTail_terms {g : ℕ → ℤ} {B : ℕ} (hB : 2 ≤ B)
    (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n)) (N : ℕ) :
    Summable (fun j : ℕ => (g (N+j+1) : ℝ)/(B : ℝ)^(j+1)) := by
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have ht := (summable_nat_add_iff (N+1)).mpr hs
  apply (ht.mul_left ((B : ℝ)^N)).congr
  intro j
  rw [show j+(N+1) = N+(j+1) by omega]
  simpa only [Nat.add_assoc] using signed_scale_div_pow_add hb N (j+1) (g (N+(j+1)) : ℝ)

theorem scaled_signedSeriesValue_eq_prefix_add_tail {g : ℕ → ℤ} {B : ℕ}
    (hB : 2 ≤ B) (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n)) (N : ℕ) :
    (B : ℝ)^N*signedSeriesValue g B = (signedSeriesPrefix g B N : ℝ)+signedSeriesTail g B N := by
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have hsum : signedSeriesValue g B =
      (∑ n ∈ range (N+1), (g n : ℝ)/(B : ℝ)^n)+
        ∑' j : ℕ, (g (j+(N+1)) : ℝ)/(B : ℝ)^(j+(N+1)) :=
    (hs.sum_add_tsum_nat_add (N+1)).symm
  rw [hsum,mul_add]
  congr 1
  · rw [Finset.mul_sum]
    simp only [signedSeriesPrefix,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    apply sum_congr rfl
    intro n hn
    exact signed_scale_div_pow_le hb N n (by have := mem_range.mp hn; omega) _
  · rw [← tsum_mul_left]
    unfold signedSeriesTail
    apply tsum_congr
    intro j
    rw [show j+(N+1) = N+(j+1) by omega]
    simpa only [Nat.add_assoc] using signed_scale_div_pow_add hb N (j+1) (g (N+(j+1)) : ℝ)

theorem fract_scaled_signedSeriesValue_eq_fract_tail {g : ℕ → ℤ} {B : ℕ}
    (hB : 2 ≤ B) (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n)) (N : ℕ) :
    Int.fract ((B : ℝ)^N*signedSeriesValue g B) = Int.fract (signedSeriesTail g B N) := by
  rw [scaled_signedSeriesValue_eq_prefix_add_tail hB hs,Int.fract_intCast_add]

private theorem signed_sum_Ioc_zero_eq_range {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (J : ℕ) : (∑ j ∈ Ioc 0 J, f j) = ∑ q ∈ range J, f (q+1) := by
  have hset : Ioc 0 J = Ico 1 (J+1) := by ext n; simp only [mem_Ioc,mem_Ico]; omega
  rw [hset,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_right]
  apply sum_congr rfl
  intro q _
  congr 1
  omega

theorem signedSeriesTail_eq_truncated_add_far {g : ℕ → ℤ} {B : ℕ}
    (hB : 2 ≤ B) (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n)) (n J : ℕ) :
    signedSeriesTail g B n = signedTruncatedSeriesTail g B n J+signedSeriesFarTail g B n J := by
  have h := (summable_signedSeriesTail_terms hB hs n).sum_add_tsum_nat_add J
  unfold signedTruncatedSeriesTail
  rw [signed_sum_Ioc_zero_eq_range]
  simpa only [signedSeriesTail,signedSeriesFarTail,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    using h.symm

theorem signedSeriesValue_eq_zero_add_integerSeries {g : ℕ → ℤ} {B : ℕ}
    (hB : 2 ≤ B) (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n)) :
    signedSeriesValue g B = (g 0 : ℝ)+integerCoefficientSeries g B := by
  have h := scaled_signedSeriesValue_eq_prefix_add_tail hB hs 0
  simpa only [pow_zero,one_mul,signedSeriesPrefix,zero_add,sum_range_one,
    Nat.sub_self,mul_one,signedSeriesTail,integerCoefficientSeries] using h

theorem orbitWord_signedSeriesValue_eq_integerSeries {g : ℕ → ℤ} {B : ℕ}
    (hB : 2 ≤ B) (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n)) (L n : ℕ) :
    orbitWord (by omega : 0 < B) L (signedSeriesValue g B) n =
      orbitWord (by omega : 0 < B) L (integerCoefficientSeries g B) n := by
  apply Fin.ext
  change wordCode B L ((B : ℝ)^n*signedSeriesValue g B) =
    wordCode B L ((B : ℝ)^n*integerCoefficientSeries g B)
  rw [signedSeriesValue_eq_zero_add_integerSeries hB hs,mul_add]
  have hi : (B : ℝ)^n*(g 0 : ℝ) = (((B : ℤ)^n*g 0 : ℤ) : ℝ) := by push_cast; rfl
  rw [hi]
  simp only [wordCode,Int.fract_intCast_add]

/-- The actual signed series word, after removal of its integer prefix. -/
theorem orbitWord_integerSeries_eq_truncated_add_far {g : ℕ → ℤ} {B : ℕ}
    (hB : 2 ≤ B) (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n)) (L n J : ℕ) :
    orbitWord (by omega : 0 < B) L (integerCoefficientSeries g B) n =
      wordCodeFin (by omega : 0 < B) L
        (signedTruncatedSeriesTail g B n J+signedSeriesFarTail g B n J) := by
  rw [← orbitWord_signedSeriesValue_eq_integerSeries hB hs]
  apply Fin.ext
  change wordCode B L ((B : ℝ)^n*signedSeriesValue g B) =
    wordCode B L (signedTruncatedSeriesTail g B n J+signedSeriesFarTail g B n J)
  unfold wordCode
  rw [fract_scaled_signedSeriesValue_eq_fract_tail hB hs,
    signedSeriesTail_eq_truncated_add_far hB hs]

theorem norm_signedCoefficient_term {B : ℕ} (hB : 0 < B) (z : ℤ) (n : ℕ) :
    ‖(z : ℝ)/(B : ℝ)^n‖ = (z.natAbs : ℝ)/(B : ℝ)^n := by
  have hp : (0 : ℝ) < (B : ℝ)^n := pow_pos (by exact_mod_cast hB) n
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,
    Nat.cast_natAbs,Int.cast_abs]

/-- Absolute summability is expressed through the actual natural absolute values. -/
theorem summable_signedSeries_of_natAbs {g : ℕ → ℤ} {B : ℕ} (hB : 0 < B)
    (habs : Summable (fun n : ℕ => ((g n).natAbs : ℝ)/(B : ℝ)^n)) :
    Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n) := by
  have hn : Summable (fun n : ℕ => ‖(g n : ℝ)/(B : ℝ)^n‖) :=
    habs.congr (fun n => (norm_signedCoefficient_term hB (g n) n).symm)
  exact hn.of_norm

/-- The untouched signed far tail is dominated by its actual absolute-coefficient tail. -/
theorem abs_signedSeriesFarTail_le_natAbs {g : ℕ → ℤ} {B : ℕ} (hB : 0 < B)
    (habs : Summable (fun n : ℕ => ((g n).natAbs : ℝ)/(B : ℝ)^n)) (n J : ℕ) :
    |signedSeriesFarTail g B n J| ≤ aSeriesFarTail (fun k => (g k).natAbs) B n J := by
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hs := summable_realFarTail_terms hb habs n J
  have hn : Summable (fun q : ℕ => ‖(g (n+J+q+1) : ℝ)/(B : ℝ)^(J+q+1)‖) :=
    hs.congr (fun q => (norm_signedCoefficient_term hB (g (n+J+q+1)) (J+q+1)).symm)
  have h := norm_tsum_le_tsum_norm hn
  rw [Real.norm_eq_abs] at h
  change |signedSeriesFarTail g B n J| ≤ _ at h
  apply h.trans_eq
  unfold aSeriesFarTail
  apply tsum_congr
  intro q
  exact norm_signedCoefficient_term hB (g (n+J+q+1)) (J+q+1)

namespace Sample

/-- Signed finite-truncation entropy reaches the actual infinite series,
with a ternary carry and one common exceptional event. -/
theorem H_signedTruncatedSeriesWords_le_actual {ι : Type*} (S : Sample ι)
    {B m : ℕ} (hB : 2 ≤ B) (g : ℕ → ℤ)
    (hs : Summable (fun n : ℕ => (g n : ℝ)/(B : ℝ)^n))
    (L J : ℕ) (index : ι → Fin m → ℕ) (E : ι → Prop) [DecidablePred E]
    (htail : ∀ i ∈ S.s, ¬E i → ∀ d,
      |signedSeriesFarTail g B (index i d) J| < 1/(B : ℝ)^L) :
    S.H (fun i d => wordCodeFin (by omega : 0 < B) L
      (signedTruncatedSeriesTail g B (index i d) J)) ≤
      S.H (fun i d => orbitWord (by omega : 0 < B) L
        (integerCoefficientSeries g B) (index i d))+
      (m : ℝ)*log 3+log 2+
      (∑ i ∈ S.s with E i, S.w i)*((m : ℝ)*(L : ℝ)*log B) := by
  have hB0 : 0 < B := by omega
  have ht : ∀ i ∈ S.s, ¬E i → ∀ d,
      |signedSeriesFarTail g B (index i d) J| < 1/((B^L : ℕ) : ℝ) := by
    intro i hi hE d
    simpa only [Nat.cast_pow] using htail i hi hE d
  have h := S.H_circleWords_le_true_plus_signed_small_tail (pow_pos hB0 L)
    (fun i d => signedTruncatedSeriesTail g B (index i d) J)
    (fun i d => signedSeriesFarTail g B (index i d) J) E ht
  have htrunc := congrArg S.H (funext fun i => funext fun d =>
    (wordCodeFin_eq_circleCodeFin hB0 L (signedTruncatedSeriesTail g B (index i d) J)).symm)
  have hactual := congrArg S.H (funext fun i => funext fun d =>
    (wordCodeFin_eq_circleCodeFin hB0 L
      (signedTruncatedSeriesTail g B (index i d) J+signedSeriesFarTail g B (index i d) J)).symm.trans
        (orbitWord_integerSeries_eq_truncated_add_far hB hs L (index i d) J).symm)
  rw [htrunc,hactual] at h
  simpa only [Nat.cast_pow,Real.log_pow,mul_assoc] using h

/-- The absolute-coefficient tail supplies the signed small-tail input internally. -/
theorem H_signedTruncatedSeriesWords_le_actual_of_natAbs {ι : Type*} (S : Sample ι)
    {B m : ℕ} (hB : 2 ≤ B) (g : ℕ → ℤ)
    (habs : Summable (fun n : ℕ => ((g n).natAbs : ℝ)/(B : ℝ)^n))
    (L J : ℕ) (index : ι → Fin m → ℕ) (E : ι → Prop) [DecidablePred E]
    (htail : ∀ i ∈ S.s, ¬E i → ∀ d,
      aSeriesFarTail (fun k => (g k).natAbs) B (index i d) J < 1/(B : ℝ)^L) :
    S.H (fun i d => wordCodeFin (by omega : 0 < B) L
      (signedTruncatedSeriesTail g B (index i d) J)) ≤
      S.H (fun i d => orbitWord (by omega : 0 < B) L
        (integerCoefficientSeries g B) (index i d))+
      (m : ℝ)*log 3+log 2+
      (∑ i ∈ S.s with E i, S.w i)*((m : ℝ)*(L : ℝ)*log B) := by
  have hB0 : 0 < B := by omega
  apply S.H_signedTruncatedSeriesWords_le_actual hB g (summable_signedSeries_of_natAbs hB0 habs)
    L J index E
  intro i hi hE d
  exact (abs_signedSeriesFarTail_le_natAbs hB0 habs (index i d) J).trans_lt (htail i hi hE d)

end Sample
end
end LambertDigits.Digits.Foundation.EntropyTransfer
