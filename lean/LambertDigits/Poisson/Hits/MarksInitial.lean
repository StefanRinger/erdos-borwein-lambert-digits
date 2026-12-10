import LambertDigits.Digits.Laws.MarksDensitiesExistence
import LambertDigits.Arithmetic.Model.ModulusBounds
import LambertDigits.Arithmetic.Model.Exceptions

/-! # Source marks in the original initial class average

Paper: Proposition B.43(ii), `eq:arith-source-label-density`.
Marks are determined from the small part before any sample is taken.
In particular, this is not an average against a Poisson kernel.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits

open LambertDigits.Arithmetic.Model.PaperParameter

/-- The truncated mark value modulo a positive initial modulus. -/
def clippedMark (M n : ℕ) : ℕ := LambertDigits.Digits.Laws.markU (Nat.gcd M n)

theorem clippedMark_periodic (M : ℕ) : Function.Periodic (clippedMark M) M := by
  intro n
  simp only [clippedMark, Nat.gcd_add_self_right]

/-- The fixed periodic approximation remains exact after every larger
truncation. The exception is measured at the untruncated source. -/
theorem clippedMark_eq_of_no_large_square {M K n : ℕ}
    (hM : 0 < M) (hn : n ≠ 0) (hperiod : LambertDigits.Digits.Laws.markPeriod K ∣ M)
    (hgood : ¬ LambertDigits.Digits.Laws.HasLargeSquare K n) :
    clippedMark M n = LambertDigits.Digits.Laws.markU n := by
  have hg : Nat.gcd M n ≠ 0 := (Nat.gcd_pos_of_pos_left n hM).ne'
  have hgoodg : ¬ LambertDigits.Digits.Laws.HasLargeSquare K (Nat.gcd M n) := by
    rintro ⟨a, ha, hadvd⟩
    exact hgood ⟨a, ha, hadvd.trans (Nat.gcd_dvd_right M n)⟩
  rw [clippedMark, LambertDigits.Digits.Laws.markU_eq_periodicMark_of_no_large_square hg hgoodg,
    LambertDigits.Digits.Laws.markU_eq_periodicMark_of_no_large_square hn hgood]
  unfold LambertDigits.Digits.Laws.periodicMark
  congr 1
  rw [Nat.gcd_comm M n, Nat.gcd_assoc, Nat.gcd_eq_right hperiod]

/-- Endpoints 0 and Q may be interchanged for a periodic test. -/
theorem sum_positive_eq_range_of_endpoint (Q : ℕ) (f : ℕ → ℝ)
    (hendpoint : f Q = f 0) :
    (∑ n ∈ Icc 1 Q, f n) = ∑ n ∈ range Q, f n := by
  rw [LambertDigits.Arithmetic.Model.sum_Icc_one_eq_range_add_one]
  have h0 := sum_range_succ f Q
  have h1 := sum_range_succ' f Q
  rw [hendpoint] at h0
  linarith

theorem clippedMark_predicate_frequency (M : ℕ) (P : ℕ → Prop) :
    LambertDigits.Digits.Laws.prefixPredicateFrequency (fun n => P (clippedMark M n)) M =
      LambertDigits.Arithmetic.Model.residueAverage M (fun n => if P (clippedMark M n) then 1 else 0) := by
  unfold LambertDigits.Digits.Laws.prefixPredicateFrequency LambertDigits.Arithmetic.Model.residueAverage
  congr 1
  rw [show (((Icc 1 M).filter (fun n => P (clippedMark M n))).card : ℝ) =
      ∑ n ∈ Icc 1 M, (if P (clippedMark M n) then 1 else 0 : ℝ) by
    rw [← sum_filter]; simp]
  apply sum_positive_eq_range_of_endpoint
  simp only [clippedMark, Nat.gcd_self, Nat.gcd_zero_right]

/-- Explicit comparison costs independent of M for every set membership test on U. -/
theorem clippedMark_frequency_dist_le {M K : ℕ} (hM : 0 < M) (hK : 1 ≤ K)
    (hperiod : LambertDigits.Digits.Laws.markPeriod K ∣ M) (P : ℕ → Prop) :
    dist (LambertDigits.Arithmetic.Model.residueAverage M (fun n => if P (clippedMark M n) then 1 else 0))
      (LambertDigits.Digits.Laws.prefixPredicateFrequency (fun n => P (LambertDigits.Digits.Laws.markU n)) M) ≤
        1 / (K : ℝ) := by
  rw [← clippedMark_predicate_frequency]
  refine (LambertDigits.Digits.Laws.prefixPredicateFrequency_dist_le_exception
    (fun n => P (clippedMark M n)) (fun n => P (LambertDigits.Digits.Laws.markU n))
    (LambertDigits.Digits.Laws.HasLargeSquare K) M ?_).trans
      (LambertDigits.Digits.Laws.largeSquare_frequency_le hK M)
  intro n hn hgood
  rw [clippedMark_eq_of_no_large_square hM (by have := (mem_Icc.mp hn).1; omega)
    hperiod hgood]

/-- The existing reserve d≤D² contains every fixed additional modulus. -/
theorem fixedPeriod_dvd_quotient_eventually (q : ℕ) (hq : 0 < q) :
    ∀ᶠ Y : ℝ in atTop, ∀ d : ℕ, 0 < d → d ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y →
      q ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q Y / d := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1, D_tendsto.eventually_ge_atTop q]
    with Y hlam hnu hqD
  intro d hd hdD
  have hD1 : 1 ≤ D Y := Nat.succ_le_of_lt (D_pos Y)
  have hdQ := dvd_Q_of_le_D_sq hlam hnu hd (by nlinarith)
  apply (Nat.dvd_div_iff_mul_dvd hdQ).mpr
  exact dvd_Q_of_le_D_sq hlam hnu (Nat.mul_pos hd hq) (by nlinarith)

/-- Every quotient modulus grows uniformly with the dilation cutoff. -/
theorem quotient_ge_D_eventually :
    ∀ᶠ Y : ℝ in atTop, ∀ d : ℕ, 0 < d → d ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y →
      LambertDigits.Arithmetic.Model.PaperParameter.D Y ≤ LambertDigits.Arithmetic.Model.PaperParameter.Q Y / d := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1] with Y hlam hnu
  intro d hd hdD
  have hD := D_pos Y
  have hdQ := dvd_Q_of_le_D_sq hlam hnu hd (by nlinarith)
  have hDquot : D Y ∣ Q Y / d := by
    apply (Nat.dvd_div_iff_mul_dvd hdQ).mpr
    exact dvd_Q_of_le_D_sq hlam hnu (Nat.mul_pos hd hD) (by nlinarith)
  have hquot : 0 < Q Y / d := Nat.div_pos (Nat.le_of_dvd (Q_pos Y) hdQ) hd
  exact Nat.le_of_dvd hquot hDquot

/-- At exact multiples, the ceiling agrees with the quotient. -/
theorem cover_index_mul (d m : ℕ) (hd : 0 < d) :
    LambertDigits.Arithmetic.Model.coverIndex d (d * m) = m := by
  apply Nat.eq_of_mul_eq_mul_left hd
  have h := LambertDigits.Arithmetic.Model.mul_cover_index_eq_remainder_shift hd
    (Nat.ModEq.refl (d * m) : Nat.ModEq d (d * m) (d * m))
  simpa [LambertDigits.Arithmetic.Model.remainderShift] using h

/-- Ceiling positions are exactly uniform modulo Q/d for each shift j. -/
theorem residue_average_cover_index {Q d : ℕ} (hQ : 0 < Q) (hd : 0 < d)
    (hdQ : d ∣ Q) (f : ℕ → ℝ) (hf : Function.Periodic f (Q / d)) (j : ℕ) :
    LambertDigits.Arithmetic.Model.residueAverage Q (fun s => f (LambertDigits.Arithmetic.Model.coverIndex d s + j)) =
      LambertDigits.Arithmetic.Model.residueAverage (Q / d) f := by
  let q := Q / d
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hQ hdQ) hd
  have hdq : d * q = Q := Nat.mul_div_cancel' hdQ
  have hzero : LambertDigits.Arithmetic.Model.coverIndex d 0 = 0 := by
    simp [LambertDigits.Arithmetic.Model.coverIndex]
  have htop : LambertDigits.Arithmetic.Model.coverIndex d Q = q := by
    rw [← hdq]
    exact cover_index_mul d q hd
  have hend : f (LambertDigits.Arithmetic.Model.coverIndex d Q + j) =
      f (LambertDigits.Arithmetic.Model.coverIndex d 0 + j) := by
    rw [hzero, htop, Nat.zero_add, Nat.add_comm q j]
    exact hf j
  have hI (m : ℕ) : Icc 1 m = Ioc 0 m := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  have hsum : (∑ s ∈ range Q, f (LambertDigits.Arithmetic.Model.coverIndex d s + j)) =
      d * ∑ m ∈ range q, f m := by
    rw [← sum_positive_eq_range_of_endpoint Q _ hend, hI]
    have hblocks := LambertDigits.Arithmetic.Model.sum_cover_blocks hd 0 q (fun m => f (m + j))
    simp only [Nat.mul_zero, hdq] at hblocks
    rw [hblocks, ← hI]
    rw [LambertDigits.Arithmetic.Model.sum_Icc_one_eq_range_add_one]
    have hshift : (∑ m ∈ range q, f (m + 1 + j)) =
        ∑ m ∈ range q, f m := by
      simpa only [Nat.add_assoc] using
        LambertDigits.Arithmetic.Model.sum_periodic_block q f hf (1 + j)
    rw [hshift]
  unfold LambertDigits.Arithmetic.Model.residueAverage
  rw [hsum]
  change ((d : ℝ) * ∑ m ∈ range q, f m) / (Q : ℝ) =
    (∑ m ∈ range q, f m) / (q : ℝ)
  have hdqR : (d : ℝ) * q = Q := by exact_mod_cast hdq
  rw [← hdqR]
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

/-- The small-part mark value at an actual source incidence. -/
def initialSourceMark (Y : ℝ) (d j : ℕ) (s : Fin (Q Y)) : ℕ :=
  LambertDigits.Digits.Laws.markU (smallPartial Y s (LambertDigits.Arithmetic.Model.sourceShift d s.val j) / d)

/-- The small-part source mark depends only on the quotient position. -/
theorem initialSourceMark_eq_clippedMark (Y : ℝ) (d j : ℕ) (s : Fin (Q Y))
    (hd : 0 < d) (hdQ : d ∣ Q Y) :
    initialSourceMark Y d j s =
      clippedMark (Q Y / d) (LambertDigits.Arithmetic.Model.coverIndex d s.val + j) := by
  unfold initialSourceMark smallPartial clippedMark
  rw [← Nat.gcd_div hdQ (LambertDigits.Arithmetic.Model.dvd_add_source_shift (s := s.val) (j := j) hd)]
  congr 2
  have h := LambertDigits.Arithmetic.Model.fixed_shifts hd hdQ
    (Nat.ModEq.refl s.val : Nat.ModEq (Q Y) s.val s.val) j
  rw [← h, Nat.mul_div_cancel_left _ hd]

/-- All original initial classes, including those later discarded,
retain their uniform weight in this average. -/
def initialSourceMarkMean (Y : ℝ) (d j : ℕ) (P : ℕ → Prop) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    (if P (initialSourceMark Y d j s) then 1 else 0)

/-- The exact source label average: no dependence on j remains. -/
theorem initialSourceMarkMean_eq_clippedFrequency (Y : ℝ) (d j : ℕ)
    (hd : 0 < d) (hdQ : d ∣ Q Y) (P : ℕ → Prop) :
    initialSourceMarkMean Y d j P =
      LambertDigits.Arithmetic.Model.residueAverage (Q Y / d)
        (fun n => if P (clippedMark (Q Y / d) n) then 1 else 0) := by
  let f : ℕ → ℝ := fun n => if P (clippedMark (Q Y / d) n) then 1 else 0
  have hp : Function.Periodic f (Q Y / d) := by
    intro n
    simp only [f, clippedMark_periodic (Q Y / d) n]
  calc
    initialSourceMarkMean Y d j P =
        ∑ s : Fin (Q Y), (Q Y : ℝ)⁻¹ * f (LambertDigits.Arithmetic.Model.coverIndex d s.val + j) := by
      apply sum_congr rfl
      intro s hs
      rw [initialSourceMark_eq_clippedMark Y d j s hd hdQ]
      rfl
    _ = LambertDigits.Arithmetic.Model.residueAverage (Q Y)
        (fun s => f (LambertDigits.Arithmetic.Model.coverIndex d s + j)) := by
      rw [← mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun s => f (LambertDigits.Arithmetic.Model.coverIndex d s + j))]
      simp only [LambertDigits.Arithmetic.Model.residueAverage, div_eq_mul_inv, mul_comm]
    _ = _ := residue_average_cover_index (Q_pos Y) hd hdQ f hp j

/-- Every natural density for a set membership test on U applies uniformly
to all source labels of the original initial class space. -/
theorem initialSourceMarkMean_uniform (P : ℕ → Prop) (b : ℝ)
    (hP : Tendsto
      (LambertDigits.Digits.Laws.prefixPredicateFrequency (fun n => P (LambertDigits.Digits.Laws.markU n)))
      atTop (𝓝 b)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop,
      ∀ d : ℕ, 0 < d → d ≤ D Y → ∀ j : ℕ,
        |initialSourceMarkMean Y d j P - b| < ε := by
  intro ε hε
  have hinv : Tendsto (fun K : ℕ => 1 / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsmall := hinv.eventually_lt_const (by positivity : 0 < ε / 2)
  obtain ⟨K, hK, hsmallK⟩ := ((eventually_ge_atTop 1).and hsmall).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hP (ε / 2) (by positivity)
  obtain ⟨Y₀, hY₀⟩ := dvd_q_threshold
  filter_upwards [eventually_ge_atTop Y₀,
    fixedPeriod_dvd_quotient_eventually (LambertDigits.Digits.Laws.markPeriod K)
      (LambertDigits.Digits.Laws.markPeriod_pos K), quotient_ge_D_eventually,
    D_tendsto.eventually_ge_atTop N] with Y hY hperiod hquot hND
  intro d hd hdD j
  have hD1 : 1 ≤ D Y := Nat.succ_le_of_lt (D_pos Y)
  have hdQ : d ∣ Q Y := hY₀ Y hY d hd (by nlinarith)
  have hMQ : D Y ≤ Q Y / d := hquot d hd hdD
  have hM : 0 < Q Y / d := (D_pos Y).trans_le hMQ
  have hc := clippedMark_frequency_dist_le hM hK (hperiod d hd hdD) P
  have hn := hN (Q Y / d) (hND.trans hMQ)
  rw [initialSourceMarkMean_eq_clippedFrequency Y d j hd hdQ P,
    ← Real.dist_eq]
  have ht := dist_triangle
    (LambertDigits.Arithmetic.Model.residueAverage (Q Y / d)
      (fun n => if P (clippedMark (Q Y / d) n) then 1 else 0))
    (LambertDigits.Digits.Laws.prefixPredicateFrequency (fun n => P (LambertDigits.Digits.Laws.markU n))
      (Q Y / d)) b
  linarith

/-- The exact source label density (3.50) in the binary case, uniform in
d and j. All initial classes retain their original weights. -/
theorem elementary_initialSourceMarkMean_uniform (R : ℕ) (hR : 1 ≤ R)
    (γ : LambertDigits.Digits.Laws.OddResidue R) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop,
      ∀ d : ℕ, 0 < d → d ≤ D Y → ∀ j : ℕ,
        |initialSourceMarkMean Y d j (fun u => u % 2 ^ R = γ.val.val) -
          LambertDigits.Digits.Laws.elementaryMarkDensity R γ| < ε := by
  apply initialSourceMarkMean_uniform
  exact (LambertDigits.Digits.Laws.elementaryMarkDensity_spec R hR γ).congr
    (fun N => by unfold LambertDigits.Digits.Laws.prefixPredicateFrequency; congr)

#print axioms elementary_initialSourceMarkMean_uniform
#print axioms initialSourceMarkMean_eq_clippedFrequency

end LambertDigits.Poisson.Hits
