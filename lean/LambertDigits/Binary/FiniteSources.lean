import LambertDigits.Binary.FiniteDensities
import LambertDigits.Poisson.Hits.MarksInitial

/-!
# Exact finite-label means in the original initial residue classes

The finite valuation label is continued periodically at the junk argument
zero by choosing a positive representative. This permits direct use of the
existing ceiling-fiber averaging theorem. Once its fixed period divides
`Q(Y)/d`, every initial source-label mean equals its true period density,
uniformly in the dilation and source position. No Poisson-kernel averaging
or correlation estimate is used here.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary.FiniteEncoding
open LambertDigits.Arithmetic.Model.PaperParameter

def finiteLabelPeriod (sites : Finset ℕ) (k q : ℕ) : ℕ := q * valuationPeriod sites k

def periodicFiniteLabel (sites S₀ : Finset ℕ) (k q n : ℕ) :
    FiniteValuationConfig sites S₀ k × ℕ :=
  finiteValuationLabel sites S₀ k q
    (n % finiteLabelPeriod sites k q + finiteLabelPeriod sites k q)

theorem periodicFiniteLabel_periodic (sites S₀ : Finset ℕ) (k q : ℕ) :
    Function.Periodic (periodicFiniteLabel sites S₀ k q) (finiteLabelPeriod sites k q) := by
  intro n
  simp [periodicFiniteLabel]

theorem periodicFiniteLabel_eq_source {sites S₀ : Finset ℕ} {k q n : ℕ}
    (hq : 0 < q) (hprime : ∀ p ∈ sites, Nat.Prime p) (hn : 0 < n) :
    periodicFiniteLabel sites S₀ k q n = finiteValuationLabel sites S₀ k q n := by
  have hL : 0 < finiteLabelPeriod sites k q := Nat.mul_pos hq (valuationPeriod_pos k hprime)
  apply finiteValuationLabel_eq_of_modEq hprime (by omega) hn.ne'
  simp [Nat.ModEq, finiteLabelPeriod]

theorem periodicFiniteLabel_frequency_eq {sites S₀ : Finset ℕ} {k q : ℕ}
    (hq : 0 < q) (hprime : ∀ p ∈ sites, Nat.Prime p)
    (P : FiniteValuationConfig sites S₀ k × ℕ → Prop) (N : ℕ) :
    positiveLabelFrequency (periodicFiniteLabel sites S₀ k q) P N =
      positiveLabelFrequency (finiteValuationLabel sites S₀ k q) P N := by
  have hset : (Ioc 0 N).filter (fun n => P (periodicFiniteLabel sites S₀ k q n)) =
      (Ioc 0 N).filter (fun n => P (finiteValuationLabel sites S₀ k q n)) := by
    apply filter_congr
    intro n hn
    rw [periodicFiniteLabel_eq_source hq hprime (mem_Ioc.mp hn).1]
  simp only [positiveLabelFrequency, hset]

theorem positiveLabelFrequency_eq_periodMean {A : Type*} (f : ℕ → A)
    (P : A → Prop) {L : ℕ} (hper : Function.Periodic f L) :
    positiveLabelFrequency f P L =
      LambertDigits.Arithmetic.Model.residueAverage L (fun n => if P (f n) then 1 else 0) := by
  have hI : Ioc 0 L = Icc 1 L := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  unfold positiveLabelFrequency LambertDigits.Arithmetic.Model.residueAverage
  congr 1
  rw [hI]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply LambertDigits.Poisson.Hits.sum_positive_eq_range_of_endpoint
  have he : f L = f 0 := by simpa only [zero_add] using hper 0
  rw [he]

def initialLabelMean {A : Type*} (Y : ℝ) (d j : ℕ) (f : ℕ → A) (P : A → Prop) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    (if P (f (LambertDigits.Arithmetic.Model.coverIndex d s.val + j)) then 1 else 0)

theorem initialLabelMean_eq_periodMean {A : Type*} (Y : ℝ) {d L : ℕ}
    (hd : 0 < d) (hdQ : d ∣ Q Y) (hL : 0 < L) (hLQ : L ∣ Q Y / d)
    (f : ℕ → A) (hper : Function.Periodic f L) (P : A → Prop) (j : ℕ) :
    initialLabelMean Y d j f P =
      LambertDigits.Arithmetic.Model.residueAverage L (fun n => if P (f n) then 1 else 0) := by
  let F : ℕ → ℝ := fun n => if P (f n) then 1 else 0
  have hF : Function.Periodic F L := by intro n; simp only [F, hper n]
  have hFM : Function.Periodic F (Q Y / d) := by
    obtain ⟨m, hm⟩ := hLQ
    rw [hm]
    simpa only [Nat.cast_id, Nat.mul_comm] using hF.nat_mul m
  have hM : 0 < Q Y / d := Nat.div_pos (Nat.le_of_dvd (Q_pos Y) hdQ) hd
  calc
    _ = LambertDigits.Arithmetic.Model.residueAverage (Q Y)
        (fun s => F (LambertDigits.Arithmetic.Model.coverIndex d s + j)) := by
      unfold initialLabelMean
      change (∑ s : Fin (Q Y), (Q Y : ℝ)⁻¹ * F (LambertDigits.Arithmetic.Model.coverIndex d s.val + j)) = _
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun s => F (LambertDigits.Arithmetic.Model.coverIndex d s + j))]
      simp only [LambertDigits.Arithmetic.Model.residueAverage, div_eq_mul_inv, mul_comm]
    _ = LambertDigits.Arithmetic.Model.residueAverage (Q Y / d) F :=
      LambertDigits.Poisson.Hits.residue_average_cover_index (Q_pos Y) hd hdQ F hFM j
    _ = _ := by
      simpa only [Nat.add_zero] using LambertDigits.Arithmetic.Model.residueAverage_period_dvd hL hM hLQ F hF 0

/-- The original initial weights have the exact finite source-label density
at all sufficiently large scales, uniformly over every permitted dilation. -/
theorem initialLabelMean_eventually_exact {A : Type*} {L : ℕ} (hL : 0 < L)
    (f : ℕ → A) (hper : Function.Periodic f L) (P : A → Prop) :
    ∀ᶠ Y : ℝ in atTop, ∀ d : ℕ, 0 < d → d ≤ D Y → ∀ j : ℕ,
      initialLabelMean Y d j f P =
        LambertDigits.Arithmetic.Model.residueAverage L (fun n => if P (f n) then 1 else 0) := by
  obtain ⟨Y₀, hY₀⟩ := dvd_q_threshold
  filter_upwards [eventually_ge_atTop Y₀, LambertDigits.Poisson.Hits.fixedPeriod_dvd_quotient_eventually L hL]
    with Y hY hdiv
  intro d hd hdD j
  have hD : 0 < D Y := D_pos Y
  exact initialLabelMean_eq_periodMean Y hd (hY₀ Y hY d hd (by nlinarith))
    hL (hdiv d hd hdD) f hper P j

theorem finiteLabel_initialMean_eventually_exact {sites S₀ : Finset ℕ} {k q : ℕ}
    (hq : 0 < q) (hprime : ∀ p ∈ sites, Nat.Prime p)
    (P : FiniteValuationConfig sites S₀ k × ℕ → Prop) :
    ∀ᶠ Y : ℝ in atTop, ∀ d : ℕ, 0 < d → d ≤ D Y → ∀ j : ℕ,
      initialLabelMean Y d j (periodicFiniteLabel sites S₀ k q) P =
        positiveLabelFrequency (finiteValuationLabel sites S₀ k q) P
          (finiteLabelPeriod sites k q) := by
  have hL : 0 < finiteLabelPeriod sites k q := Nat.mul_pos hq (valuationPeriod_pos k hprime)
  have he : LambertDigits.Arithmetic.Model.residueAverage (finiteLabelPeriod sites k q)
      (fun n => if P (periodicFiniteLabel sites S₀ k q n) then 1 else 0) =
        positiveLabelFrequency (finiteValuationLabel sites S₀ k q) P
          (finiteLabelPeriod sites k q) := by
    rw [← positiveLabelFrequency_eq_periodMean _ _ (periodicFiniteLabel_periodic sites S₀ k q),
      periodicFiniteLabel_frequency_eq hq hprime]
  simpa only [he] using initialLabelMean_eventually_exact hL _
    (periodicFiniteLabel_periodic sites S₀ k q) P

/-- Ceiling source positions from the same initial class differ by an exact
multiple of the quotient modulus. -/
theorem ceiling_source_modEq {Q d n s : ℕ} (hd : 0 < d) (hdQ : d ∣ Q)
    (hns : Nat.ModEq Q n s) (j : ℕ) :
    Nat.ModEq (Q / d) (LambertDigits.Arithmetic.Model.coverIndex d n + j) (LambertDigits.Arithmetic.Model.coverIndex d s + j) := by
  apply Nat.ModEq.mul_left_cancel' hd.ne'
  rw [Nat.mul_div_cancel' hdQ, LambertDigits.Arithmetic.Model.fixed_shifts hd hdQ hns j,
    LambertDigits.Arithmetic.Model.fixed_shifts hd hdQ (Nat.ModEq.refl s) j]
  exact hns.add_right _

theorem periodicLabel_source_restoration {A : Type*} {Q d n s L : ℕ}
    (hd : 0 < d) (hdQ : d ∣ Q) (hLQ : L ∣ Q / d)
    (hns : Nat.ModEq Q n s) (f : ℕ → A) (hper : Function.Periodic f L) (j : ℕ) :
    f (LambertDigits.Arithmetic.Model.coverIndex d n + j) = f (LambertDigits.Arithmetic.Model.coverIndex d s + j) := by
  have hh := (ceiling_source_modEq hd hdQ hns j).of_dvd hLQ
  rw [← hper.map_mod_nat (LambertDigits.Arithmetic.Model.coverIndex d n + j),
    ← hper.map_mod_nat (LambertDigits.Arithmetic.Model.coverIndex d s + j)]
  exact congrArg f hh

/-- The actual positive source has the initial label fixed before reading
the prime-count model. This includes its source residue. -/
theorem finiteValuationLabel_source_restoration {sites S₀ : Finset ℕ} {k q Q d n s j : ℕ}
    (hq : 0 < q) (hprime : ∀ p ∈ sites, Nat.Prime p)
    (hd : 0 < d) (hdQ : d ∣ Q)
    (hperiod : finiteLabelPeriod sites k q ∣ Q / d)
    (hns : Nat.ModEq Q n s) (hj : 0 < j) :
    finiteValuationLabel sites S₀ k q (LambertDigits.Arithmetic.Model.coverIndex d n + j) =
      periodicFiniteLabel sites S₀ k q (LambertDigits.Arithmetic.Model.coverIndex d s + j) := by
  rw [← periodicFiniteLabel_eq_source hq hprime
    (show 0 < LambertDigits.Arithmetic.Model.coverIndex d n + j by omega)]
  exact periodicLabel_source_restoration hd hdQ hperiod hns _
    (periodicFiniteLabel_periodic sites S₀ k q) j

#print axioms periodicFiniteLabel_eq_source
#print axioms finiteLabel_initialMean_eventually_exact
#print axioms periodicLabel_source_restoration
#print axioms finiteValuationLabel_source_restoration

end LambertDigits.Binary.FiniteEncoding
