import LambertDigits.Binary.ProxyArithmetic
import LambertDigits.Binary.ProxySourcePairTransfer

/-!
# Arithmetic marked lists inject into the actual finite-class source pairs

Every read is restored to its original positive source and retained label.
The pointwise comparison preserves the class before summing factorial
counts. Afterwards the original two-stage source weights are averaged.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyArithmeticPairs
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open FiniteEncoding ProxyMarkTargets ProxyMarkLoss ProxyArithmetic
  ProxySourcePairTransfer ProxyPairDistance
set_option backward.isDefEq.respectTransparency false

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

theorem fullArithList_hit_le_source_fiber (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hperiod : ∀ v ∈ words Y η, finiteLabelPeriod sites k₀ q ∣ Q Y / v)
    (v : Fin (J Y η * size (q := q) d sites k₀)) :
    let c := heightCell Y η (marksCellProjection v)
    ReadField.hits (fullArithList d sites k₀ hq Y η s n) v ≤
      ((Ioc (coverIndex c.1 n) (coverIndex c.1 n + LPrime Y)).filter
        (fun z => proxyHeight 1 q z = (coverIndex c.1 n : ℤ) + c.2 ∧
          finiteProxyLabelHolds d sites k₀ q z (cellLabel d sites k₀ v))).card := by
  simpa only [innerCount, finiteProxyLabelHolds_iff d sites k₀ hq] using
    (fullArithList_hit_eq_innerCount d sites k₀ hq hprime Y η s n hn hdQ hperiod v).le

theorem sum_marked_cells (Y η : ℝ)
    (f : (ℕ × ℕ) → FiniteProxyLabel d sites k₀ q → ℝ) :
    (∑ v : Fin (J Y η * size (q := q) d sites k₀),
      f (heightCell Y η (marksCellProjection v)) (cellLabel d sites k₀ v)) =
      ∑ c ∈ cells (words Y η) (x0 Y) (ell Y), ∑ γ : FiniteProxyLabel d sites k₀ q,
        f c γ := by
  calc
    _ = ∑ z : Fin (J Y η) × Fin (size (q := q) d sites k₀),
        f (heightCell Y η z.1)
          ((Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm z.2) :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => by
        simp only [marksCellProjection, cellLabel])
    _ = ∑ v : Fin (J Y η), ∑ γ : FiniteProxyLabel d sites k₀ q,
        f (heightCell Y η v) γ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro v _
      exact Fintype.sum_equiv (Fintype.equivFin (FiniteProxyLabel d sites k₀ q)).symm
        _ _ (fun _ => rfl)
    _ = _ := sum_cells_encoding (words Y η) (x0 Y) (ell Y) (fun c => ∑ γ, f c γ)

theorem fullArithList_pairStatistic_le (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hperiod : ∀ v ∈ words Y η, finiteLabelPeriod sites k₀ q ∣ Q Y / v) :
    pairStatistic (fullArithList d sites k₀ hq Y η s n) ≤
      2 * ∑ γ : FiniteProxyLabel d sites k₀ q, ∑ v ∈ words Y η,
        (classIntervalPairs q (fun z => finiteProxyLabelHolds d sites k₀ q z γ)
          (coverIndex v n) (coverIndex v n + LPrime Y) : ℝ) := by
  let f : (ℕ × ℕ) → FiniteProxyLabel d sites k₀ q → ℝ := fun c γ =>
    (((Ioc (coverIndex c.1 n) (coverIndex c.1 n + LPrime Y)).filter
      (fun z => proxyHeight 1 q z = (coverIndex c.1 n : ℤ) + c.2 ∧
        finiteProxyLabelHolds d sites k₀ q z γ)).card : ℝ) *
    ((((Ioc (coverIndex c.1 n) (coverIndex c.1 n + LPrime Y)).filter
      (fun z => proxyHeight 1 q z = (coverIndex c.1 n : ℤ) + c.2 ∧
        finiteProxyLabelHolds d sites k₀ q z γ)).card : ℝ) - 1)
  calc
    _ ≤ ∑ v : Fin (J Y η * size (q := q) d sites k₀),
        f (heightCell Y η (marksCellProjection v)) (cellLabel d sites k₀ v) := by
      unfold pairStatistic
      apply sum_le_sum
      intro v _
      have hh := fullArithList_hit_le_source_fiber d sites k₀ hq hprime Y η s n hn hdQ hperiod v
      dsimp only [f]
      rw [nat_factorial_two_cast, nat_factorial_two_cast]
      exact_mod_cast Nat.mul_le_mul hh (Nat.sub_le_sub_right hh 1)
    _ = ∑ v ∈ words Y η, ∑ γ : FiniteProxyLabel d sites k₀ q,
        ∑ x ∈ Ioc (x0 Y) (ell Y), f (v, x) γ := by
      rw [sum_marked_cells d sites k₀ Y η f]
      simp only [cells, sum_product]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ v ∈ words Y η, ∑ γ : FiniteProxyLabel d sites k₀ q,
        2 * (classIntervalPairs q (fun z => finiteProxyLabelHolds d sites k₀ q z γ)
          (coverIndex v n) (coverIndex v n + LPrime Y) : ℝ) := by
      apply sum_le_sum
      intro v hv
      apply sum_le_sum
      intro γ hγ
      exact source_window_factorial_class_le q
        (fun z => finiteProxyLabelHolds d sites k₀ q z γ)
        (coverIndex v n) (LPrime Y) (x0 Y) (ell Y)
    _ = _ := by
      simp only [← mul_sum]
      rw [sum_comm]

theorem arithSample_le_sourceSample (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hperiod : ∀ v ∈ words Y η, finiteLabelPeriod sites k₀ q ∣ Q Y / v) :
    (∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
      sampleWeight Y s n * pairStatistic (arithList d sites k₀ hq Y η good s n)) ≤
      ∑ n ∈ probe Y, totalWeight Y n *
        (2 * ∑ γ : FiniteProxyLabel d sites k₀ q, ∑ v ∈ words Y η,
          (classIntervalPairs q (fun z => finiteProxyLabelHolds d sites k₀ q z γ)
            (coverIndex v n) (coverIndex v n + LPrime Y) : ℝ)) := by
  rw [← class_mean_eq_assembly]
  apply sum_le_sum
  intro s hs
  apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
  apply sum_le_sum
  intro n hn
  by_cases hns : n % Q Y = s.val
  · exact mul_le_mul_of_nonneg_left
      ((pairStatistic_mono (arithList_subset_full d sites k₀ hq Y η good s n)).trans
        (fullArithList_pairStatistic_le d sites k₀ hq hprime Y η s n hns hdQ hperiod))
      (sample_weight_nonneg Y s n)
  · simp only [sampleWeight, classSample, mem_filter, hns, and_false, if_false, zero_mul,
      le_refl]

theorem sourceSample_class_transfer (Y η : ℝ) (hN : 4 * (Q Y : ℝ) ≤ N Y) :
    (∑ n ∈ probe Y, totalWeight Y n *
      (2 * ∑ γ : FiniteProxyLabel d sites k₀ q, ∑ v ∈ words Y η,
        (classIntervalPairs q (fun z => finiteProxyLabelHolds d sites k₀ q z γ)
          (coverIndex v n) (coverIndex v n + LPrime Y) : ℝ))) ≤
      2 * (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
        ∑ γ : FiniteProxyLabel d sites k₀ q, ∑ v ∈ words Y η,
          (classCollisionMean q (fun z => finiteProxyLabelHolds d sites k₀ q z γ) (N Y / v) +
            (q : ℝ) * collisionBoundary (N Y / v) (LPrime Y)) := by
  calc
    _ = ∑ γ : FiniteProxyLabel d sites k₀ q, ∑ n ∈ probe Y,
        totalWeight Y n * (2 * ∑ v ∈ words Y η,
          (classIntervalPairs q (fun z => finiteProxyLabelHolds d sites k₀ q z γ)
            (coverIndex v n) (coverIndex v n + LPrime Y) : ℝ)) := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ γ : FiniteProxyLabel d sites k₀ q,
        2 * (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
          ∑ v ∈ words Y η,
            (classCollisionMean q (fun z => finiteProxyLabelHolds d sites k₀ q z γ) (N Y / v) +
              (q : ℝ) * collisionBoundary (N Y / v) (LPrime Y)) := by
      exact sum_le_sum (fun γ _ => class_source_pair_transfer q
        (fun z => finiteProxyLabelHolds d sites k₀ q z γ) Y η hN)
    _ = _ := (mul_sum _ _ _).symm

theorem arithSample_class_transfer (hprime : ∀ p ∈ sites, Nat.Prime p)
    (Y η : ℝ) (good : Fin (Q Y) → Prop) (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ v ∈ words Y η, v ∣ Q Y)
    (hperiod : ∀ v ∈ words Y η, finiteLabelPeriod sites k₀ q ∣ Q Y / v) :
    (∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
      sampleWeight Y s n * pairStatistic (arithList d sites k₀ hq Y η good s n)) ≤
      2 * (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
        ∑ γ : FiniteProxyLabel d sites k₀ q, ∑ v ∈ words Y η,
          (classCollisionMean q (fun z => finiteProxyLabelHolds d sites k₀ q z γ) (N Y / v) +
            (q : ℝ) * collisionBoundary (N Y / v) (LPrime Y)) :=
  (arithSample_le_sourceSample d sites k₀ hq hprime Y η good hdQ hperiod).trans
    (sourceSample_class_transfer d sites k₀ Y η hN)

#print axioms fullArithList_hit_le_source_fiber
#print axioms fullArithList_pairStatistic_le
#print axioms arithSample_class_transfer

end LambertDigits.Binary.ProxyArithmeticPairs
