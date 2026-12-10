import LambertDigits.Foundations.Canonical.Poisson_Hits.MarksSourceHits
import LambertDigits.Poisson.Hits.MarksCoupling
import LambertDigits.Foundations.Canonical.Poisson_Hits.PairsTauTransfer
import LambertDigits.Foundations.Canonical.Poisson_Hits.MomentsTauBounds

/-! # The concrete marked factor-two transfer of the model field -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits.TauArray
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

theorem sum_mark_cells (Y η : ℝ) (R : ℕ)
    (f : (ℕ × ℕ) → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    (∑ a : Fin (J Y η * G R),
      f ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm
        (marksCellProjection a)).val (cellMark R a)) =
      ∑ c ∈ cells (words Y η) (x0 Y) (ell Y),
        ∑ γ : LambertDigits.Digits.Laws.OddResidue R, f c γ := by
  calc
    _ = ∑ v : Fin (J Y η) × Fin (G R),
        f ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm v.1).val
          ((Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm v.2) :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    _ = ∑ a : Fin (J Y η), ∑ γ : LambertDigits.Digits.Laws.OddResidue R,
        f ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val γ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      exact Fintype.sum_equiv (Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm
        _ _ (fun _ => rfl)
    _ = _ := sum_cells_encoding (words Y η) (x0 Y) (ell Y) (fun c => ∑ γ, f c γ)

theorem source_window_factorial_tau_le (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (m L x0 ell : ℕ) :
    (∑ x ∈ Ioc x0 ell,
      (((Ioc m (m + L)).filter fun q => LambertDigits.Digits.Laws.hTau q = m + x ∧
        LambertDigits.Digits.Laws.markU q % 2 ^ R = γ.val.val).card : ℝ) *
      ((((Ioc m (m + L)).filter fun q => LambertDigits.Digits.Laws.hTau q = m + x ∧
        LambertDigits.Digits.Laws.markU q % 2 ^ R = γ.val.val).card : ℝ) - 1)) ≤
      2 * (LambertDigits.Sieve.Shared.tauCollisionPairs R γ (Ioc m (m + L))).card := by
  have h := tau_factorial_hits_le R γ (Ioc m (m + L)) (Ioc (x0 + m) (ell + m))
  rw [← sum_Ioc_shift (fun h =>
    (((Ioc m (m + L)).filter fun q => LambertDigits.Digits.Laws.hTau q = h ∧
      LambertDigits.Digits.Laws.markU q % 2 ^ R = γ.val.val).card : ℝ) *
    ((((Ioc m (m + L)).filter fun q => LambertDigits.Digits.Laws.hTau q = h ∧
      LambertDigits.Digits.Laws.markU q % 2 ^ R = γ.val.val).card : ℝ) - 1)) x0 ell m] at h
  simpa only [Nat.add_comm m] using h

theorem full_arith_list_pair_statistic_le_sources (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) :
    pairStatistic (fullArithList Y η R hR s n) ≤
      2 * ∑ γ : LambertDigits.Digits.Laws.OddResidue R, ∑ d ∈ words Y η,
        (tauIntervalPairs R γ (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ) := by
  let f : (ℕ × ℕ) → LambertDigits.Digits.Laws.OddResidue R → ℝ := fun c γ =>
    (((Ioc (coverIndex c.1 n) (coverIndex c.1 n + LPrime Y)).filter
      fun q => LambertDigits.Digits.Laws.hTau q = coverIndex c.1 n + c.2 ∧
        LambertDigits.Digits.Laws.markU q % 2 ^ R = γ.val.val).card : ℝ) *
    ((((Ioc (coverIndex c.1 n) (coverIndex c.1 n + LPrime Y)).filter
      fun q => LambertDigits.Digits.Laws.hTau q = coverIndex c.1 n + c.2 ∧
        LambertDigits.Digits.Laws.markU q % 2 ^ R = γ.val.val).card : ℝ) - 1)
  have heq : pairStatistic (fullArithList Y η R hR s n) =
      ∑ c ∈ cells (words Y η) (x0 Y) (ell Y), ∑ γ, f c γ := by
    rw [← sum_mark_cells Y η R f]
    unfold pairStatistic
    apply sum_congr rfl
    intro a _
    rw [full_arith_list_hits_eq Y η R hR s n hn hdQ a]
  rw [heq]
  simp only [cells, sum_product]
  calc
    _ ≤ ∑ d ∈ words Y η, ∑ γ : LambertDigits.Digits.Laws.OddResidue R,
        2 * (tauIntervalPairs R γ (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [sum_comm]
      exact sum_le_sum (fun γ _ => source_window_factorial_tau_le R γ
        (coverIndex d n) (LPrime Y) (x0 Y) (ell Y))
    _ = _ := by rw [sum_comm]; simp only [← mul_sum]

theorem arith_list_pair_statistic_le_sources (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) :
    pairStatistic (arithList Y η R hR gut s n) ≤
      2 * ∑ γ : LambertDigits.Digits.Laws.OddResidue R, ∑ d ∈ words Y η,
        (tauIntervalPairs R γ (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ) :=
  (pairStatistic_mono (arith_list_subset_full Y η R hR gut s n)).trans
    (full_arith_list_pair_statistic_le_sources Y η R hR s n hn hdQ)

theorem kernel_field_ptwo_le_source_sample (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y η R hR (goodClass Y) K).Ptwo ≤
      (∑ n ∈ probe Y, totalWeight Y n *
        (2 * ∑ γ : LambertDigits.Digits.Laws.OddResidue R, ∑ d ∈ words Y η,
          (tauIntervalPairs R γ (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ))) +
      ((LPrime Y : ℝ) * I Y η) * comparisonError Y := by
  rw [kernel_field_ptwo_eq]
  have hbound (s : Fin (Q Y)) :
      (∑ n ∈ probe Y, sampleWeight Y s n *
        pairStatistic (arithList Y η R hR (goodClass Y) s n)) ≤
      ∑ n ∈ probe Y, sampleWeight Y s n *
        (2 * ∑ γ : LambertDigits.Digits.Laws.OddResidue R, ∑ d ∈ words Y η,
          (tauIntervalPairs R γ (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ)) := by
    apply sum_le_sum
    intro n hn
    by_cases hns : n ∈ classSample Y s
    · exact mul_le_mul_of_nonneg_left
        (arith_list_pair_statistic_le_sources Y η R hR (goodClass Y) s n
          (mem_filter.mp hns).2 hdQ) (sample_weight_nonneg Y s n)
    · simp only [sampleWeight, if_neg hns, zero_mul, le_refl]
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ((∑ n ∈ probe Y, sampleWeight Y s n *
          (2 * ∑ γ : LambertDigits.Digits.Laws.OddResidue R, ∑ d ∈ words Y η,
            (tauIntervalPairs R γ (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ))) +
          ((LPrime Y : ℝ) * I Y η) * classesError Y s) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      have hcmp := model_coupling_pair_comparison Y η R hR s (K s) hdQ hdP hPU
      have hdir := (abs_le.mp hcmp).2
      linarith [hbound s]
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [class_mean_eq_assembly]
      congr 1
      calc
        _ = ((LPrime Y : ℝ) * I Y η) *
            ∑ s : Fin (Q Y), initialWeight Y s * classesError Y s := by
          rw [mul_sum]
          apply sum_congr rfl
          intro s _
          ring
        _ = _ := by rw [classes_error_mean]

theorem sourceSample_pair_transfer (Y η : ℝ) (R : ℕ)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) :
    (∑ n ∈ probe Y, totalWeight Y n *
      (2 * ∑ γ : LambertDigits.Digits.Laws.OddResidue R, ∑ d ∈ words Y η,
        (tauIntervalPairs R γ (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ))) ≤
      2 * (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
        ∑ γ : LambertDigits.Digits.Laws.OddResidue R, ∑ d ∈ words Y η,
          (LambertDigits.Sieve.Shared.Ctau R γ (N Y / d) + collisionBoundary (N Y / d) (LPrime Y)) := by
  calc
    _ = ∑ γ : LambertDigits.Digits.Laws.OddResidue R,
        ∑ n ∈ probe Y, totalWeight Y n *
          (2 * ∑ d ∈ words Y η,
            (tauIntervalPairs R γ (coverIndex d n) (coverIndex d n + LPrime Y) : ℝ)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ γ : LambertDigits.Digits.Laws.OddResidue R,
        2 * (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
          ∑ d ∈ words Y η,
            (LambertDigits.Sieve.Shared.Ctau R γ (N Y / d) + collisionBoundary (N Y / d) (LPrime Y)) :=
      sum_le_sum (fun γ _ => tau_source_pair_transfer R γ Y η hN)
    _ = _ := by rw [mul_sum]

theorem kernel_field_ptwo_transfer_finite (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y η R hR (goodClass Y) K).Ptwo ≤
      2 * (LPrime Y : ℝ) * (1 + 4 * Q Y / N Y) *
        (∑ γ : LambertDigits.Digits.Laws.OddResidue R, ∑ d ∈ words Y η,
          (LambertDigits.Sieve.Shared.Ctau R γ (N Y / d) + collisionBoundary (N Y / d) (LPrime Y))) +
      ((LPrime Y : ℝ) * I Y η) * comparisonError Y :=
  (kernel_field_ptwo_le_source_sample Y η R hR K hdQ hdP hPU).trans
    (add_le_add (sourceSample_pair_transfer Y η R hN) le_rfl)

/-- Literally the full dyadic dilation mean, normalized by I.
The additional square error is retained in tauPairError. -/
theorem kernel_field_ptwo_transfer_normalized (Y : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hI : 0 < I Y (1 / 2)) (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hdQ : ∀ d ∈ words Y (1 / 2), d ∣ Q Y)
    (hdP : ∀ d ∈ words Y (1 / 2), d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y (1 / 2) R hR (goodClass Y) K).Ptwo / I Y (1 / 2) ≤
      tauSourcesPairMajorant R Y := by
  have hIr : (0 : ℝ) < I Y (1 / 2) := by exact_mod_cast hI
  have hM : M Y (1 / 2) ≠ 0 := by
    intro h
    have hz : I Y (1 / 2) = 0 := by
      change M Y (1 / 2) * LPrime Y = 0
      rw [h, Nat.zero_mul]
    omega
  have hL : LPrime Y ≠ 0 := by
    intro h
    have hz : I Y (1 / 2) = 0 := by
      change M Y (1 / 2) * LPrime Y = 0
      rw [h, Nat.mul_zero]
    omega
  have hMr : (M Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hM
  have hLr : (LPrime Y : ℝ) ≠ 0 := by exact_mod_cast hL
  have hs :
      (∑ γ : LambertDigits.Digits.Laws.OddResidue R, ∑ d ∈ words Y (1 / 2),
        (LambertDigits.Sieve.Shared.Ctau R γ (N Y / d) + collisionBoundary (N Y / d) (LPrime Y))) =
      (∑ γ : LambertDigits.Digits.Laws.OddResidue R, ∑ d ∈ words Y (1 / 2),
        LambertDigits.Sieve.Shared.Ctau R γ (N Y / d)) +
        (G R : ℝ) * ∑ d ∈ words Y (1 / 2), collisionBoundary (N Y / d) (LPrime Y) := by
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, G]
  apply (div_le_iff₀ hIr).mpr
  refine (kernel_field_ptwo_transfer_finite Y (1 / 2) R hR K hN hdQ hdP hPU).trans_eq ?_
  rw [hs]
  unfold tauSourcesPairMajorant tauCollisionMean collisionBoundaryMean
    tauPairError pairCouplingErrorSharp comparisonError I
  simp_rw [← sum_div]
  rw [← words_half_eq_full]
  simp only [N, M]
  simp only [M] at hMr
  push_cast
  field_simp

#print axioms kernel_field_ptwo_transfer_finite
#print axioms kernel_field_ptwo_transfer_normalized

end LambertDigits.Poisson.Hits.TauArray
