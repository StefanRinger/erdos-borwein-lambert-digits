import LambertDigits.Foundations.Analytic.PaperFullPaddingDeletion
import LambertDigits.Foundations.Analytic.PaperFreeRareDeletion
import LambertDigits.Foundations.Analytic.FullMaskSourceDeletion
import LambertDigits.Foundations.Analytic.FreeDeletionErrorScale
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ShiftedDegreeDeletion
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.DeletionNormalization
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualPaddingIntegerBounds
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperGraphBudgets

/-! # The complete positive source cost with the literal full rho cutoff -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option maxHeartbeats 800000

def fullMaskSourceCost {J : ℕ} (P : Fin J → Finset ℕ) (Q R : Finset ℕ)
    (bins : Finset ℤ) (η : ℝ) (center : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (bad : ℤ → ℤ → Prop)
    (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ) : ℝ :=
  ∑ j ∈ bins, ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
    uniformAverage (fun x : Fin (N j) =>
      positiveDeletionAtom (primeTuplePool P) Q (retainedPrimeDivisors Q)
        η center L K W eligible bad j d q ((a j + x.val : ℤ) + site j d q))

/-- Paper: as:deletion, every positive endpoint cost
uses the full unrestricted rho, the actual prime supplies and the given
free rare circuit. The three numerical errors have the printed rates.
-/
theorem paperFullSourceDeletion :
    ∃ A : ℕ, 1000 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (W Cbins : ℝ), 10 ≤ W → 0 ≤ Cbins → ∀ᶠ L : ℝ in atTop,
      ∀ (h M B : ℕ) (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (bins : Finset ℤ), (bins.card : ℝ) ≤ Real.exp (Cbins * Real.log L) →
      ∀ (ninput : ℤ → ℕ) (literal : ∀ j, Fin (ninput j) → ↥(data.P ∪ data.Q) × ℤ)
        (circuits : ∀ j, AC0Circuit (ninput j)),
      (∀ j ∈ bins, (circuits j).depth ≤ 6 ∧
        ((circuits j).size : ℝ) ≤ Real.exp (L ^ 3)) →
      ∀ (bad : ℤ → ℤ → Prop),
      (∀ j ∈ bins, ∀ n, (circuits j).eval
        (fun i => decide (((literal j i).1.val : ℤ) ∣ n + (literal j i).2)) =
          true ↔ bad j n) →
      (∀ j ∈ bins, (data.residueLaw B hB).probability
        (fun x => bad j (data.residueOrigin x)) ≤
          Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ))) →
      ∀ (η K : ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (center : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (center d) j q) →
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      let R := boundedPaddingDivisors data.Q ⌊100 * Real.log L⌋₊
      fullMaskSourceCost P data.Q R bins η center L K W eligible bad site a N /
        (paddingTiltNormalizer data.Q * ∏ j, primeHarmonicMass (P j)) ≤
      (2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
        2 * Real.exp (-L ^ (9 / 10 : ℝ)) := by
  obtain ⟨Ap, hAp, Cp, hCp, hp⟩ := paperFullPaddingDeletion
  obtain ⟨Ad, hAd, hd⟩ := bravermanDepth22Input.eventually_shifted_tuple_degree_deletion
  obtain ⟨Ar, hAr, hr⟩ := paperFreeRareDeletion
  let A := Ap + Ad + Ar
  refine ⟨A, by dsimp [A]; omega, Cp, hCp, ?_⟩
  intro W Cbins hW hC
  filter_upwards [hp, hd, hr W Cbins hW hC,
    eventuallyLiteralPaperColumnMasses W (by linarith),
    freeDeletionComparisonError Cbins hC, eventually_ge_atTop (4800 : ℝ)]
      with L hp hd hr hm herr hlarge
  intro h M B data hP hQ hB hpool hBL bins hbins ninput literal circuits hc
    bad hbad hprob η K hη hηone hK center eligible hbin site a N hN
  dsimp only
  have hL : 1 ≤ L := by linarith
  let J := primeSupplyCount W L
  let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
  let Q := data.Q
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let D := primeTupleDivisors P
  let S := paddingTiltNormalizer Q
  let V := ∏ j, primeHarmonicMass (P j)
  let pad := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
    paddingRejectionAtom Q d.primeFactors (retainedPrimeDivisors Q)
      (actualPaddingBin η (center d) j) L K q ((a j + x.val : ℤ) + site j d q))
  let deg := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (actualPaddingBin η (center d) j),
    uniformAverage (fun x : Fin (N j) =>
      positiveDegreeCost (primeTuplePool P) d.primeFactors W q
        ((a j + x.val : ℤ) + site j d q))
  let rare := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
    actualPaddingCoefficient q * positivePrimeWeight d.primeFactors ((a j + x.val : ℤ) + site j d q) *
      if (q : ℤ) ∣ ((a j + x.val : ℤ) + site j d q) ∧
        bad j ((a j + x.val : ℤ) + site j d q) then 1 else 0)
  have hN' (A' : ℕ) (hA' : A' ≤ A) (j : ℤ) (hj : j ∈ bins) :
      Real.exp (L ^ A' / 2) ≤ (N j : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL hA') (by norm_num))).trans (hN j hj)
  have hprime := paperCenteredPrimeBands_prime (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := paperCenteredPrimeBands_disjoint (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (by linarith)
  have hPeq : primeTuplePool P = data.P := hP.symm
  have hJ : (J : ℝ) ≤ L ^ 2 := by
    have hj := primeSupplyCount_mul_bound W L (by linarith) hL
    have hlog : Real.log L ≤ L :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hL)).trans (by linarith)
    have hn : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hj
    nlinarith [mul_nonneg hn (show 0 ≤ 6 * W - 1 by linarith), sq_nonneg (L - 1)]
  have hR : R ⊆ retainedPrimeDivisors data.Q := filter_subset _ _
  have hdegree : ∀ q ∈ R, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L := by
    intro q hq
    exact (show (q.primeFactors.card : ℝ) ≤ (⌊100 * Real.log L⌋₊ : ℝ) by
      exact_mod_cast (mem_filter.mp hq).2).trans
        (Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg hL)))
  have hpad := hp h J M B data hQ hB hpool hBL P hPeq hprime hdisjoint hJ D subset_rfl
    R hR hdegree bins η K center hη hηone hK site a N (hN' Ap (by dsimp [A]; omega))
  have hdeg := hd h J M B data hB hpool hBL P hPeq hprime hdisjoint W hW
    (fun j => (hm j).2) hJ
    (by have ht := primeSupplyCount_mul_bound W L (by linarith) hL
        nlinarith [Real.log_nonneg hL])
    D subset_rfl R hR hdegree bins η center hη site a N
      (hN' Ad (by dsimp [A]; omega))
  have hrare := hr h M B data hP hQ hB hpool hBL bins hbins ninput literal circuits hc
    bad hbad hprob D subset_rfl R hR hdegree site (fun j => (a j : ℤ)) N
      (hN' Ar (by dsimp [A]; omega))
  have hS : 1 ≤ S := paddingTiltNormalizer_one_le Q
  have hV : 1 ≤ V := by
    apply one_le_prod₀
    intro j _
    exact (show (1 : ℝ) ≤ W by linarith).trans (hm j).1
  have hDcard : (D.card : ℝ) ≤ Real.exp (2 * L) := by
    have hc' : D.card ≤ Fintype.card ((j : Fin J) → P j) :=
      (card_image_le).trans_eq card_univ
    have ht := primeTuple_card_le P hprime hdisjoint ⌊Real.exp (2 * L)⌋₊
      (fun d => paperPrimeTupleUpper (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _)
        (by linarith) (primeSupplyScale_endpoint W L (by linarith) hL) d)
    exact (show (D.card : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by exact_mod_cast hc'.trans ht).trans
      (Nat.floor_le (Real.exp_pos _).le)
  have hRcard : (R.card : ℝ) ≤ Real.exp (100 * L ^ 2) := by
    dsimp [R, Q]
    rw [hQ]
    exact LambertDigits.Correlation.Construction.ComplexGraph.boundedPaddingDivisors_card L hL
  have herror := herr bins.card D.card R.card S V (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hbins hDcard hRcard hS hV
  have hsplit := fullMaskSourceDeletionSplit (primeTuplePool P) Q D R (retainedPrimeDivisors Q)
    bins η center L K W eligible bad (fun j hj d _ q _ => hbin j hj d q) site a N
  have hfiltered : (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (eligible j d),
      uniformAverage (fun x : Fin (N j) => actualPaddingCoefficient q *
        positivePrimeWeight d.primeFactors ((a j + x.val : ℤ) + site j d q) *
          if (q : ℤ) ∣ ((a j + x.val : ℤ) + site j d q) ∧
            bad j ((a j + x.val : ℤ) + site j d q) then 1 else 0)) ≤ rare := by
    apply sum_le_sum
    intro j hj
    apply sum_le_sum
    intro d hd'
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro q hq hnot
    unfold uniformAverage
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro x hx
    apply mul_nonneg (mul_nonneg (actualPaddingCoefficient_nonneg q) (positivePrimeWeight_nonneg _ _))
    split_ifs <;> norm_num
  have hsplit' : fullMaskSourceCost P Q R bins η center L K W eligible bad site a N ≤
      pad + deg + rare := by
    change fullMaskSourceCost P Q R bins η center L K W eligible bad site a N ≤
      pad + deg + _ at hsplit
    linarith only [hsplit, hfiltered]
  have hpad' : pad ≤ S * V * (2 : ℝ) ^ J * (Cp / K + L ^ (-100 : ℝ)) +
      2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)) := by
    change pad / S ≤ (2 : ℝ) ^ J * V * (Cp / K + L ^ (-100 : ℝ)) +
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9))) / S at hpad
    have hx := (div_le_iff₀ (paddingTiltNormalizer_pos Q)).mp hpad
    rw [add_mul, div_mul_cancel₀ _ (paddingTiltNormalizer_pos Q).ne'] at hx
    convert hx using 1 <;> ring
  have hdeg' : deg ≤ S * V * (2 : ℝ) ^ J * Real.exp (-2 * W * J) +
      bins.card * D.card * R.card * Real.exp (-(L ^ 9)) := by
    rw [← hPeq] at hdeg
    change deg ≤ ((2 : ℝ) ^ J * V) * S * Real.exp (-2 * W * J) +
      bins.card * D.card * R.card * Real.exp (-(L ^ 9)) at hdeg
    convert hdeg using 1 <;> ring
  have hn := normalize_three_deletion_costs
    (fullMaskSourceCost P Q R bins η center L K W eligible bad site a N) pad deg rare
    S V ((2 : ℝ) ^ J) (Cp / K + L ^ (-100 : ℝ))
    (Real.exp (-2 * W * J)) (Real.exp (-L ^ (9 / 10 : ℝ)))
    (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)))
    (bins.card * D.card * R.card * Real.exp (-(L ^ 9)))
    (bins.card * D.card * R.card * Real.exp (-(L ^ 9)))
    hS hV (Real.exp_pos _).le hsplit' hpad' hdeg' hrare
  have heq :
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)) +
        bins.card * D.card * R.card * Real.exp (-(L ^ 9)) +
        bins.card * D.card * R.card * Real.exp (-(L ^ 9))) / (S * V) ≤
      Real.exp (-L ^ (9 / 10 : ℝ)) := by
    convert herror using 1 <;> ring
  change _ / (S * V) ≤ _
  linarith only [hn, heq]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperFullSourceDeletion
