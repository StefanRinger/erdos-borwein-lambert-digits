import LambertDigits.Additive.SingleCellRestoration
import LambertDigits.Additive.ColoredPhaseHitCounts
import LambertDigits.Additive.ColoredPhaseRestorationMean

/-! # Exact phase count tests and their genuine incidence restoration -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The complete arithmetic phase test is exactly the actual inner count test. -/
theorem fullArithmeticPhaseCountMean (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell-x₀) (a n : ℕ) (b : Fin g) (φ : ℕ → ℝ)
    (hpos : ∀ d ∈ ds, 0 < d)
    (hcover : ∀ d ∈ ds, ∀ j ∈ Icc 1 L, sourceShift d a j ∈ T) :
    singleCellPathMean (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True)) φ =
      arithmeticPhaseCountMean w ds x₀ ell L a n g b φ := by
  unfold singleCellPathMean arithmeticPhaseCountMean
  congr 1
  simp_rw [fullArithmeticPhaseHitsEqInner w ds T x₀ ell L hg hx hphase a n b hpos hcover]
  calc
    _ = ∑ dx : {dx // dx ∈ phaseCells ds x₀ ell a g b},
        φ (arithmeticInnerCount w (coverIndex dx.val.1 n) L dx.val.2) :=
      Fintype.sum_equiv (phaseCellCode ds x₀ ell hg hx hphase a b).symm _ _ (fun _ => rfl)
    _ = _ := Finset.sum_coe_sort (phaseCells ds x₀ ell a g b)
      (fun dx : ℕ × ℕ => φ (arithmeticInnerCount w (coverIndex dx.1 n) L dx.2))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every retained actual list is a literal sublist of its full arithmetic list. -/
theorem arithmeticPhasePathSubsetFull (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell-x₀) (a n : ℕ) (b : Fin g) (read : ℕ → Prop) (i : Fin T.card) :
    arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b read i ⊆
      arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True) i := by
  rw [arithmeticPhasePathEqIte w ds T x₀ ell L hg hx hphase a n b read i]
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every bounded actual count test changes by at most twice the original
number of deleted incidences per phase cell. -/
theorem arithmeticPhaseTestDeletion (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell-x₀) (a n : ℕ) (b : Fin g) (read : ℕ → Prop)
    (φ : ℕ → ℝ) (hφ0 : ∀ n, 0 ≤ φ n) (hφ1 : ∀ n, φ n ≤ 1) :
    |singleCellPathMean (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b read) φ-
      singleCellPathMean (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True)) φ| ≤
        2*phaseReadDeletionCost ds T x₀ ell L a g read := by
  have h := singleCellPathMeanRestoration _ _
    (arithmeticPhasePathSubsetFull w ds T x₀ ell L hg hx hphase a n b read) φ hφ0 hφ1
  apply h.trans
  have hsum : (∑ i : Fin T.card,
      ((arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True) i \
        arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b read i).card : ℝ)) ≤
      ∑ t ∈ T, if read t then (0 : ℝ) else (shiftIncidences ds L a t).card := by
    calc
      _ ≤ ∑ i : Fin T.card, if read (coloredOffsetEquiv T i).val then (0 : ℝ) else
          (shiftIncidences ds L a (coloredOffsetEquiv T i).val).card := by
        apply sum_le_sum
        intro i hi
        rw [arithmeticPhasePathEqIte w ds T x₀ ell L hg hx hphase a n b read i]
        split_ifs
        · simp
        · rw [sdiff_empty]
          unfold arithmeticPhasePath
          rw [encodePhaseCellsCard _ _ _ _ _ _ _ _ _ (arithmeticPhaseTargetsSubset _ _ _ _ _ _ _ _ _ _ _)]
          exact_mod_cast arithmeticPhaseTargetsCardLe w ds x₀ ell L a n g b (fun _ => True)
            (coloredOffsetEquiv T i).val
      _ = ∑ t : Offset T, if read t.val then (0 : ℝ) else (shiftIncidences ds L a t.val).card :=
        Fintype.sum_equiv (coloredOffsetEquiv T) _ _ (fun _ => rfl)
      _ = _ := Finset.sum_coe_sort T
        (fun t => if read t then (0 : ℝ) else (shiftIncidences ds L a t).card)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num))
    (Nat.cast_nonneg _)).trans_eq (by unfold phaseReadDeletionCost; ring)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every original field count test is the actual full-colour coupling mean,
with the same dependent remainder and the unchanged uniform class law. -/
theorem coloredPhaseFieldTestMean (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ)
    (ds T primes : Finset ℕ) (hC : ∀ p ∈ primes, w p ≤ C)
    (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀) (b : Fin g) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (read : Fin Q → ℕ → Prop) (φ : ℕ → ℝ) :
    singleCellTestMean
      (coloredPhaseField w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read) φ =
      (1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
        singleCellPathMean
          (coloredModelPhasePath w C cap upper ds T x₀ ell L Q hg hx hphase a.val b (read a) nz) φ) := by
  rw [singleCellTestMeanExpectation,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [coloredPhaseFieldInitialWeight,one_div]
  congr 1
  exact coloredPhaseFieldExpectation w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read a _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A pointwise bounded difference stays bounded under the original joint law. -/
theorem originalMeanDifferenceLe {A : Type} (p : DiscreteDistribution A)
    (f g : A → ℝ) (D : ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1)
    (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1)
    (hfg : ∀ a, |f a-g a| ≤ D) : |p.mean f-p.mean g| ≤ D := by
  have hmean (u v : A → ℝ) (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
      (hv0 : ∀ a, 0 ≤ v a) (hv1 : ∀ a, v a ≤ 1) (huv : ∀ a, u a ≤ v a+D) :
      p.mean u ≤ p.mean v+D := by
    have hv := p.mean_summable v hv0 hv1
    have hD := p.sum.summable.mul_right D
    calc
      _ ≤ p.mean (fun a => v a+D) := p.mean_le_mean _ _
        (p.mean_summable u hu0 hu1) (by simpa only [mul_add] using hv.add hD) huv
      _ = _ := by rw [p.mean_add _ _ hv hD,p.mean_const]
  have h1 := hmean f g hf0 hf1 hg0 hg1 (fun a => by linarith [(abs_le.mp (hfg a)).2])
  have h2 := hmean g f hg0 hg1 hf0 hf1 (fun a => by linarith [(abs_le.mp (hfg a)).1])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end LambertDigits.Additive
