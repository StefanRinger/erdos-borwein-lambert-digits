import LambertDigits.Additive.ActiveRemainderCap

/-! # The common arithmetic comparison exceptions at the true active scale

Small-prime saturation is periodic under the actual saturated modulus.
Large-square errors are estimated on the real sample n+t, with t in the
actual reading set. Their rates absorb this finite offset union.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a truly Q-periodic observable has its exact residue mean under the original AP-class source. -/
theorem sampleMeanEqResidueMean {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 2*(Q : ℝ) ≤ N) (f : ℕ → ℝ)
    (hclass : ∀ n a : ℕ, Nat.ModEq Q n a → f n = f a) :
    samplesMean N Q f = residueAverage Q f := by
  have hmean (a : ℕ) : classesMean N Q a f = f a := by
    have hc : ((initialClass N Q a).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr (initial_class_nonempty (s := a) hQ hN)).ne'
    unfold classesMean
    have heq : (∑ n ∈ initialClass N Q a, f n) =
        ∑ _n ∈ initialClass N Q a, f a :=
      sum_congr rfl (fun n hn => hclass n a (mem_filter.mp hn).2)
    rw [heq]
    simp [hc]
  unfold samplesMean residueAverage
  simp_rw [hmean]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual small-prime saturation event on all read n+t. -/
def smallSaturationFailure (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) (n : ℕ) : Prop :=
  ∃ t ∈ offsets w C' g Y, ∃ p ∈ (primeCutoff w Y).primesLE,
    p ^ modulusExponent w Y p ∣ n+t

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the mass of actual small saturation under the unchanged AP source. -/
def smallSaturationMass (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) : ℝ :=
  samplesMean (sampleScale w Y) (modulus w Y)
    (fun n => if smallSaturationFailure w C' g Y n then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual common large-square event is evaluated before the exact source quotient. -/
def largeSquareFailure (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) (n : ℕ) : Prop :=
  ∃ t ∈ offsets w C' g Y, ∃ p : ℕ,
    p.Prime ∧ primeCutoff w Y < p ∧ p^2 ∣ n+t

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the mass of actual large-square failure under the unchanged AP source. -/
def largeSquareMass (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) : ℝ :=
  samplesMean (sampleScale w Y) (modulus w Y)
    (fun n => if largeSquareFailure w C' g Y n then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every stated small prime power divides the actual saturated modulus. -/
theorem primePowerDvdModulus (w : ℕ → ℕ) (Y : ℝ) {p : ℕ}
    (hp : p ∈ (primeCutoff w Y).primesLE) :
    p ^ modulusExponent w Y p ∣ modulus w Y :=
  Finset.dvd_prod_of_mem (fun q => q ^ modulusExponent w Y q) hp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the common saturation event is genuinely periodic in the original modulus. -/
theorem smallSaturationModEq (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) {n a : ℕ}
    (hna : Nat.ModEq (modulus w Y) n a) :
    smallSaturationFailure w C' g Y n ↔ smallSaturationFailure w C' g Y a := by
  simp only [smallSaturationFailure]
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  exact (hna.add_right t).dvd_iff (primePowerDvdModulus w Y hp)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), absence of the true saturation event supplies the valuation field required by the arithmetic landing. -/
theorem smallValuationAtOffset {w : ℕ → ℕ} {C' : ℝ} {g : ℕ} {Y : ℝ} {n t : ℕ}
    (hgood : ¬smallSaturationFailure w C' g Y n) (ht : t ∈ offsets w C' g Y)
    {p : ℕ} (hp : p.Prime) (hP : p ≤ primeCutoff w Y) :
    (n+t).factorization p ≤ (modulus w Y).factorization p := by
  by_cases hnt : n+t = 0
  · simp [hnt]
  have hpP : p ∈ (primeCutoff w Y).primesLE := Nat.mem_primesLE.mpr ⟨hP,hp⟩
  have hQval : modulusExponent w Y p ≤ (modulus w Y).factorization p :=
    (hp.pow_dvd_iff_le_factorization (modulusPos w Y).ne').mp (primePowerDvdModulus w Y hpP)
  have hval : (n+t).factorization p < modulusExponent w Y p := by
    apply lt_of_not_ge
    intro hge
    exact hgood ⟨t,ht,p,hpP,(hp.pow_dvd_iff_le_factorization hnt).mpr hge⟩
  exact hval.le.trans hQval

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), absence of the common square event supplies the literal large-prime squarefree landing condition. -/
theorem noLargeSquareAtOffset {w : ℕ → ℕ} {C' : ℝ} {g : ℕ} {Y : ℝ} {n t : ℕ}
    (hgood : ¬largeSquareFailure w C' g Y n) (ht : t ∈ offsets w C' g Y)
    {p : ℕ} (hp : p.Prime) (hP : primeCutoff w Y < p) : ¬p^2 ∣ n+t :=
  fun hsq => hgood ⟨t,ht,p,hp,hP,hsq⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual saturation exception has nonnegative AP mass. -/
theorem smallSaturationMassNonneg (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) :
    0 ≤ smallSaturationMass w C' g Y := by
  rw [smallSaturationMass,← sum_point_mass_mul (modulusPos w Y)]
  exact sum_nonneg fun n _ => mul_nonneg (point_mass_nonneg _ _ n) (by split_ifs <;> norm_num)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual large-square exception has nonnegative AP mass. -/
theorem largeSquareMassNonneg (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) (Y : ℝ) :
    0 ≤ largeSquareMass w C' g Y := by
  rw [largeSquareMass,← sum_point_mass_mul (modulusPos w Y)]
  exact sum_nonneg fun n _ => mul_nonneg (point_mass_nonneg _ _ n) (by split_ifs <;> norm_num)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the inherited saturation bound applies to the actual active modulus and actual offset set. -/
theorem smallSaturationMassBoundAtScale (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) {Y : ℝ}
    (hξ : 0 < activeScale w Y) (hN : 2*(modulus w Y : ℝ) ≤ sampleScale w Y) :
    smallSaturationMass w C' g Y ≤
      (offsets w C' g Y).card * (primeCutoff w Y : ℝ) * activeScale w Y ^ (-30 : ℝ) := by
  rw [smallSaturationMass,sampleMeanEqResidueMean (modulusPos w Y) hN _
    (fun n a hna => by rw [propext (smallSaturationModEq w C' g Y hna)])]
  have h := LambertDigits.Arithmetic.Model.PaperParameter.saturation_bound (parameterIndex w Y)
    (by simpa only [parameterIndexLambda] using hξ) (offsets w C' g Y)
  simp only [← modulusEqPaper,← primeCutoffEqPaper,← modulusExponentEqPaper,parameterIndexLambda] at h
  convert h using 1
  congr 1
  funext n
  unfold smallSaturationFailure
  split_ifs <;> rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the inherited large-square sample bound uses the genuine source height and genuine offsets. -/
theorem largeSquareMassBoundAtScale (w : ℕ → ℕ) (C' : ℝ) (g : ℕ) {Y : ℝ}
    (hP : 0 < primeCutoff w Y) (hN : 4*(modulus w Y : ℝ) ≤ sampleScale w Y)
    (hT : ∀ t ∈ offsets w C' g Y, (t : ℝ) ≤ sampleScale w Y) :
    largeSquareMass w C' g Y ≤ 6*(offsets w C' g Y).card/(primeCutoff w Y : ℝ) := by
  rw [largeSquareMass,← sum_point_mass_mul (modulusPos w Y)]
  convert sample_large_squares_le (modulusPos w Y) hP hN (offsets w C' g Y) hT using 1
  apply sum_congr rfl
  intro n hn
  congr 1
  unfold largeSquareFailure
  split_ifs <;> rfl

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.smallSaturationMassBoundAtScale
#print axioms LambertDigits.Additive.Active.largeSquareMassBoundAtScale
