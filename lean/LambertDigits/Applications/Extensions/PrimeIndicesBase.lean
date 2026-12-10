import LambertDigits.Applications.Extensions.PrimeIndexArithmetic
import LambertDigits.Pisot.Twist.FibonacciSequences

/-! Prime-index applications of the Pisot theorem.
The original series definitions are retained; this file alone does
not include thin changes of arbitrary natural index sets.
-/
noncomputable section
namespace LambertDigits.Applications.Extensions

/-- Paper: cor:prime-index (Corollary 9.18), the exact prime-set torus criterion.
-/
theorem primeMinusSeriesHaarIff
    {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Twist.primeMinusSeries β A) (LambertDigits.Pisot.Geometry.pisotDegree β)) ↔
      LambertDigits.Pisot.Twist.PrimeReciprocalDivergence A := by
  have ht := periodicTwistTorus β hβ (LambertDigits.Pisot.Twist.primeOddCount A)
    (LambertDigits.Pisot.Twist.primeOddCount_additive A) ⟨1, LambertDigits.Pisot.Twist.primeOddCount_primePowerBound A⟩
    (fun _ => 0) (by simp) LambertDigits.Pisot.Twist.chiOdd (fun _ => 0) 2 (by decide)
    LambertDigits.Pisot.Twist.chiOdd_periodic (fun _ => rfl) LambertDigits.Pisot.Twist.chiOdd_reducedNonzero
  rw [LambertDigits.Pisot.Twist.twistSeries_zero_perturbations,
    ← LambertDigits.Pisot.Twist.primeMinusSeries_eq_betaSeries hβ.1 A hA] at ht
  exact ht.symm.trans (LambertDigits.Pisot.Twist.primeOddCount_active_iff A hA)

/-- Paper: cor:prime-index (Corollary 9.18), the exact prime-set torus criterion.
-/
theorem primePlusKernelSeriesHaarIff
    {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Twist.primePlusKernelSeries β A) (LambertDigits.Pisot.Geometry.pisotDegree β)) ↔
      LambertDigits.Pisot.Twist.PrimeReciprocalDivergence A := by
  have ht := periodicTwistTorus β hβ (LambertDigits.Pisot.Twist.primeFourFunction A)
    (LambertDigits.Pisot.Twist.primeFourFunction_additive A) ⟨1, LambertDigits.Pisot.Twist.primeFourFunction_primePowerBound A⟩
    (fun _ => 0) (by simp) LambertDigits.Pisot.Twist.chiFour (fun _ => 0) 4 (by decide)
    LambertDigits.Pisot.Twist.chiFour_periodic (fun _ => rfl) LambertDigits.Pisot.Twist.chiFour_reducedNonzero
  rw [LambertDigits.Pisot.Twist.twistSeries_zero_perturbations,
    ← LambertDigits.Pisot.Twist.primePlusKernelSeries_eq_betaSeries hβ.1 A hA] at ht
  exact ht.symm.trans (LambertDigits.Pisot.Twist.primeFourFunction_active_iff A hA)

/-- Paper: cor:prime-index (Corollary 9.18), the exact prime-set torus criterion.
-/
theorem primePlusSeriesHaarIff
    {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Twist.primePlusSeries β A) (LambertDigits.Pisot.Geometry.pisotDegree β)) ↔
      LambertDigits.Pisot.Twist.PrimeReciprocalDivergence A := by
  have ht := periodicTwistTorus β hβ (LambertDigits.Pisot.Twist.primeOddCount A)
    (LambertDigits.Pisot.Twist.primeOddCount_additive A) ⟨1, LambertDigits.Pisot.Twist.primeOddCount_primePowerBound A⟩
    (fun _ => 0) (by simp) LambertDigits.Pisot.Twist.chiAlt (LambertDigits.Pisot.Twist.primeTwoCorrection A) 4 (by decide)
    LambertDigits.Pisot.Twist.chiAlt_periodic_four (LambertDigits.Pisot.Twist.primeTwoCorrection_periodic A)
    (LambertDigits.Pisot.Twist.chiAlt_reducedNonzero 4)
  rw [LambertDigits.Pisot.Twist.twistSeries_zero_thin,
    ← LambertDigits.Pisot.Twist.primePlusSeries_eq_betaSeries hβ.1 A hA] at ht
  exact ht.symm.trans (LambertDigits.Pisot.Twist.primeOddCount_active_iff A hA)

/-- Paper: cor:prime-index (Corollary 9.18), the exact prime-set torus criterion.
-/
theorem primeUSeriesHaarIff
    {k ε : ℤ} (hp : LambertDigits.Pisot.Transfer.QuadraticParameters k ε)
    (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k ε)
      (LambertDigits.Pisot.Twist.primeUSeries k ε A) (LambertDigits.Pisot.Geometry.pisotDegree (LambertDigits.Pisot.Transfer.quadraticBeta k ε))) ↔
      LambertDigits.Pisot.Twist.PrimeReciprocalDivergence A := by
  have hβ := LambertDigits.Pisot.Transfer.quadraticBeta_isPisot hp
  let t := if ε = -1 then LambertDigits.Pisot.Twist.primePlusKernelSeries (LambertDigits.Pisot.Transfer.quadraticBeta k ε) A
    else LambertDigits.Pisot.Twist.primeMinusSeries (LambertDigits.Pisot.Transfer.quadraticBeta k ε) A
  have ht : LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k ε) t
      (LambertDigits.Pisot.Geometry.pisotDegree (LambertDigits.Pisot.Transfer.quadraticBeta k ε))) ↔
      LambertDigits.Pisot.Twist.PrimeReciprocalDivergence A := by
    dsimp [t]
    split_ifs
    · exact primePlusKernelSeriesHaarIff hβ A hA
    · exact primeMinusSeriesHaarIff hβ A hA
  have hn : ¬ LambertDigits.Pisot.Twist.PrimeReciprocalDivergence A → LambertDigits.Pisot.Geometry.MeanPeriodicApproximation
      (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k ε) t
        (LambertDigits.Pisot.Geometry.pisotDegree (LambertDigits.Pisot.Transfer.quadraticBeta k ε))) := by
    intro hnd
    dsimp [t]
    split_ifs
    · exact LambertDigits.Pisot.Twist.primePlusKernelSeries_meanPeriodic_of_not_divergent hβ A hA hnd
    · exact LambertDigits.Pisot.Twist.primeMinusSeries_meanPeriodic_of_not_divergent hβ A hA hnd
  have hs : LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k ε)
      (Real.sqrt (LambertDigits.Pisot.Transfer.quadraticDiscriminant k ε) * t)
      (LambertDigits.Pisot.Geometry.pisotDegree (LambertDigits.Pisot.Transfer.quadraticBeta k ε))) ↔
      LambertDigits.Pisot.Twist.PrimeReciprocalDivergence A := by
    constructor
    · intro hH
      by_contra hnd
      exact LambertDigits.Pisot.Geometry.not_haarGeneric_of_powerOrbit_meanPeriodic hβ
        (LambertDigits.Pisot.Twist.meanPeriodicApproximation_quadratic_scale hp t (hn hnd)) hH
    · intro hd
      have hH := ht.mpr hd
      rw [LambertDigits.Pisot.Transfer.quadraticBeta_degree hp] at hH ⊢
      exact LambertDigits.Pisot.Transfer.haarGeneric_quadratic_scale hp t hH
  rw [LambertDigits.Pisot.Twist.primeUSeries_eq_binet hp A hA]
  exact (LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_add_iff hβ
    (LambertDigits.Pisot.Twist.meanPeriodicApproximation_rational hβ (LambertDigits.Pisot.Twist.primeUTwoTerm k A))).trans hs

/-- Paper: cor:prime-index (Corollary 9.18), the exact prime-set torus criterion.
-/
theorem primeVSeriesHaarIff
    {k ε : ℤ} (hp : LambertDigits.Pisot.Transfer.QuadraticParameters k ε)
    (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit (LambertDigits.Pisot.Transfer.quadraticBeta k ε)
      (LambertDigits.Pisot.Twist.primeVSeries k ε A) (LambertDigits.Pisot.Geometry.pisotDegree (LambertDigits.Pisot.Transfer.quadraticBeta k ε))) ↔
      LambertDigits.Pisot.Twist.PrimeReciprocalDivergence A := by
  have hβ := LambertDigits.Pisot.Transfer.quadraticBeta_isPisot hp
  rw [LambertDigits.Pisot.Twist.primeVSeries_eq_binet hp A hA]
  apply (LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_add_iff hβ
    (LambertDigits.Pisot.Twist.meanPeriodicApproximation_rational hβ (LambertDigits.Pisot.Twist.primeVTwoTerm k ε A))).trans
  split_ifs
  · exact primeMinusSeriesHaarIff hβ A hA
  · exact primePlusKernelSeriesHaarIff hβ A hA

/-- Paper: cor:prime-index (Corollary 9.18), the complete prime-set portion.
The additional thin-change conclusion is handled separately.
-/
theorem primeIndexBase : LambertDigits.Pisot.Twist.primeIndexStatement := by
  have hU : ∀ (k ε : ℤ) (hp : LambertDigits.Pisot.Transfer.QuadraticParameters k ε)
      (A : Set ℕ), (∀ p ∈ A, p.Prime) →
      (LambertDigits.Pisot.Geometry.IsBetaNormal (LambertDigits.Pisot.Transfer.quadraticBeta k ε) (LambertDigits.Pisot.Twist.primeUSeries k ε A) ↔
        LambertDigits.Pisot.Twist.PrimeReciprocalDivergence A) :=
    fun k ε hp A hA =>
      (LambertDigits.Pisot.Parry.lemma_9_2_ii (LambertDigits.Pisot.Transfer.quadraticBeta_isPisot hp) _).trans
        (primeUSeriesHaarIff hp A hA)
  have hV : ∀ (k ε : ℤ) (hp : LambertDigits.Pisot.Transfer.QuadraticParameters k ε)
      (A : Set ℕ), (∀ p ∈ A, p.Prime) →
      (LambertDigits.Pisot.Geometry.IsBetaNormal (LambertDigits.Pisot.Transfer.quadraticBeta k ε) (LambertDigits.Pisot.Twist.primeVSeries k ε A) ↔
        LambertDigits.Pisot.Twist.PrimeReciprocalDivergence A) :=
    fun k ε hp A hA =>
      (LambertDigits.Pisot.Parry.lemma_9_2_ii (LambertDigits.Pisot.Transfer.quadraticBeta_isPisot hp) _).trans
        (primeVSeriesHaarIff hp A hA)
  have hUnot : ∀ (k ε : ℤ) (hp : LambertDigits.Pisot.Transfer.QuadraticParameters k ε)
      (A : Set ℕ), (∀ p ∈ A, p.Prime) → LambertDigits.Pisot.Twist.PrimeReciprocalDivergence A →
      LambertDigits.Pisot.Twist.primeUSeries k ε A ∉ IntermediateField.adjoin ℚ
        ({LambertDigits.Pisot.Transfer.quadraticBeta k ε} : Set ℝ) :=
    fun k ε hp A hA hd =>
      LambertDigits.Pisot.Geometry.not_mem_adjoin_of_powerOrbit_haar (LambertDigits.Pisot.Transfer.quadraticBeta_isPisot hp)
        ((primeUSeriesHaarIff hp A hA).mpr hd)
  have hVnot : ∀ (k ε : ℤ) (hp : LambertDigits.Pisot.Transfer.QuadraticParameters k ε)
      (A : Set ℕ), (∀ p ∈ A, p.Prime) → LambertDigits.Pisot.Twist.PrimeReciprocalDivergence A →
      LambertDigits.Pisot.Twist.primeVSeries k ε A ∉ IntermediateField.adjoin ℚ
        ({LambertDigits.Pisot.Transfer.quadraticBeta k ε} : Set ℝ) :=
    fun k ε hp A hA hd =>
      LambertDigits.Pisot.Geometry.not_mem_adjoin_of_powerOrbit_haar (LambertDigits.Pisot.Transfer.quadraticBeta_isPisot hp)
        ((primeVSeriesHaarIff hp A hA).mpr hd)
  have hp1 : LambertDigits.Pisot.Transfer.QuadraticParameters 1 (-1) := Or.inl ⟨rfl, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k ε hp A hA
    exact ⟨hU k ε hp A hA, hV k ε hp A hA, fun hd => ⟨hUnot k ε hp A hA hd, hVnot k ε hp A hA hd⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have ht := (hU 1 (-1) hp1 {p : ℕ | p.Prime} (fun _ h => h)).mpr
        LambertDigits.Pisot.Twist.primeReciprocalDivergence_all
      simpa only [LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one, LambertDigits.Pisot.Twist.primeUSeries_one_neg_one] using ht
    · have ht := (hV 1 (-1) hp1 {p : ℕ | p.Prime} (fun _ h => h)).mpr
        LambertDigits.Pisot.Twist.primeReciprocalDivergence_all
      simpa only [LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one, LambertDigits.Pisot.Twist.primeVSeries_one_neg_one] using ht
    · apply LambertDigits.Pisot.Twist.not_mem_sqrt_five_of_not_mem_goldenRatio
      simpa only [LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one, LambertDigits.Pisot.Twist.primeUSeries_one_neg_one] using
        hUnot 1 (-1) hp1 {p : ℕ | p.Prime} (fun _ h => h) LambertDigits.Pisot.Twist.primeReciprocalDivergence_all
    · apply LambertDigits.Pisot.Twist.not_mem_sqrt_five_of_not_mem_goldenRatio
      simpa only [LambertDigits.NumberFields.Quadratic.quadraticBeta_one_neg_one, LambertDigits.Pisot.Twist.primeVSeries_one_neg_one] using
        hVnot 1 (-1) hp1 {p : ℕ | p.Prime} (fun _ h => h) LambertDigits.Pisot.Twist.primeReciprocalDivergence_all
  · intro β hβ A hA
    exact (LambertDigits.Pisot.Parry.lemma_9_2_ii hβ _).trans (primePlusSeriesHaarIff hβ A hA)

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.primeMinusSeriesHaarIff
#print axioms LambertDigits.Applications.Extensions.primePlusKernelSeriesHaarIff
#print axioms LambertDigits.Applications.Extensions.primePlusSeriesHaarIff
#print axioms LambertDigits.Applications.Extensions.primeUSeriesHaarIff
#print axioms LambertDigits.Applications.Extensions.primeVSeriesHaarIff
#print axioms LambertDigits.Applications.Extensions.primeIndexBase
