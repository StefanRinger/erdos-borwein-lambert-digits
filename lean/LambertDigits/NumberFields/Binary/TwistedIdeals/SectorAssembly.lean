import LambertDigits.NumberFields.Binary.TwistedIdeals.SectorArithmetic

/-! # Exact assembly of all real sign sectors in an integral ideal lattice -/
noncomputable section
open Set Finset NumberField NumberField.mixedEmbedding Module MeasureTheory
open NumberField.mixedEmbedding.fundamentalCone
open scoped Classical NNReal Pointwise nonZeroDivisors
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]

/-- The actual real-coordinate signs of a mixed-space point. -/
def actualConeSigns (x : mixedSpace K) : ConeSigns K := fun w => decide (x.1 w < 0)

/-- Every genuine cone point belongs to exactly its actual real sign sector. -/
theorem coneSignRegion_iff_actualSigns {x : mixedSpace K} (hx : x ∈ fundamentalCone K)
    (s : ConeSigns K) : x ∈ coneSignRegion K s ↔ actualConeSigns K x = s := by
  have hn (w : {w : NumberField.InfinitePlace K // NumberField.InfinitePlace.IsReal w}) : x.1 w ≠ 0 := by
    have hp := normAtPlace_pos_of_mem hx w.1
    rw [normAtPlace_apply_of_isReal w.2] at hp
    exact norm_pos_iff.mp hp
  constructor
  · intro hs
    funext w
    have hw := hs w
    cases hsw : s w <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    · simp [actualConeSigns, not_lt.mpr hw.le]
    · simp [actualConeSigns, hw]
  · intro hs w
    rw [← hs]
    dsimp [actualConeSigns]
    by_cases hw : x.1 w < 0
    · simpa [hw] using hw
    · simpa [hw] using lt_of_le_of_ne (le_of_not_gt hw) (Ne.symm (hn w))

variable (J : (Ideal (𝓞 K))⁰)

/-- The literal full norm-one cone in the ideal lattice coordinates. -/
def idealConeRegion : Set (Fin (finrank ℚ K) → ℝ) :=
  idealRealCoordinates K J ⁻¹' normLeOne K

theorem idealConeRegion_bounded : Bornology.IsBounded (idealConeRegion K J) :=
  (idealRealCoordinates K J).antilipschitz.isBounded_preimage (isBounded_normLeOne K)

/-- All actual integer points in a positive or zero dilate of this cone. -/
def idealConePoints (R : ℝ) : Finset (Fin (finrank ℚ K) → ℤ) :=
  integerPoints (R • idealConeRegion K J) ((idealConeRegion_bounded K J).smul₀ R)

theorem mem_idealConePoints_iff {R : ℝ} (hR : 0 < R) (x : Fin (finrank ℚ K) → ℤ) :
    x ∈ idealConePoints K J R ↔
      mixedEmbedding K (idealIntegerMap K J x : K) ∈ fundamentalCone K ∧
      ((Algebra.norm ℤ (idealIntegerMap K J x)).natAbs : ℝ) ≤ R ^ finrank ℚ K := by
  rw [idealConePoints, mem_integerPoints]
  change (fun i => (x i : ℝ)) ∈ R • ((idealRealCoordinates K J) ⁻¹' normLeOne K) ↔ _
  rw [mem_smul_linear_preimage_iff, idealRealCoordinates_intCast,
    mem_smul_normLeOne_iff K hR, mixed_norm_integer]

/-- Each sector set is exactly a fibre of the actual sign map. -/
theorem idealSectorPoints_eq_filter (s : ConeSigns K) {R : ℝ} (hR : 0 < R) :
    integerPoints (R • idealSectorRegion K J s) ((idealSectorRegion_bounded K J s).smul₀ R) =
      (idealConePoints K J R).filter (fun x =>
        actualConeSigns K (mixedEmbedding K (idealIntegerMap K J x : K)) = s) := by
  ext x
  rw [mem_idealSectorPoints_iff K J s hR, Finset.mem_filter, mem_idealConePoints_iff K J hR]
  constructor
  · intro hx
    exact ⟨⟨hx.1, hx.2.2⟩, (coneSignRegion_iff_actualSigns K hx.1 s).mp hx.2.1⟩
  · intro hx
    exact ⟨hx.1.1, (coneSignRegion_iff_actualSigns K hx.1.1 s).mpr hx.2, hx.1.2⟩

/-- The actual absolute-norm weighted sum over the full ideal cone. -/
def idealConeSum (q : ℕ) (χ : ZMod q → ℝ) (R : ℝ) : ℝ :=
  ∑ x ∈ idealConePoints K J R,
    χ (((Algebra.norm ℤ (idealIntegerMap K J x)).natAbs / Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ZMod q)

/-- Its actual volume-main coefficient is the sum of the genuine sector coefficients. -/
def idealConeMainCoefficient (q : ℕ) (χ : ZMod q → ℝ) : ℝ :=
  ∑ s : ConeSigns K, idealSectorMainCoefficient K J s q χ

/-- The literal sector sums add exactly to the full absolute-norm weighted sum. -/
theorem idealConeSum_eq_sum_sectors (q : ℕ) (χ : ZMod q → ℝ) {R : ℝ} (hR : 0 < R) :
    idealConeSum K J q χ R = ∑ s : ConeSigns K, idealSectorSum K J s q χ R := by
  unfold idealConeSum
  rw [← Finset.sum_fiberwise (idealConePoints K J R)
    (fun x => actualConeSigns K (mixedEmbedding K (idealIntegerMap K J x : K)))]
  apply Finset.sum_congr rfl
  intro s hs
  unfold idealSectorSum scaledIntegerSum
  rw [idealSectorPoints_eq_filter K J s hR]
  apply Finset.sum_congr rfl
  intro x hx
  have hc := (mem_idealConePoints_iff K J hR x).mp (Finset.mem_filter.mp hx).1
  have hsign := (coneSignRegion_iff_actualSigns K hc.1 s).mpr (Finset.mem_filter.mp hx).2
  exact (idealSectorWeight_eq_norm_weight K J s q χ x hsign).symm

/-- The complete actual integral-ideal cone sum retains a uniform geometric error. -/
theorem idealConeSum_with_main_term :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 0 < q → ∀ χ : ZMod q → ℝ,
      (∀ z, |χ z| ≤ 1) → ∀ R : ℝ, 0 < R →
      |idealConeSum K J q χ R - idealConeMainCoefficient K J q χ * R ^ finrank ℚ K| ≤
        C * ((q : ℝ) ^ finrank ℚ K + q * R ^ (finrank ℚ K - 1)) := by
  choose C hC h using idealSectorSum_with_main_term K J
  refine ⟨∑ s, C s, Finset.sum_nonneg (fun s hs => hC s), ?_⟩
  intro q hq χ hχ R hR
  rw [idealConeSum_eq_sum_sectors K J q χ hR, idealConeMainCoefficient, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ s : ConeSigns K, |idealSectorSum K J s q χ R -
        idealSectorMainCoefficient K J s q χ * R ^ finrank ℚ K| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : ConeSigns K, C s * ((q : ℝ) ^ finrank ℚ K + q * R ^ (finrank ℚ K - 1)) :=
      Finset.sum_le_sum (fun s hs => h s q hq χ hχ R hR)
    _ = _ := (Finset.sum_mul ..).symm

end LambertDigits.NumberFields.Binary.TwistedIdeals
