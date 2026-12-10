import LambertDigits.Certificates.Q2MassData
import LambertDigits.Certificates.ExpWeights
import LambertDigits.Certificates.Constants.NumericsRemainder

/-!
# The finite Poisson product under the actual prefix law

The comparison is established on the existing infinite column product.
Truncation loses mass; at no point is it renormalized.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace LambertDigits.Certificates

noncomputable section

/-- The full law of the first `J` independent columns. -/
def finiteColumnLaw (ρ : Measure ℕ) (J : ℕ) : Measure (Fin J → ℕ) :=
  Measure.pi (fun _ : Fin J => ρ)

instance finiteColumnLaw_probability (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (J : ℕ) :
    IsProbabilityMeasure (finiteColumnLaw ρ J) := by
  unfold finiteColumnLaw
  infer_instance

theorem columnProduct_map_finiteColumns (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (J : ℕ) :
    (LambertDigits.Digits.Laws.columnProduct ρ).map
        (fun (ω : LambertDigits.Digits.Laws.BinarySample) (j : Fin J) => ω j.val) =
      finiteColumnLaw ρ J := by
  unfold LambertDigits.Digits.Laws.columnProduct finiteColumnLaw
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi]

theorem binaryPrefixZeroProbability_eq_finite (ρ : Measure ℕ)
    [IsProbabilityMeasure ρ] (J : ℕ) :
    LambertDigits.Certificates.Constants.binaryPrefixZeroProbability ρ J =
      (finiteColumnLaw ρ J).real
        {a | Int.fract (finiteBinaryPrefix J a) ∈ Set.Ico (0 : ℝ) (1 / 2)} := by
  have hs : MeasurableSet
      {a : Fin J → ℕ | Int.fract (finiteBinaryPrefix J a) ∈
        Set.Ico (0 : ℝ) (1 / 2)} :=
    measurableSet_Ico.preimage (by fun_prop)
  rw [LambertDigits.Certificates.Constants.binaryPrefixZeroProbability_eq_fract,
    ← columnProduct_map_finiteColumns ρ J,
    map_measureReal_apply (by fun_prop) hs]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, finiteBinaryPrefix_projection]

/-- The retained mass of the zero-digit event for column values at most `K`. -/
def finiteCutZeroMass (ρ : Measure ℕ) (J K : ℕ) : ℝ :=
  (finiteColumnLaw ρ J).real
    {a | Int.fract (finiteBinaryPrefix J a) ∈ Set.Ico (0 : ℝ) (1 / 2) ∧
      ∀ j : Fin J, a j ≤ K}

theorem finiteColumnLaw_coordinate_tail (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (J K : ℕ) (j : Fin J) :
    (finiteColumnLaw ρ J).real {a | K < a j} = ρ.real {n : ℕ | K < n} := by
  have hm := (measurePreserving_eval (fun _ : Fin J => ρ) j).map_eq
  calc
    (finiteColumnLaw ρ J).real {a | K < a j} =
        ((Measure.pi (fun _ : Fin J => ρ)).map (Function.eval j)).real
          {n : ℕ | K < n} :=
      (map_measureReal_apply (by fun_prop) (by measurability)).symm
    _ = ρ.real {n : ℕ | K < n} := by rw [hm]

/-- Union bound for every finite prefix; no assumption about later carries is used. -/
theorem binaryPrefixZeroProbability_cut_bounds (ρ : Measure ℕ)
    [IsProbabilityMeasure ρ] (J K : ℕ) :
    finiteCutZeroMass ρ J K ≤ LambertDigits.Certificates.Constants.binaryPrefixZeroProbability ρ J ∧
      LambertDigits.Certificates.Constants.binaryPrefixZeroProbability ρ J ≤ finiteCutZeroMass ρ J K +
        (J : ℝ) * ρ.real {n : ℕ | K < n} := by
  classical
  rw [binaryPrefixZeroProbability_eq_finite]
  constructor
  · exact measureReal_mono (fun a ha => ha.1)
  · let A : Set (Fin J → ℕ) :=
      {a | Int.fract (finiteBinaryPrefix J a) ∈ Set.Ico (0 : ℝ) (1 / 2)}
    let C : Set (Fin J → ℕ) := {a | a ∈ A ∧ ∀ j : Fin J, a j ≤ K}
    let E : Set (Fin J → ℕ) := ⋃ j : Fin J, {a | K < a j}
    have hAC : A ⊆ C ∪ E := by
      intro a ha
      by_cases h : ∀ j : Fin J, a j ≤ K
      · exact Or.inl ⟨ha, h⟩
      · apply Or.inr
        push Not at h
        rcases h with ⟨j, hj⟩
        exact Set.mem_iUnion.mpr ⟨j, hj⟩
    have hE : (finiteColumnLaw ρ J).real E ≤
        (J : ℝ) * ρ.real {n : ℕ | K < n} := by
      calc
        (finiteColumnLaw ρ J).real E ≤
            ∑ j : Fin J, (finiteColumnLaw ρ J).real {a | K < a j} :=
          measureReal_iUnion_fintype_le _
        _ = (J : ℝ) * ρ.real {n : ℕ | K < n} := by
          simp only [finiteColumnLaw_coordinate_tail, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (finiteColumnLaw ρ J).real A ≤ (finiteColumnLaw ρ J).real (C ∪ E) :=
        measureReal_mono hAC
      _ ≤ (finiteColumnLaw ρ J).real C + (finiteColumnLaw ρ J).real E :=
        measureReal_union_le _ _
      _ ≤ finiteCutZeroMass ρ J K + (J : ℝ) * ρ.real {n : ℕ | K < n} :=
        add_le_add le_rfl hE

private def boundedVectors (J K : ℕ) : Finset (Fin J → ℕ) :=
  Finset.univ.image (@boundedColumnVector J K)

private theorem mem_boundedVectors (J K : ℕ) (a : Fin J → ℕ) :
    a ∈ boundedVectors J K ↔ ∀ j : Fin J, a j ≤ K := by
  classical
  constructor
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩
    intro j
    exact Nat.le_of_lt_succ (b j).isLt
  · intro ha
    refine Finset.mem_image.mpr ⟨(fun j => ⟨a j, Nat.lt_succ_of_le (ha j)⟩),
      Finset.mem_univ _, ?_⟩
    rfl

theorem finiteColumnLaw_real_singleton (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (J : ℕ) (a : Fin J → ℕ) :
    (finiteColumnLaw ρ J).real {a} = ∏ j : Fin J, ρ.real {a j} := by
  simp only [finiteColumnLaw, measureReal_def, Measure.pi_singleton,
    ENNReal.toReal_prod]

/-- Exact expansion of the retained event as a finite product sum. -/
theorem finiteCutZeroMass_eq_sum (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (J K : ℕ) :
    finiteCutZeroMass ρ J K =
      ∑ a : Fin J → Fin (K + 1),
        if Int.fract (finiteBinaryPrefix J (boundedColumnVector a)) ∈
            Set.Ico (0 : ℝ) (1 / 2) then
          ∏ j : Fin J, ρ.real {(a j).val} else 0 := by
  classical
  let P : (Fin J → ℕ) → Prop :=
    fun a => Int.fract (finiteBinaryPrefix J a) ∈ Set.Ico (0 : ℝ) (1 / 2)
  let s := (boundedVectors J K).filter P
  have hs : (s : Set (Fin J → ℕ)) = {a | P a ∧ ∀ j : Fin J, a j ≤ K} := by
    ext a
    simp only [s, Finset.mem_coe, Finset.mem_filter, mem_boundedVectors,
      Set.mem_ofPred_eq]
    exact and_comm
  calc
    finiteCutZeroMass ρ J K = (finiteColumnLaw ρ J).real s := by
      rw [hs]
      rfl
    _ = ∑ a ∈ s, (finiteColumnLaw ρ J).real {a} :=
      (sum_measureReal_singleton s).symm
    _ = ∑ a ∈ boundedVectors J K, if P a then
        (finiteColumnLaw ρ J).real {a} else 0 := by
      rw [Finset.sum_filter]
    _ = ∑ a : Fin J → Fin (K + 1), if P (boundedColumnVector a) then
        (finiteColumnLaw ρ J).real {boundedColumnVector a} else 0 := by
      rw [boundedVectors, Finset.sum_image]
      exact fun a _ b _ h => boundedColumnVector_injective J K h
    _ = _ := by
      simp only [finiteColumnLaw_real_singleton, boundedColumnVector, P]

/-- The exact exponential factor of the retained Poisson product. -/
theorem poisson_finiteCutZeroMass_eq (J K : ℕ) :
    finiteCutZeroMass LambertDigits.Digits.Laws.poissonOne J K =
      (Real.exp (-1)) ^ J * finitePoissonZeroCoefficient J K := by
  classical
  rw [finiteCutZeroMass_eq_sum, finitePoissonZeroCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · simp only [LambertDigits.Digits.Laws.poissonOne, poissonMeasure_real_singleton,
      NNReal.coe_one, mul_one, one_pow]
    simp only [div_eq_mul_inv, one_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp

/-- Full measure-theoretic reduction to the finite, unnormalised coefficient. -/
theorem qTwo_prefix_finite_coefficient_bounds (J K : ℕ) :
    (Real.exp (-1)) ^ J * finitePoissonZeroCoefficient J K ≤
        LambertDigits.Certificates.Constants.binaryPrefixZeroProbability LambertDigits.Digits.Laws.poissonOne J ∧
      LambertDigits.Certificates.Constants.binaryPrefixZeroProbability LambertDigits.Digits.Laws.poissonOne J ≤
        (Real.exp (-1)) ^ J * finitePoissonZeroCoefficient J K +
          (J : ℝ) * LambertDigits.Digits.Laws.poissonOne.real {n : ℕ | K < n} := by
  simpa only [poisson_finiteCutZeroMass_eq] using
    binaryPrefixZeroProbability_cut_bounds LambertDigits.Digits.Laws.poissonOne J K

/-- The concrete Poisson cutoff, valid for every number of retained columns. -/
theorem qTwo_prefix_twenty_coefficient_bounds (J : ℕ) :
    (Real.exp (-1)) ^ J * finitePoissonZeroCoefficient J 20 ≤
        LambertDigits.Certificates.Constants.binaryPrefixZeroProbability LambertDigits.Digits.Laws.poissonOne J ∧
      LambertDigits.Certificates.Constants.binaryPrefixZeroProbability LambertDigits.Digits.Laws.poissonOne J ≤
        (Real.exp (-1)) ^ J * finitePoissonZeroCoefficient J 20 +
          (J : ℝ) * (22 / (21 * (Nat.factorial 21 : ℝ))) := by
  have h := qTwo_prefix_finite_coefficient_bounds J 20
  refine ⟨h.1, h.2.trans ?_⟩
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left poissonOne_tail_twenty_le (Nat.cast_nonneg J))

theorem qTwo_prefix_twenty_error_le (J : ℕ) :
    |LambertDigits.Certificates.Constants.binaryPrefixZeroProbability LambertDigits.Digits.Laws.poissonOne J -
        (Real.exp (-1)) ^ J * finitePoissonZeroCoefficient J 20| ≤
      (J : ℝ) * (22 / (21 * (Nat.factorial 21 : ℝ))) := by
  have h := qTwo_prefix_twenty_coefficient_bounds J
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  linarith [h.2]

/-- Monotone substitution of the checked exponential enclosure. -/
theorem finitePoissonCoefficient_exp_bounds (J K : ℕ) :
    (expNegOneLower : ℝ) ^ J * finitePoissonZeroCoefficient J K ≤
        (Real.exp (-1)) ^ J * finitePoissonZeroCoefficient J K ∧
      (Real.exp (-1)) ^ J * finitePoissonZeroCoefficient J K ≤
        (expNegOneUpper : ℝ) ^ J * finitePoissonZeroCoefficient J K := by
  have hF := finitePoissonZeroCoefficient_nonneg J K
  have hL : (0 : ℝ) ≤ (expNegOneLower : ℝ) := by
    exact_mod_cast expNegOneLower_pos.le
  exact ⟨mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hL expNegOneLower_le J) hF,
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_le_upper J) hF⟩

/-- Analytic connection of a finite integer certificate.
`hweight` is an exact finite sum; `hL` and `hU` are rational comparisons.
The statement assumes no model probability. -/
theorem finitePoissonCoefficient_real_bounds_of_certificate
    (J K N : ℕ) (l u : ℚ)
    (hweight : finitePoissonIntegerZeroWeight J K = N)
    (hL : l ≤ expNegOneLower ^ J * (N : ℚ) / (K.factorial : ℚ) ^ J)
    (hU : expNegOneUpper ^ J * (N : ℚ) / (K.factorial : ℚ) ^ J ≤ u) :
    (l : ℝ) ≤ (Real.exp (-1)) ^ J * finitePoissonZeroCoefficient J K ∧
      (Real.exp (-1)) ^ J * finitePoissonZeroCoefficient J K ≤ (u : ℝ) := by
  have hL' : (l : ℝ) ≤ (expNegOneLower : ℝ) ^ J * (N : ℝ) /
      (K.factorial : ℝ) ^ J := by exact_mod_cast hL
  have hU' : (expNegOneUpper : ℝ) ^ J * (N : ℝ) /
      (K.factorial : ℝ) ^ J ≤ (u : ℝ) := by exact_mod_cast hU
  have hscale : finitePoissonZeroCoefficient J K =
      (N : ℝ) / (K.factorial : ℝ) ^ J := by
    rw [finitePoissonZeroCoefficient_eq_integerWeight, hweight]
  have hexp := finitePoissonCoefficient_exp_bounds J K
  constructor
  · apply le_trans ?_ hexp.1
    simpa only [hscale, mul_div_assoc] using hL'
  · apply le_trans hexp.2
    simpa only [hscale, mul_div_assoc] using hU'

end
end LambertDigits.Certificates

#check @LambertDigits.Certificates.columnProduct_map_finiteColumns
#print axioms LambertDigits.Certificates.columnProduct_map_finiteColumns
#check @LambertDigits.Certificates.binaryPrefixZeroProbability_eq_finite
#print axioms LambertDigits.Certificates.binaryPrefixZeroProbability_eq_finite
#check @LambertDigits.Certificates.binaryPrefixZeroProbability_cut_bounds
#print axioms LambertDigits.Certificates.binaryPrefixZeroProbability_cut_bounds
#check @LambertDigits.Certificates.finiteCutZeroMass_eq_sum
#print axioms LambertDigits.Certificates.finiteCutZeroMass_eq_sum
#check @LambertDigits.Certificates.poisson_finiteCutZeroMass_eq
#print axioms LambertDigits.Certificates.poisson_finiteCutZeroMass_eq
#check @LambertDigits.Certificates.qTwo_prefix_finite_coefficient_bounds
#print axioms LambertDigits.Certificates.qTwo_prefix_finite_coefficient_bounds
#check @LambertDigits.Certificates.qTwo_prefix_twenty_coefficient_bounds
#print axioms LambertDigits.Certificates.qTwo_prefix_twenty_coefficient_bounds
#check @LambertDigits.Certificates.qTwo_prefix_twenty_error_le
#print axioms LambertDigits.Certificates.qTwo_prefix_twenty_error_le
