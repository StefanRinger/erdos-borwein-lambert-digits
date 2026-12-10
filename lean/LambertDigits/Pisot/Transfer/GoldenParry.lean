import LambertDigits.Pisot.Transfer.GoldenDigits
import LambertDigits.Pisot.Transfer.GoldenLambert

/-!
# The actual Parry measure and one-digit frequency in the golden base

The defining Parry sum has exactly two nonzero terms.  All cylinders below
are the cylinders of the actual greedy digits, with their half-open boundary
convention.  The final frequency is therefore a consequence of the existing
normality notion, rather than an alternative symbolic model.
-/

noncomputable section
open Filter MeasureTheory
open scoped goldenRatio Topology

namespace LambertDigits.Pisot.Transfer
open LambertDigits.Pisot.Geometry

theorem golden_betaMap_one : betaMap φ 1 = φ⁻¹ := by
  have hf : ⌊φ⌋ = (1 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · exact_mod_cast Real.one_lt_goldenRatio.le
    · simpa only [Int.cast_one, one_add_one_eq_two] using Real.goldenRatio_lt_two
  simp only [betaMap, mul_one, Int.fract, hf, Int.cast_one]
  exact goldenRatio_inv_eq_sub_one.symm

theorem golden_betaMap_inv : betaMap φ φ⁻¹ = 0 := by
  rw [betaMap, mul_inv_cancel₀ Real.goldenRatio_ne_zero, Int.fract_one]

theorem golden_betaMap_iterate_one_add_two (n : ℕ) :
    (betaMap φ)^[n + 2] 1 = 0 := by
  rw [show n + 2 = (n + 1) + 1 by omega,
    Function.iterate_succ_apply, golden_betaMap_one,
    Function.iterate_succ_apply, golden_betaMap_inv]
  exact Function.iterate_fixed (betaMap_zero φ) n

theorem golden_betaMap_iterate_one_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    (betaMap φ)^[n] 1 = 0 := by
  rw [show n = (n - 2) + 2 by omega]
  exact golden_betaMap_iterate_one_add_two _

theorem golden_parryRawMeasure :
    parryRawMeasure φ = volume.restrict (Set.Ico (0 : ℝ) 1) +
      ENNReal.ofReal φ⁻¹ • volume.restrict (Set.Ico (0 : ℝ) φ⁻¹) := by
  classical
  ext s hs
  rw [parryRawMeasure, Measure.sum_apply _ hs]
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp [golden_betaMap_one]
  · intro n hn
    have hn2 : 2 ≤ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      omega
    simp [golden_betaMap_iterate_one_of_two_le n hn2]

theorem golden_parryRawMeasure_univ :
    parryRawMeasure φ Set.univ = ENNReal.ofReal (1 + φ⁻¹ * φ⁻¹) := by
  have hi : 0 ≤ φ⁻¹ := inv_nonneg.mpr Real.goldenRatio_pos.le
  rw [golden_parryRawMeasure]
  simp only [Measure.add_apply, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ico, sub_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_mul hi, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hi hi)]

theorem golden_parryMeasure :
    parryMeasure φ = (ENNReal.ofReal (1 + φ⁻¹ * φ⁻¹))⁻¹ •
      (volume.restrict (Set.Ico (0 : ℝ) 1) +
        ENNReal.ofReal φ⁻¹ • volume.restrict (Set.Ico (0 : ℝ) φ⁻¹)) := by
  rw [parryMeasure, golden_parryRawMeasure_univ, golden_parryRawMeasure]

theorem golden_greedyDigit_zero_eq_one_iff {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    greedyDigit φ x 0 = 1 ↔ φ⁻¹ ≤ x := by
  have hnonneg : 0 ≤ φ * x := mul_nonneg Real.goldenRatio_pos.le hx.1
  have hupper : φ * x < 2 := by
    have hm : φ * x < φ := by
      simpa using mul_lt_mul_of_pos_left hx.2 Real.goldenRatio_pos
    exact hm.trans Real.goldenRatio_lt_two
  simp only [greedyDigit, Function.iterate_zero, id_eq]
  rw [Nat.floor_eq_iff hnonneg]
  constructor
  · intro h
    have hh : (1 : ℝ) / φ ≤ x := (div_le_iff₀ Real.goldenRatio_pos).mpr
      (by simpa only [Nat.cast_one, mul_comm] using h.1)
    simpa only [one_div] using hh
  · intro h
    refine ⟨?_, ?_⟩
    · have hh := (div_le_iff₀ Real.goldenRatio_pos).mp
        (show (1 : ℝ) / φ ≤ x by simpa only [one_div] using h)
      simpa only [Nat.cast_one, mul_comm] using hh
    · simpa only [Nat.cast_one, one_add_one_eq_two] using hupper

theorem golden_greedyCylinder_one :
    greedyCylinder φ 1 (fun _ => 1) = Set.Ico φ⁻¹ 1 := by
  ext x
  constructor
  · rintro ⟨hx, hw⟩
    have hd : greedyDigit φ x 0 = 1 := by
      simpa only [greedyWord, Nat.add_zero, Fin.val_zero] using congrFun hw (0 : Fin 1)
    exact ⟨(golden_greedyDigit_zero_eq_one_iff hx).mp hd, hx.2⟩
  · intro hx
    have hx0 : 0 ≤ x := (inv_pos.mpr Real.goldenRatio_pos).le.trans hx.1
    have hd := (golden_greedyDigit_zero_eq_one_iff ⟨hx0, hx.2⟩).mpr hx.1
    refine ⟨⟨hx0, hx.2⟩, ?_⟩
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simpa only [greedyWord, Nat.add_zero, Fin.val_zero] using hd

theorem golden_parryRawMeasure_one_cylinder :
    parryRawMeasure φ (greedyCylinder φ 1 (fun _ => 1)) =
      ENNReal.ofReal (1 - φ⁻¹) := by
  have hsub : Set.Ico φ⁻¹ (1 : ℝ) ⊆ Set.Ico 0 1 := by
    intro x hx
    exact ⟨(inv_pos.mpr Real.goldenRatio_pos).le.trans hx.1, hx.2⟩
  have hdis : Set.Ico φ⁻¹ (1 : ℝ) ∩ Set.Ico 0 φ⁻¹ = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
    intro h
    exact (not_lt_of_ge h.1.1) h.2.2
  rw [golden_greedyCylinder_one, golden_parryRawMeasure]
  simp only [Measure.add_apply, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub,
    hdis, measure_empty, smul_zero, add_zero, Real.volume_Ico]

theorem golden_parryMeasure_one_cylinder_ratio :
    (parryMeasure φ).real (greedyCylinder φ 1 (fun _ => 1)) =
      (1 - φ⁻¹) / (1 + φ⁻¹ * φ⁻¹) := by
  have hi : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hd : 0 ≤ 1 + φ⁻¹ * φ⁻¹ := by positivity
  rw [parryMeasure, measureReal_ennreal_smul_apply,
    golden_parryRawMeasure_univ, measureReal_def, golden_parryRawMeasure_one_cylinder,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hd,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hi.le)]
  ring

theorem golden_one_frequency_value :
    (1 - φ⁻¹) / (1 + φ⁻¹ * φ⁻¹) = (5 - Real.sqrt 5) / 10 := by
  have hd : 1 + φ⁻¹ * φ⁻¹ = 3 - φ := by
    rw [goldenRatio_inv_eq_sub_one]
    nlinarith [Real.goldenRatio_sq]
  have hd0 : 3 - φ ≠ 0 := by linarith [Real.goldenRatio_lt_two]
  calc
    _ = (2 - φ) / (3 - φ) := by rw [hd, goldenRatio_inv_eq_sub_one]; congr 1 <;> ring
    _ = (3 - φ) / 5 := by
      apply (div_eq_div_iff hd0 (by norm_num : (5 : ℝ) ≠ 0)).mpr
      nlinarith [Real.goldenRatio_sq]
    _ = (5 - Real.sqrt 5) / 10 := by rw [Real.goldenRatio]; ring

theorem golden_parryMeasure_one_cylinder :
    (parryMeasure φ).real (greedyCylinder φ 1 (fun _ => 1)) =
      (5 - Real.sqrt 5) / 10 := by
  rw [golden_parryMeasure_one_cylinder_ratio, golden_one_frequency_value]

theorem golden_one_frequency_inverse_square :
    (5 - Real.sqrt 5) / 10 = 1 / (φ ^ 2 + 1) := by
  rw [Real.goldenRatio_sq]
  have hd : φ + 1 + 1 ≠ 0 := by linarith [Real.goldenRatio_pos]
  apply (eq_div_iff hd).mpr
  rw [Real.goldenRatio]
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem golden_parryMeasure_one_cylinder_inverse_square :
    (parryMeasure φ).real (greedyCylinder φ 1 (fun _ => 1)) = 1 / (φ ^ 2 + 1) :=
  golden_parryMeasure_one_cylinder.trans golden_one_frequency_inverse_square

/-- Actual frequency of ones in the full digit sequence. -/
def goldenOneFrequency (t : ℝ) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.range N).filter (fun n => fullGreedyDigits φ t n = 1)).card : ℝ) / N

theorem goldenOneFrequency_eq_greedyFrequency (t : ℝ) :
    goldenOneFrequency t = greedyFrequency φ (normalizedValue φ t) 1 (fun _ => 1) := by
  classical
  have hp : (fun n => fullGreedyDigits φ t n = 1) =
      (fun n => greedyWord φ (normalizedValue φ t) 1 n = (fun _ => 1)) := by
    funext n
    apply propext
    change (greedyDigit φ (normalizedValue φ t) n = 1) ↔
      greedyWord φ (normalizedValue φ t) 1 n = (fun _ => 1)
    constructor
    · intro h
      funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      simpa only [greedyWord, Nat.add_zero, Fin.val_zero] using h
    · intro h
      simpa only [greedyWord, Nat.add_zero, Fin.val_zero] using congrFun h (0 : Fin 1)
  funext N
  simp only [goldenOneFrequency, greedyFrequency, hp]

theorem goldenOneFrequency_tendsto_of_normal {t : ℝ} (ht : IsBetaNormal φ t) :
    Tendsto (goldenOneFrequency t) atTop (𝓝 ((5 - Real.sqrt 5) / 10)) := by
  rw [goldenOneFrequency_eq_greedyFrequency]
  simpa only [golden_parryMeasure_one_cylinder] using ht.2 1 (fun _ => 1)

theorem corollary_10_8_lambert_one_frequency
    (hBM : bertrandMathis1996Noninteger)
    (hStandard : standardTorusMaximalEntropy)
    (hBaker : standardBakerAlgebraicLogarithms) :
    Tendsto (goldenOneFrequency (∑' n : ℕ+, (1 : ℝ) / (φ ^ (n : ℕ) - 1)))
      atTop (𝓝 ((5 - Real.sqrt 5) / 10)) :=
  goldenOneFrequency_tendsto_of_normal (corollary_10_8_lambert hBM hStandard hBaker)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.golden_parryRawMeasure
#print axioms LambertDigits.Pisot.Transfer.golden_parryMeasure_one_cylinder
#print axioms LambertDigits.Pisot.Transfer.goldenOneFrequency_tendsto_of_normal
#print axioms LambertDigits.Pisot.Transfer.corollary_10_8_lambert_one_frequency
