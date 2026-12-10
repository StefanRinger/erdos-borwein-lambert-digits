import LambertDigits.NumberFields.Binary.Law.ResonanceField
import LambertDigits.NumberFields.Binary.Law.DataSourceTail
import LambertDigits.NumberFields.Galois.ResonanceHits
import LambertDigits.NumberFields.Galois.ResonanceRates
import LambertDigits.Additive.Model.TameInitialClasses
import LambertDigits.Additive.Model.TameDeletionCost
import LambertDigits.Additive.Model.TameExceptions

/-! # Central sources of the actual partially active field -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

def centralSources (C : ℕ) (Y η : ℝ) : Finset (ℕ × ℕ) :=
  words Y η ×ˢ Ioc (2 * LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)

def centralFibre (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k C Y)) : Finset (ℕ × ℕ) :=
  (centralSources C Y η).filter (fun dj => sourceShift dj.1 s.val dj.2 = i.val)

theorem centralSources_subset (C : ℕ) (Y η : ℝ) :
    centralSources C Y η ⊆ incidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) := by
  intro dj hdj
  obtain ⟨ha, hj⟩ := mem_product.mp hdj
  obtain ⟨hj0, hj1⟩ := mem_Ioc.mp hj
  exact mem_product.mpr ⟨ha, mem_Icc.mpr ⟨by omega, by
    unfold LambertDigits.Additive.Model.TameParameters.LPrime
    omega⟩⟩

theorem centralFibre_subset (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k C Y)) :
    centralFibre C Y η s i ⊆
      shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val := by
  intro dj hdj
  obtain ⟨hcentral, hu⟩ := mem_filter.mp hdj
  exact mem_filter.mpr ⟨centralSources_subset C Y η hcentral, hu⟩

theorem centralFibre_sum (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) :
    (∑ i : Fin (k C Y), (centralFibre C Y η s i).card) = (centralSources C Y η).card := by
  apply sum_fin_source_fibers
  intro dj hdj
  obtain ⟨ha, hj⟩ := mem_product.mp (centralSources_subset C Y η hdj)
  exact (source_shift_lt (dilations_pos ha) (dilations_le ha)
    (mem_Icc.mp hj).2 s.val).trans_le (Nat.le_succ _)

theorem centralSources_card_le (C : ℕ) (Y η : ℝ) :
    (centralSources C Y η).card ≤ LambertDigits.Additive.Model.TameParameters.I C Y η :=
  (card_le_card (centralSources_subset C Y η)).trans_eq (card_incidences _ _)

/-- Whole small exponent bound, with exceptional constant and full Ω. -/
theorem kappa_le_good (C : ℕ) (hC : d.C ≤ (C : ℝ)) (Y η : ℝ)
    (s : Fin (Q Y)) (hs : LambertDigits.Additive.Model.TameModel.goodClass C Y s)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (i : Fin (k C Y)) {a j : ℕ}
    (haj : (a, j) ∈ shiftIncidences (words Y η)
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val) :
    kappa d Y s a i.val ≤ d.initialExponent + C * w Y := by
  obtain ⟨haj, hu⟩ := mem_filter.mp haj
  have ha := (mem_product.mp haj).1
  have haA := dvd_small_partial Y s a i.val (hdQ a ha)
    (hu ▸ dvd_add_source_shift (dilations_pos ha))
  exact (d.exponent_div_le_nat (small_partial_pos Y s i.val).ne' haA hC).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left C (hs.2 i.val (mem_range.mpr i.isLt))) _)

def modelPath (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y × Fin (d.factors.maxMultiplier + 1) → ℕ)) (i : Fin (k C Y)) :=
  sourceList d r C Y η good s i
    (WeightedSourceModel.path Fin.val C Y nz.2 i + WeightedSourceModel.remainderPath d.factors.P₀ d.factors.primeColor Fin.val C Y
      (fun v => read C Y η good s v.val) nz.1 i)

theorem path_hits_le (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (ys : Fin (k C Y) → ℕ) :
    hitsSum (fun i => sourceList d r C Y η good s i (ys i)) ≤
      LambertDigits.Additive.Model.TameParameters.I C Y η := by
  have hh : (∑ i : Fin (k C Y), (sourceList d r C Y η good s i (ys i)).card) ≤
      LambertDigits.Additive.Model.TameParameters.I C Y η := by
    calc
      _ ≤ ∑ i : Fin (k C Y), listsMultiplicity (words Y η)
          (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val (retained Y good s) i.val := by
        apply sum_le_sum
        intro i hi
        dsimp only [sourceList, PureLists.list, cellCount]
        rw [LambertDigits.Certificates.PureDirectLists.card_list]
        exact LambertDigits.Certificates.PureDirectLists.card_rawList_le _ _ _ _ _ _ _ _ _ _ _
      _ ≤ _ := by
        simpa only [Fin.sum_univ_eq_sum_range, LambertDigits.Additive.Model.TameParameters.I, M] using sum_lists_multiplicity_le
          (words Y η) (range (k C Y)) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
          s.val (retained Y good s)
  unfold hitsSum
  exact_mod_cast hh

theorem centralFibre_le_model (r C cut : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (s : Fin (Q Y)) (hs : LambertDigits.Additive.Model.TameModel.goodClass C Y s)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hsmall : t * (DataSourceModel.bound d * cut) + (t * DataSourceModel.bound d + C) * w Y + d.initialExponent ≤
      r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y × Fin (d.factors.maxMultiplier + 1) → ℕ)) (i : Fin (k C Y))
    (hi : retained Y (LambertDigits.Additive.Model.TameModel.goodClass C Y) s i.val)
    (hz : WeightedSourceModel.path Fin.val C Y nz.2 i ≤ DataSourceModel.bound d * cut) :
    (centralFibre C Y η s i).card ≤
      (modelPath d r C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) s nz i).card := by
  dsimp only [modelPath, sourceList, PureLists.list, cellCount]
  rw [LambertDigits.Certificates.PureDirectLists.card_list]
  apply PureLists.central_card_le_rawList hr hi
    (by unfold LambertDigits.Additive.Model.TameParameters.LPrime; omega)
    (B := d.initialExponent + C * w Y)
  · have hw := WeightedSourceModel.remainder_path_le d.factors.P₀ d.factors.primeColor Fin.val C Y
      (fun v => read C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) s v.val) nz.1 i
    change _ ≤ DataSourceModel.bound d * w Y at hw
    nlinarith
  · intro dj hdj
    exact kappa_le_good d C hC Y η s hs hdQ i (centralFibre_subset C Y η s i hdj)

def tailCost (C cut : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y × Fin (d.factors.maxMultiplier + 1) → ℕ)) : ℝ :=
  ∑ i : Fin (k C Y), if DataSourceModel.bound d * cut < WeightedSourceModel.path Fin.val C Y nz.2 i then
    ((centralFibre C Y η s i).card : ℝ) else 0

theorem tailCost_nonneg (C cut : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (nz) :
    0 ≤ tailCost d C cut Y η s nz := by
  apply sum_nonneg
  intro i hi
  split_ifs <;> positivity

theorem tailCost_le_central (C cut : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (nz) :
    tailCost d C cut Y η s nz ≤ (centralSources C Y η).card := by
  have heq : (∑ i : Fin (k C Y), ((centralFibre C Y η s i).card : ℝ)) =
      (centralSources C Y η).card := by exact_mod_cast centralFibre_sum C Y η s
  rw [← heq]
  apply sum_le_sum
  intro i hi
  split_ifs <;> simp

/-- Literal finite incidence balance, before taking any expectation. -/
theorem central_le_hits_add_costs (r C cut : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (s : Fin (Q Y)) (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hsmall : t * (DataSourceModel.bound d * cut) + (t * DataSourceModel.bound d + C) * w Y + d.initialExponent ≤
      r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y × Fin (d.factors.maxMultiplier + 1) → ℕ)) :
    ((centralSources C Y η).card : ℝ) ≤
      hitsSum (modelPath d r C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) s nz) +
      (if ¬LambertDigits.Additive.Model.TameModel.goodClass C Y s then
        (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) else 0) +
      LambertDigits.Additive.Model.TameModel.deletionSum C Y η s + tailCost d C cut Y η s nz := by
  by_cases hs : LambertDigits.Additive.Model.TameModel.goodClass C Y s
  · simp only [hs, not_true_eq_false, if_false, add_zero]
    rw [← LambertDigits.Additive.Model.TameModel.deletion_sum_eq_on_good_class C Y η s hs]
    have hpoint (i : Fin (k C Y)) : ((centralFibre C Y η s i).card : ℝ) ≤
        ((modelPath d r C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) s nz i).card : ℝ) +
        (if retained Y (LambertDigits.Additive.Model.TameModel.goodClass C Y) s i.val then 0 else
          ((shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val).card : ℝ)) +
        (if DataSourceModel.bound d * cut < WeightedSourceModel.path Fin.val C Y nz.2 i then ((centralFibre C Y η s i).card : ℝ) else 0) := by
      by_cases hz : DataSourceModel.bound d * cut < WeightedSourceModel.path Fin.val C Y nz.2 i
      · rw [if_pos hz]
        split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ)
          (modelPath d r C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) s nz i).card,
          Nat.cast_nonneg (α := ℝ) (shiftIncidences (words Y η)
            (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val).card]
      · rw [if_neg hz, add_zero]
        by_cases hi : retained Y (LambertDigits.Additive.Model.TameModel.goodClass C Y) s i.val
        · rw [if_pos hi, add_zero]
          exact_mod_cast centralFibre_le_model d r C cut hr hC Y η s hs hdQ hsmall nz i hi (Nat.le_of_not_gt hz)
        · rw [if_neg hi]
          have hcard : ((centralFibre C Y η s i).card : ℝ) ≤
              (shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val).card := by
            exact_mod_cast card_le_card (centralFibre_subset C Y η s i)
          linarith [Nat.cast_nonneg (α := ℝ)
            (modelPath d r C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) s nz i).card]
    have hh := sum_le_sum (s := (univ : Finset (Fin (k C Y)))) (fun i hi => hpoint i)
    have heq : (∑ i : Fin (k C Y), ((centralFibre C Y η s i).card : ℝ)) =
      (centralSources C Y η).card := by exact_mod_cast centralFibre_sum C Y η s
    simpa only [heq, sum_add_distrib, hitsSum, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_zero, tailCost] using hh
  · rw [if_pos hs]
    have hc : ((centralSources C Y η).card : ℝ) ≤ LambertDigits.Additive.Model.TameParameters.I C Y η := by
      exact_mod_cast centralSources_card_le C Y η
    linarith [hits_sum_nonneg
      (modelPath d r C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) s nz),
      LambertDigits.Additive.Model.TameModel.deletionSum_nonneg C Y η s, tailCost_nonneg d C cut Y η s nz]

/-- The independent coordinate marginal, without conditioning on success,
controls the total central tail cost. -/
theorem tailCost_mean_le (C cut : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (K : DataSourceModel.Coupling d C Y s) :
    K.law.mean (tailCost d C cut Y η s) ≤
      ((centralSources C Y η).card : ℝ) *
        (Real.exp (ActiveSourceModel.mean d.factors.P₀ Y) / (2 : ℝ) ^ cut) := by
  unfold tailCost
  rw [K.law.mean_sum]
  · calc
      _ = ∑ i : Fin (k C Y), ((centralFibre C Y η s i).card : ℝ) *
          K.law.eventMass (fun nz => DataSourceModel.bound d * cut < WeightedSourceModel.path Fin.val C Y nz.2 i) := by
        apply sum_congr rfl
        intro i hi
        convert K.law.mean_indicator_mul
          (fun nz => DataSourceModel.bound d * cut < WeightedSourceModel.path Fin.val C Y nz.2 i)
          ((centralFibre C Y η s i).card : ℝ) using 1
        congr 1
        funext nz
        split_ifs <;> rfl
      _ ≤ ∑ i : Fin (k C Y), ((centralFibre C Y η s i).card : ℝ) *
          (Real.exp (ActiveSourceModel.mean d.factors.P₀ Y) / (2 : ℝ) ^ cut) :=
        sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (DataSourceModel.coupling_tail d K i cut) (Nat.cast_nonneg _))
      _ = _ := by
        rw [← sum_mul]
        congr 1
        exact_mod_cast centralFibre_sum C Y η s
  · intro i
    apply K.law.mean_summable_of_bound _ ((centralFibre C Y η s i).card : ℝ)
    · intro nz; split_ifs <;> positivity
    · intro nz; split_ifs <;> simp

theorem central_le_mean_add_costs (r C cut : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (s : Fin (Q Y)) (K : DataSourceModel.Coupling d C Y s)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hsmall : t * (DataSourceModel.bound d * cut) + (t * DataSourceModel.bound d + C) * w Y + d.initialExponent ≤
      r * LambertDigits.Additive.Model.TameParameters.x0 C Y) :
    ((centralSources C Y η).card : ℝ) ≤
      K.law.mean (fun nz => hitsSum
        (modelPath d r C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) s nz)) +
      (if ¬LambertDigits.Additive.Model.TameModel.goodClass C Y s then
        (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) else 0) +
      LambertDigits.Additive.Model.TameModel.deletionSum C Y η s +
      ((centralSources C Y η).card : ℝ) *
        (Real.exp (ActiveSourceModel.mean d.factors.P₀ Y) / (2 : ℝ) ^ cut) := by
  let T := fun nz => hitsSum
    (modelPath d r C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) s nz)
  let B := (if ¬LambertDigits.Additive.Model.TameModel.goodClass C Y s then
    (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) else 0) +
      LambertDigits.Additive.Model.TameModel.deletionSum C Y η s
  have hT := K.law.mean_summable_of_bound T (LambertDigits.Additive.Model.TameParameters.I C Y η)
    (fun _ => hits_sum_nonneg _) (fun _ => path_hits_le d r C Y η _ s _)
  have hB := K.law.sum.summable.mul_right B
  have htail := K.law.mean_summable_of_bound (tailCost d C cut Y η s)
    ((centralSources C Y η).card : ℝ) (tailCost_nonneg d C cut Y η s)
    (tailCost_le_central d C cut Y η s)
  have hTB : Summable (fun nz => K.law.mass nz * (T nz + B)) := by
    simpa only [mul_add] using hT.add hB
  have hfull : Summable (fun nz => K.law.mass nz * (T nz + B + tailCost d C cut Y η s nz)) := by
    simpa only [mul_add] using hTB.add htail
  have hh := K.law.mean_le_mean (fun _ => ((centralSources C Y η).card : ℝ))
    (fun nz => T nz + B + tailCost d C cut Y η s nz)
    (K.law.sum.summable.mul_right _) hfull (fun nz => by
      simpa only [T, B, add_assoc] using central_le_hits_add_costs d r C cut hr hC Y η s hdQ hsmall nz)
  rw [K.law.mean_const, K.law.mean_add _ _ hTB htail,
    K.law.mean_add _ _ hT hB, K.law.mean_const] at hh
  have he := tailCost_mean_le d C cut Y η s K
  dsimp only [T, B] at hh
  linarith

def hitMean (r C : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) : ℝ :=
  ∑ s, initialWeight Y s * (K s).law.mean (fun nz => hitsSum
    (modelPath d r C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) s nz))

theorem hitMean_le (r C : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    hitMean d r C Y η K ≤ LambertDigits.Additive.Model.TameParameters.I C Y η := by
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s * (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      have hh := (K s).law.mean_le_mean
        (fun nz => hitsSum (modelPath d r C Y η (LambertDigits.Additive.Model.TameModel.goodClass C Y) s nz))
        (fun _ => (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ))
        ((K s).law.mean_summable_of_bound _ (LambertDigits.Additive.Model.TameParameters.I C Y η)
          (fun _ => hits_sum_nonneg _) (fun _ => path_hits_le d r C Y η _ s _))
        ((K s).law.sum.summable.mul_right _) (fun _ => path_hits_le d r C Y η _ s _)
      rwa [(K s).law.mean_const] at hh
    _ = _ := by rw [← sum_mul, initial_weight_sum, one_mul]

/-- Explicit finite deficit bound, normalized later by the original J. -/
theorem hitMean_deficit_le (r C cut : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hsmall : t * (DataSourceModel.bound d * cut) + (t * DataSourceModel.bound d + C) * w Y + d.initialExponent ≤
      r * LambertDigits.Additive.Model.TameParameters.x0 C Y) :
    0 ≤ (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K ∧
    (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K ≤
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - (centralSources C Y η).card +
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * LambertDigits.Additive.Model.TameModel.badClassMass C Y +
      (∑ s : Fin (Q Y), initialWeight Y s * LambertDigits.Additive.Model.TameModel.deletionSum C Y η s) +
      ((centralSources C Y η).card : ℝ) *
        (Real.exp (ActiveSourceModel.mean d.factors.P₀ Y) / (2 : ℝ) ^ cut) := by
  refine ⟨sub_nonneg.mpr (hitMean_le d r C Y η K), ?_⟩
  have hh := sum_le_sum (s := (univ : Finset (Fin (Q Y)))) (fun s _ =>
    mul_le_mul_of_nonneg_left (central_le_mean_add_costs d r C cut hr hC Y η s (K s) hdQ hsmall)
      (initial_weight_nonneg Y s))
  have hbad : (∑ s : Fin (Q Y), initialWeight Y s *
      (if ¬LambertDigits.Additive.Model.TameModel.goodClass C Y s then
        (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) else 0)) =
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * LambertDigits.Additive.Model.TameModel.badClassMass C Y := by
    unfold LambertDigits.Additive.Model.TameModel.badClassMass
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    split_ifs <;> ring
  simp_rw [mul_add, sum_add_distrib] at hh
  rw [hbad] at hh
  simp only [← sum_mul, initial_weight_sum, one_mul] at hh
  change ((centralSources C Y η).card : ℝ) ≤ hitMean d r C Y η K + _ + _ + _ at hh
  linarith

#print axioms kappa_le_good
#print axioms centralFibre_le_model
#print axioms central_le_hits_add_costs
#print axioms tailCost_mean_le
#print axioms hitMean_deficit_le

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
