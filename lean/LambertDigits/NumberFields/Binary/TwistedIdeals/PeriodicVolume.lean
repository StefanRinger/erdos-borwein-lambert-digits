import LambertDigits.NumberFields.Binary.TwistedIdeals.CellVolume
import LambertDigits.NumberFields.Binary.TwistedIdeals.BoundaryCount

/-! # Actual periodic sums versus their volume main term -/
noncomputable section
open Finset Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable {d : ℕ}

/-- The actual weighted points in one cell and in the region. -/
def cellWeightSum (M : ℕ) (z : Fin d → ℤ) (D : Set (Fin d → ℝ))
    (w : (Fin d → ℤ) → ℝ) : ℝ :=
  ∑ x ∈ (latticeCell M z).filter (fun x => (fun i => (x i : ℝ)) ∈ D), w x

/-- A cell missing the frontier lies entirely on one side of the region. -/
theorem realCell_constant_of_no_frontier (M : ℕ) (z : Fin d → ℤ) (D : Set (Fin d → ℝ))
    (hno : ∀ y ∈ realCell M z, y ∉ frontier D) :
    (∀ y ∈ realCell M z, y ∈ D) ∨ (∀ y ∈ realCell M z, y ∉ D) := by
  by_cases hex : ∃ x ∈ realCell M z, x ∈ D
  · obtain ⟨x, hx, hxD⟩ := hex
    left
    intro y hy
    by_contra hyD
    obtain ⟨v, hv, hvD⟩ := exists_mem_frontier_of_preconnected
      (convex_Icc _ _).isPreconnected hx hy hxD hyD
    exact hno v hv hvD
  · right
    push_neg at hex
    exact hex

/-- Away from the actual frontier, periodic summation equals the exact volume term. -/
theorem cellWeightSum_eq_mean_volume (M : ℕ) (hM : 0 < M) (z : Fin d → ℤ)
    (D : Set (Fin d → ℝ)) (w : (Fin d → ℤ) → ℝ)
    (hperiod : ∀ z r, w (cellPoint M z r) = w (fun i => (r i).val))
    (hno : ∀ y ∈ realCell M z, y ∉ frontier D) :
    cellWeightSum M z D w = residueMean M w * volume.real (D ∩ halfOpenCell M z) := by
  rcases realCell_constant_of_no_frontier M z D hno with hfull | hempty
  · have hf : (latticeCell M z).filter (fun x => (fun i => (x i : ℝ)) ∈ D) = latticeCell M z :=
      Finset.filter_eq_self.mpr fun x hx => hfull _ (cast_mem_realCell M z hx)
    have he : D ∩ halfOpenCell M z = halfOpenCell M z :=
      Set.inter_eq_right.mpr fun x hx => hfull x (halfOpenCell_subset M z hx)
    rw [cellWeightSum, hf, he, volume_real_halfOpenCell, sum_latticeCell M z w hperiod,
      residueMean, div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hM.ne'))]
  · have hf : (latticeCell M z).filter (fun x => (fun i => (x i : ℝ)) ∈ D) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx
      exact hempty _ (cast_mem_realCell M z hx)
    have he : D ∩ halfOpenCell M z = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hempty x (halfOpenCell_subset M z hx.2) hx.1
    simp [cellWeightSum, hf, he]

/-- In a boundary cell the error costs at most twice its exact volume. -/
theorem cellWeightSum_error_le (M : ℕ) (hM : 0 < M) (z : Fin d → ℤ)
    (D : Set (Fin d → ℝ)) (w : (Fin d → ℤ) → ℝ) (hw : ∀ x, |w x| ≤ 1) :
    |cellWeightSum M z D w - residueMean M w * volume.real (D ∩ halfOpenCell M z)| ≤
      2 * (M : ℝ) ^ d := by
  have hsum : |cellWeightSum M z D w| ≤ (M : ℝ) ^ d := by
    calc
      _ ≤ ∑ x ∈ (latticeCell M z).filter (fun x => (fun i => (x i : ℝ)) ∈ D), |w x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ (latticeCell M z).filter (fun x => (fun i => (x i : ℝ)) ∈ D), (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => hw x
      _ = ((latticeCell M z).filter (fun x => (fun i => (x i : ℝ)) ∈ D)).card := by simp
      _ ≤ (M : ℝ) ^ d := by
        exact_mod_cast (Finset.card_filter_le (latticeCell M z) _).trans_eq (latticeCell_card M z)
  have hvol : volume.real (D ∩ halfOpenCell M z) ≤ (M : ℝ) ^ d := by
    simpa using measureReal_mono (μ := volume) (Set.inter_subset_right (s := D))
      (by simp : volume (halfOpenCell M z) ≠ ⊤)
  have hv0 : 0 ≤ volume.real (D ∩ halfOpenCell M z) := measureReal_nonneg
  have hterm : |residueMean M w * volume.real (D ∩ halfOpenCell M z)| ≤ (M : ℝ) ^ d := by
    rw [abs_mul, abs_of_nonneg hv0]
    calc
      _ ≤ 1 * volume.real (D ∩ halfOpenCell M z) :=
        mul_le_mul_of_nonneg_right (abs_residueMean_le M hM w hw) hv0
      _ ≤ (M : ℝ) ^ d := by simpa using hvol
  have h := (abs_sub _ _).trans (add_le_add hsum hterm)
  linarith

/-- The actual finite weighted sum is exactly the sum of its cell contributions. -/
theorem sum_cellWeightSum (M : ℕ) (hM : 0 < M)
    (S C : Finset (Fin d → ℤ)) (D : Set (Fin d → ℝ))
    (hS : ∀ x : Fin d → ℤ, x ∈ S ↔ (fun i => (x i : ℝ)) ∈ D)
    (hC : ∀ x ∈ D, ∃ z ∈ C, x ∈ halfOpenCell M z)
    (w : (Fin d → ℤ) → ℝ) :
    ∑ z ∈ C, cellWeightSum M z D w = ∑ x ∈ S, w x := by
  have hf (z : Fin d → ℤ) :
      (latticeCell M z).filter (fun x => (fun i => (x i : ℝ)) ∈ D) =
        S.filter (fun x => cellIndex M x = z) := by
    ext x
    simp only [Finset.mem_filter, mem_latticeCell M hM, hS]
    exact and_comm
  simp_rw [cellWeightSum, hf]
  apply Finset.sum_fiberwise_of_maps_to
  intro x hx
  obtain ⟨z, hz, hxz⟩ := hC _ ((hS x).mp hx)
  have he := (mem_latticeCell M hM z x).mp ((cast_mem_halfOpenCell_iff M hM z x).mp hxz)
  rwa [he]

/-- The exact finite volume decomposition uses genuine half-open cells. -/
theorem volume_eq_sum_cells (M : ℕ) (hM : 0 < M) (C : Finset (Fin d → ℤ))
    (D : Set (Fin d → ℝ)) (hD : MeasurableSet D)
    (hC : ∀ x ∈ D, ∃ z ∈ C, x ∈ halfOpenCell M z) :
    volume.real D = ∑ z ∈ C, volume.real (D ∩ halfOpenCell M z) := by
  have he : D = ⋃ z ∈ C, D ∩ halfOpenCell M z := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨z, hz, hcell⟩ := hC x hx
      exact ⟨z, hz, hx, hcell⟩
    · rintro ⟨z, hz, hx, _⟩; exact hx
  conv_lhs => rw [he]
  apply measureReal_biUnion_finset
  · intro z hz y hy hzy
    exact (halfOpenCell_disjoint M hM hzy).mono Set.inter_subset_right Set.inter_subset_right
  · intro z hz
    exact hD.inter (measurableSet_halfOpenCell M z)
  · intro z hz
    exact ne_top_of_le_ne_top (by simp) (measure_mono (Set.inter_subset_right (s := D)))

/-- The actual periodic weighted lattice sum has its literal volume main term;
only actual cells meeting the boundary enter the uniform error. -/
theorem periodic_sum_volume_error_le (M : ℕ) (hM : 0 < M)
    (S C B : Finset (Fin d → ℤ)) (D : Set (Fin d → ℝ)) (hD : MeasurableSet D)
    (hS : ∀ x : Fin d → ℤ, x ∈ S ↔ (fun i => (x i : ℝ)) ∈ D)
    (hC : ∀ x ∈ D, ∃ z ∈ C, x ∈ halfOpenCell M z)
    (hB : ∀ z y, y ∈ realCell M z → y ∈ frontier D → z ∈ B)
    (w : (Fin d → ℤ) → ℝ) (hw : ∀ x, |w x| ≤ 1)
    (hperiod : ∀ z r, w (cellPoint M z r) = w (fun i => (r i).val)) :
    |(∑ x ∈ S, w x) - residueMean M w * volume.real D| ≤
      2 * (B.card : ℝ) * (M : ℝ) ^ d := by
  rw [← sum_cellWeightSum M hM S C D hS hC w, volume_eq_sum_cells M hM C D hD hC,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hrestrict : ∑ z ∈ C, (cellWeightSum M z D w - residueMean M w *
      volume.real (D ∩ halfOpenCell M z)) =
      ∑ z ∈ C.filter (fun z => z ∈ B), (cellWeightSum M z D w - residueMean M w *
        volume.real (D ∩ halfOpenCell M z)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hn
    have hzB : z ∉ B := by simpa [hz] using hn
    rw [cellWeightSum_eq_mean_volume M hM z D w hperiod
      (fun y hy hyD => hzB (hB z y hy hyD)), sub_self]
  rw [hrestrict]
  calc
    _ ≤ ∑ z ∈ C.filter (fun z => z ∈ B),
        |cellWeightSum M z D w - residueMean M w * volume.real (D ∩ halfOpenCell M z)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ C.filter (fun z => z ∈ B), (2 * (M : ℝ) ^ d) :=
      Finset.sum_le_sum fun z _ => cellWeightSum_error_le M hM z D w hw
    _ = 2 * ((C.filter (fun z => z ∈ B)).card : ℝ) * (M : ℝ) ^ d := by simp; ring
    _ ≤ _ := by
      have hc : (C.filter (fun z => z ∈ B)).card ≤ B.card :=
        Finset.card_le_card fun z hz => (Finset.mem_filter.mp hz).2
      gcongr

end LambertDigits.NumberFields.Binary.TwistedIdeals
