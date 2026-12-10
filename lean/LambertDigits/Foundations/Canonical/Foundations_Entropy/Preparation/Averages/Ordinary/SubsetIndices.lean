import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.NearField

/-! # Restricted corner families and the remainder sites they read

A dilation is represented by `d: Fin D`, with actual value `d.val + 1`.
Offsets in `readOffsets` are zero based: the stored index `r` represents the
positive arithmetic shift `r + 1`. The restricted near map is obtained by
extending its remainder vector by zero. Every coordinate that the near map
actually reads belongs to the selected set, so this extension is exact there.
-/

open Finset Real

namespace LambertDigits.Averages

/-- Corners whose dilation belongs to the prescribed finite family. -/
abbrev SubsetCorner {D : ℕ} (A : Finset (Fin D)) (W ℓ : ℕ) :=
  {c : SubwindowCorner D W ℓ // c.1 ∈ A}

/-- The number of selected corners. -/
def subsetCornerCount {D : ℕ} (A : Finset (Fin D)) (W ℓ : ℕ) : ℕ :=
  Fintype.card (SubsetCorner A W ℓ)

/-- Canonical finite enumeration of the selected corners. -/
noncomputable def subsetCornerEquiv {D : ℕ} (A : Finset (Fin D)) (W ℓ : ℕ) :
    Fin (subsetCornerCount A W ℓ) ≃ SubsetCorner A W ℓ :=
  (Fintype.equivFin _).symm

/-- A selected corner, enumerated in the original full corner vector. -/
noncomputable def subsetCornerIndex {D : ℕ} (A : Finset (Fin D)) (W ℓ : ℕ)
    (j : Fin (subsetCornerCount A W ℓ)) : Fin (subwindowCornerCount D W ℓ) :=
  (subwindowCornerEquiv D W ℓ).symm (subsetCornerEquiv A W ℓ j).val

/-- The full enumeration recovers the selected underlying corner exactly. -/
@[simp] theorem subwindowCornerEquiv_subsetCornerIndex {D : ℕ}
    (A : Finset (Fin D)) (W ℓ : ℕ) (j : Fin (subsetCornerCount A W ℓ)) :
    subwindowCornerEquiv D W ℓ (subsetCornerIndex A W ℓ j) =
      (subsetCornerEquiv A W ℓ j).val := by
  simp only [subsetCornerIndex, Equiv.apply_symm_apply]

/-- The restricted subtype is the dependent sum over selected dilations. -/
def subsetCornerSigmaEquiv {D : ℕ} (A : Finset (Fin D)) (W ℓ : ℕ) :
    SubsetCorner A W ℓ ≃
      ((d : A) × Fin (subwindowBlockCount W ℓ (d.val.val + 1))) where
  toFun c := ⟨⟨c.val.1, c.property⟩, c.val.2⟩
  invFun c := ⟨⟨c.1.val, c.2⟩, c.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact corner count, with no asymptotic error. -/
theorem subsetCornerCount_eq_sum {D : ℕ} (A : Finset (Fin D)) (W ℓ : ℕ) :
    subsetCornerCount A W ℓ = ∑ d ∈ A, subwindowBlockCount W ℓ (d.val + 1) := by
  unfold subsetCornerCount
  rw [Fintype.card_congr (subsetCornerSigmaEquiv A W ℓ), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort A (fun d : Fin D => subwindowBlockCount W ℓ (d.val + 1))

/-- A function of the dilation occurs once for every selected block. -/
theorem sum_subsetCorner_divisor {D : ℕ} (A : Finset (Fin D)) (W ℓ : ℕ)
    (F : ℕ → ℝ) :
    (∑ c : SubsetCorner A W ℓ, F c.val.divisor) =
      ∑ d ∈ A, (subwindowBlockCount W ℓ (d.val + 1) : ℝ) * F (d.val + 1) := by
  rw [Fintype.sum_equiv (subsetCornerSigmaEquiv A W ℓ)
    (fun c => F c.val.divisor) (fun c => F (c.1.val.val + 1)) (fun _ => rfl),
    Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Finset.sum_coe_sort A
    (fun d : Fin D => (subwindowBlockCount W ℓ (d.val + 1) : ℝ) * F (d.val + 1))

/-- A zero-based set containing every positive near-field shift read by the family. -/
noncomputable def readOffsets {D : ℕ} (A : Finset (Fin D)) (H : ℕ) (s : ℤ) :
    Finset ℕ := by
  classical
  exact (range H).filter fun r =>
    ∃ d ∈ A, ((d.val + 1 : ℕ) : ℤ) ∣ s + ((r + 1 : ℕ) : ℤ)

/-- Membership separates the horizon condition from arithmetic divisibility. -/
theorem mem_readOffsets_iff {D : ℕ} (A : Finset (Fin D)) (H : ℕ) (s : ℤ) (r : ℕ) :
    r ∈ readOffsets A H s ↔ r < H ∧
      ∃ d ∈ A, ((d.val + 1 : ℕ) : ℤ) ∣ s + ((r + 1 : ℕ) : ℤ) := by
  classical
  simp only [readOffsets, mem_filter, mem_range]

/-- Every corner shift has the required divisibility in its residue class. -/
theorem divisor_dvd_class_add_cornerShift {D W ℓ : ℕ}
    (c : SubwindowCorner D W ℓ) (s : ℤ) (j : ℕ) :
    (c.divisor : ℤ) ∣ s + cornerShift c s j := by
  have h := dvd_add (dvd_add_residueLift c.divisor s)
    (dvd_mul_right (c.divisor : ℤ) (((ℓ * c.block : ℕ) : ℤ) + (j + 1 : ℕ)))
  have heq : s + cornerShift c s j = s + residueLift c.divisor s +
      (c.divisor : ℤ) * (((ℓ * c.block : ℕ) : ℤ) + (j + 1 : ℕ)) := by
    dsimp only [cornerShift, cornerBase]
    ring
  rw [heq]
  exact h

/-- Every selected near-field index belongs to the restricted remainder set. -/
theorem cornerShiftIndex_mem_readOffsets {D W ℓ H : ℕ} {A : Finset (Fin D)}
    (c : SubsetCorner A W ℓ) (s : ℤ) (j : ℕ) (h : cornerShift c.val s j ≤ H) :
    (cornerShiftIndex c.val s j h).val ∈ readOffsets A H s := by
  apply (mem_readOffsets_iff A H s _).mpr
  refine ⟨(cornerShiftIndex c.val s j h).isLt, c.val.1, c.property, ?_⟩
  have heq := cornerShiftIndex_succ_cast c.val s j h
  rw [heq]
  exact divisor_dvd_class_add_cornerShift c.val s j

/-- Canonical enumeration of the restricted remainder indices. -/
noncomputable def readOffsetEquiv {D : ℕ} (A : Finset (Fin D)) (H : ℕ) (s : ℤ) :
    Fin (readOffsets A H s).card ≃ (readOffsets A H s) :=
  (readOffsets A H s).equivFin.symm

/-- The arithmetic remainder vector stores only the selected positive shifts. -/
noncomputable def subsetRemainder {D : ℕ} (f : ℕ → ℤ) (L : ℕ) (y : ℝ)
    (A : Finset (Fin D)) (H : ℕ) (s n : ℤ) : Fin (readOffsets A H s).card → ℤ :=
  fun j => integerRemainder f L y (n + (((readOffsetEquiv A H s j).val + 1 : ℕ) : ℤ))

/-- Fill unselected remainder entries by zero, solely for evaluating the original near map. -/
noncomputable def expandReadRemainder {D : ℕ} (A : Finset (Fin D)) (H : ℕ) (s : ℤ)
    (R : Fin (readOffsets A H s).card → ℤ) : Fin H → ℤ := by
  classical
  exact fun r => if h : r.val ∈ readOffsets A H s then
    R ((readOffsetEquiv A H s).symm ⟨r.val, h⟩) else 0

/-- Zero extension preserves every selected arithmetic remainder entry. -/
theorem expandReadRemainder_subsetRemainder {D : ℕ} (f : ℕ → ℤ) (L : ℕ) (y : ℝ)
    (A : Finset (Fin D)) (H : ℕ) (s n : ℤ) (r : Fin H)
    (hr : r.val ∈ readOffsets A H s) :
    expandReadRemainder A H s (subsetRemainder f L y A H s n) r =
      nearRemainder f L y H n r := by
  classical
  simp only [expandReadRemainder, dif_pos hr, subsetRemainder,
    Equiv.apply_symm_apply, nearRemainder]

/-- The selected near map is a deterministic function of the restricted vector. -/
noncomputable def subsetNearMap {D W ℓ H : ℕ} (B : ℕ) {A : Finset (Fin D)}
    (c : SubsetCorner A W ℓ) (s : ℤ) (R : Fin (readOffsets A H s).card → ℤ) : ℝ :=
  cornerNearMap B c.val s (expandReadRemainder A H s R)

/-- The restricted remainder reconstructs the original near term exactly. -/
theorem subsetNearMap_subsetRemainder {D W ℓ H : ℕ} (B : ℕ) (f : ℕ → ℤ)
    (L : ℕ) (y : ℝ) {A : Finset (Fin D)} (c : SubsetCorner A W ℓ) (s n : ℤ) :
    subsetNearMap B c s (subsetRemainder f L y A H s n) =
      cornerNearMap B c.val s (nearRemainder f L y H n) := by
  classical
  unfold subsetNearMap cornerNearMap
  apply sum_congr rfl
  intro j _
  split_ifs with h
  · rw [expandReadRemainder_subsetRemainder f L y A H s n
      (cornerShiftIndex c.val s j h) (cornerShiftIndex_mem_readOffsets c s j h)]
  · rfl

/-- Uniform single-site variance bounds control the restricted vector's entropy. -/
theorem subsetRemainder_entropy_le {D : ℕ} (S : Sample ℤ) (f : ℕ → ℤ)
    (L : ℕ) (y : ℝ) (A : Finset (Fin D)) (H : ℕ) (s : ℤ) {V : ℝ}
    (hV : 0 ≤ V)
    (hvar : ∀ r : ℕ, 1 ≤ r → r ≤ H →
      S.variance (fun n => arithmeticRemainder f L y (n + r)) ≤ V) :
    S.H (subsetRemainder f L y A H s) ≤
      (readOffsets A H s).card * (logb 2 (V + 1) / 2 + 6) := by
  apply S.H_intVector_le_of_variance_bound _ hV
  intro j
  have hr := ((mem_readOffsets_iff A H s _).mp (readOffsetEquiv A H s j).property).1
  simpa only [subsetRemainder, integerRemainder_cast] using
    hvar ((readOffsetEquiv A H s j).val + 1) (Nat.succ_pos _) (by omega)

end LambertDigits.Averages
