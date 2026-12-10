import LambertDigits.Arithmetic.Model.ModelImportData

/-!
# Sharp progression counting and normalization of small atoms

Both original complete progression
sets are retained. The counting errors are strictly less than one,
even for real interval endpoints; they are then normalized by the
actual denominator J.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelImport

private theorem floor_natFloor_sub_div {x : ℝ} (hx : 0 ≤ x) (Q s : ℕ) :
    ⌊((⌊x⌋₊ : ℚ) - s) / (Q : ℚ)⌋ = ⌊(x - s) / (Q : ℝ)⌋ := by
  simp only [Int.floor_div_natCast, Int.floor_sub_natCast, Int.floor_natCast,
    Int.natCast_floor_eq_floor hx]

/-- The sharp counting error for the actual residue class in `(N,2N]`. -/
theorem initial_class_card_error_sharp (N : ℝ) (Q s : ℕ)
    (hN : 0 ≤ N) (hQ : 0 < Q) :
    |((initialClass N Q s).card : ℝ) - N / Q| < 1 := by
  let u : ℝ := (2 * N - s) / Q
  let v : ℝ := (N - s) / Q
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h2N : 0 ≤ 2 * N := by positivity
  have hvu : v ≤ u := div_le_div_of_nonneg_right
    (sub_le_sub_right (by linarith : N ≤ 2 * N) s) hQr.le
  have hfloor : ⌊v⌋ ≤ ⌊u⌋ := Int.floor_mono hvu
  have hcount : ((initialClass N Q s).card : ℤ) = ⌊u⌋ - ⌊v⌋ := by
    have hc := Nat.Ioc_filter_modEq_card ⌊N⌋₊ ⌊2 * N⌋₊ hQ s
    change ((initialClass N Q s).card : ℤ) =
      max (⌊((⌊2 * N⌋₊ : ℚ) - s) / (Q : ℚ)⌋ -
        ⌊((⌊N⌋₊ : ℚ) - s) / (Q : ℚ)⌋) 0 at hc
    rw [floor_natFloor_sub_div h2N Q s, floor_natFloor_sub_div hN Q s] at hc
    exact hc.trans (max_eq_left (sub_nonneg.mpr hfloor))
  have hc : ((initialClass N Q s).card : ℝ) = (⌊u⌋ : ℝ) - (⌊v⌋ : ℝ) := by
    exact_mod_cast hcount
  have huv : u - v = N / Q := by
    dsimp [u, v]
    ring
  have hu0 := Int.floor_le u
  have hu1 := Int.lt_floor_add_one u
  have hv0 := Int.floor_le v
  have hv1 := Int.lt_floor_add_one v
  rw [hc, ← huv]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem sample_card_error_sharp (N : ℝ) (Q : ℕ) (s : Fin Q)
    (hN : 0 ≤ N) (hQ : 0 < Q) :
    |((probe N Q s).card : ℝ) - N / Q| < 1 :=
  initial_class_card_error_sharp N Q s.val hN hQ

/-- Every initial class is nonempty for N≥Q; no class is removed. -/
theorem initial_class_nonempty_sharp (N : ℝ) (Q s : ℕ)
    (hQ : 0 < Q) (hN : (Q : ℝ) ≤ N) : (initialClass N Q s).Nonempty := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hN0 : 0 ≤ N := hQr.le.trans hN
  have hbound := (abs_lt.mp (initial_class_card_error_sharp N Q s hN0 hQ)).1
  have hratio : (1 : ℝ) ≤ N / Q := (le_div_iff₀ hQr).mpr (by simpa using hN)
  have hc : (0 : ℝ) < (initialClass N Q s).card := by linarith
  exact card_pos.mp (by exact_mod_cast hc)

/-- Pure normalization with the actual progression sizes. Two absolute
counting errors at most one give the paper constant 4Q/N. -/
theorem progression_normalization (N Q d X J : ℝ)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hd : 1 ≤ d)
    (hX : |X - N / (Q * d)| ≤ 1) (hJ : |J - N / Q| ≤ 1) :
    |X / J - 1 / d| ≤ 4 * Q / N := by
  let A : ℝ := N / Q
  have hA : 2 ≤ A := (le_div_iff₀ hQ).mpr hN
  have hA0 : 0 < A := by linarith
  have hJlow : A - 1 ≤ J := by
    have hh := (abs_le.mp hJ).1
    dsimp only [A]
    linarith
  have hJ0 : 0 < J := by linarith
  have hhalf : A / 2 ≤ J := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hX' : |X - A / d| ≤ 1 := by
    simpa only [A, div_div] using hX
  have hsmall : |(J - A) / d| ≤ 1 / d := by
    rw [abs_div, abs_of_pos hd0]
    exact div_le_div_of_nonneg_right hJ hd0.le
  have hone : 1 / d ≤ (1 : ℝ) := (div_le_one hd0).mpr hd
  have hnum : |(X - A / d) - (J - A) / d| ≤ 2 := by
    exact (abs_sub _ _).trans (by linarith)
  have heq : X / J - 1 / d = ((X - A / d) - (J - A) / d) / J := by
    field_simp
    <;> ring
  calc
    |X / J - 1 / d| = |(X - A / d) - (J - A) / d| / J := by
      rw [heq, abs_div, abs_of_pos hJ0]
    _ ≤ 2 / J := div_le_div_of_nonneg_right hnum hJ0.le
    _ ≤ 4 / A := (div_le_div_iff₀ hJ0 hA0).mpr (by linarith)
    _ = 4 * Q / N := by
      simp only [A, div_div_eq_mul_div]

/-- The normalization theorem with natural moduli and counts. -/
theorem progression_normalization_nat (N : ℝ) (Q d X J : ℕ)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hd : 1 ≤ d)
    (hX : |(X : ℝ) - N / ((Q : ℝ) * d)| ≤ 1)
    (hJ : |(J : ℝ) - N / Q| ≤ 1) :
    |(X : ℝ) / J - 1 / (d : ℝ)| ≤ 4 * Q / N :=
  progression_normalization N Q d X J (by exact_mod_cast hQ) hN
    (by exact_mod_cast hd) hX hJ

/-- Direct transfer for the two actual classes modulo Q and Qd. -/
theorem initial_classes_normalization (N : ℝ) (Q d s v : ℕ)
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hd : 1 ≤ d) :
    |((initialClass N (Q * d) v).card : ℝ) / (initialClass N Q s).card -
      1 / (d : ℝ)| ≤ 4 * Q / N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hN0 : 0 ≤ N := by linarith
  apply progression_normalization_nat N Q d _ _ hQ hN hd
  · simpa only [Nat.cast_mul] using
      (initial_class_card_error_sharp N (Q * d) v hN0
        (Nat.mul_pos hQ (by omega : 0 < d))).le
  · exact (initial_class_card_error_sharp N Q s hN0 hQ).le

#print axioms initial_class_card_error_sharp
#print axioms progression_normalization
#print axioms initial_classes_normalization

end LambertDigits.Arithmetic.Model.ModelImport
