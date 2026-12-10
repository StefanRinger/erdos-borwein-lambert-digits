import LambertDigits.Poisson.Hits.WindowMarksMean
import LambertDigits.Certificates.PureExcessCellMean

/-! # Selecting a fixed absolute starting phase before any averaging -/
noncomputable section
open Finset LambertDigits.Poisson.Hits
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois.WindowSelection

def starts (ds : Finset ℕ) (x0 ell R q : ℕ) (offset : ℕ → ℤ) (b : ℤ) : Finset (ℕ × ℕ) :=
  (windowStarts ds x0 ell R).filter (fun v => Int.ModEq (q : ℤ) (offset v.1 + v.2) b)

def code (ds : Finset ℕ) (x0 ell R G q : ℕ) (offset : ℕ → ℤ) (b : ℤ)
    (v : {v // v ∈ starts ds x0 ell R q offset b}) :
    Fin (R * G) → Fin (ds.card * (ell - x0) * G) :=
  windowWithMarks (encodedWindow ds x0 ell R ⟨v.val, (mem_filter.mp v.property).1⟩)

def windows (ds : Finset ℕ) (x0 ell R G q : ℕ) (offset : ℕ → ℤ) (b : ℤ) :
    Finset (Fin (R * G) → Fin (ds.card * (ell - x0) * G)) :=
  univ.image (code ds x0 ell R G q offset b)

theorem code_injective (ds : Finset ℕ) (x0 ell R G q : ℕ)
    (offset : ℕ → ℤ) (b : ℤ) (hR : 0 < R) (hG : 0 < G) :
    Function.Injective (code ds x0 ell R G q offset b) := by
  intro v w h
  have hbase := window_with_marks_injective hG h
  have hv := encoded_window_injective ds x0 ell R hR hbase
  apply Subtype.ext
  exact congrArg (fun z : {v // v ∈ windowStarts ds x0 ell R} => z.val) hv

theorem windows_subset (ds : Finset ℕ) (x0 ell R G q : ℕ)
    (offset : ℕ → ℤ) (b : ℤ) :
    windows ds x0 ell R G q offset b ⊆ markedWindowFamily ds x0 ell R G := by
  intro w hw
  obtain ⟨v, _, rfl⟩ := mem_image.mp hw
  apply mem_image.mpr
  refine ⟨encodedWindow ds x0 ell R ⟨v.val, (mem_filter.mp v.property).1⟩, ?_, rfl⟩
  exact mem_image.mpr ⟨_, mem_univ _, rfl⟩

theorem windows_card (ds : Finset ℕ) (x0 ell R G q : ℕ)
    (offset : ℕ → ℤ) (b : ℤ) (hR : 0 < R) (hG : 0 < G) :
    (windows ds x0 ell R G q offset b).card = (starts ds x0 ell R q offset b).card := by
  rw [windows, card_image_of_injective _ (code_injective ds x0 ell R G q offset b hR hG)]
  simp

theorem starts_card (ds : Finset ℕ) (x0 ell R q : ℕ) (offset : ℕ → ℤ) (b : ℤ) :
    (starts ds x0 ell R q offset b).card =
      ∑ a ∈ ds, ((Ioc x0 (ell - R)).filter (fun x : ℕ => Int.ModEq (q : ℤ) (offset a + (x : ℤ)) b)).card := by
  simp only [starts, windowStarts, card_filter, sum_product]

theorem absolute_congruence (q : ℕ) (a b : ℤ) (x : ℕ) :
    Int.ModEq (q : ℤ) (a + x) b ↔ Int.ModEq (q : ℤ) (x : ℤ) (b - a) := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  rw [show b - (a + (x : ℤ)) = b - a - x by ring]

theorem interval_selection_density (x0 ell R q : ℕ) (hq : 0 < q)
    (hwide : 4 * q ^ 2 ≤ ell - R - x0) (a b : ℤ) :
    ((ell - R - x0 : ℕ) : ℝ) / (2 * (q : ℝ)) ≤
      (((Ioc x0 (ell - R)).filter (fun x : ℕ => Int.ModEq (q : ℤ) (a + (x : ℤ)) b)).card : ℝ) := by
  have hAB : x0 ≤ ell - R := by
    have : 0 < 4 * q ^ 2 := by positivity
    omega
  have he := LambertDigits.Certificates.congruence_filter_Ioc_error hq hAB (b - a)
  simp_rw [← absolute_congruence q a b] at he
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hw : 4 * (q : ℝ) ^ 2 ≤ ((ell - R - x0 : ℕ) : ℝ) := by exact_mod_cast hwide
  have hsub : ((ell - R - x0 : ℕ) : ℝ) = ((ell - R : ℕ) : ℝ) - x0 := by
    exact Nat.cast_sub hAB
  rw [← hsub] at he
  have hlow := (abs_le.mp he).1
  have hhalf : ((ell - R - x0 : ℕ) : ℝ) / (2 * (q : ℝ)) ≤
      ((ell - R - x0 : ℕ) : ℝ) / q - 2 * q := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (q : ℝ))).mpr
    field_simp
    nlinarith
  linarith

theorem windows_density (ds : Finset ℕ) (x0 ell R G q : ℕ)
    (offset : ℕ → ℤ) (b : ℤ) (hR : 0 < R) (hG : 0 < G) (hq : 0 < q)
    (hwide : 4 * q ^ 2 ≤ ell - R - x0) :
    ((markedWindowFamily ds x0 ell R G).card : ℝ) / (2 * (q : ℝ)) ≤
      ((windows ds x0 ell R G q offset b).card : ℝ) := by
  rw [windows_card ds x0 ell R G q offset b hR hG,
    card_marked_window_family ds x0 ell R G hG, card_window_family ds x0 ell R hR,
    starts_card, Nat.cast_sum, Nat.cast_mul]
  have hh := sum_le_sum (fun a (_ : a ∈ ds) => interval_selection_density
    x0 ell R q hq hwide (offset a) b)
  simpa only [sum_const, nsmul_eq_mul, mul_div_assoc] using hh

end LambertDigits.NumberFields.Galois.WindowSelection

#print axioms LambertDigits.NumberFields.Galois.WindowSelection.windows_subset
#print axioms LambertDigits.NumberFields.Galois.WindowSelection.windows_density
