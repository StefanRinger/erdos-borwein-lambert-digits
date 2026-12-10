import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceWindowArithmetic
import LambertDigits.NumberFields.Binary.Law.ResonanceWindowSchema
import LambertDigits.Poisson.Hits.WindowMarksMean
import LambertDigits.Foundations.Canonical.Poisson_Hits.CountTau

/-! # Literal complete FinL source fibers and joint windows -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Literal count of all positive sources at the specified physical height. -/
def allCount (r L : ℕ) (z : ℤ) (ξ : Fin L) : ℕ :=
  Nat.card {n : ℕ // 0 < n ∧ physicalHeight d r n = z ∧ n % L = ξ.val}

def fullCellCount (r C L : ℕ) (Y η : ℝ) (n : ℕ)
    (v : Fin (cellCount r C Y η * L)) : ℕ :=
  let bξ := finProdFinEquiv.symm v
  let az := physicalCell r C Y η bξ.1
  allCount d r L ((r : ℤ) * coverIndex az.1 n + az.2) bξ.2

def outsideHit (r m len z : ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ∉ Ioc m (m + len) ∧ physicalHeight d r q = (r : ℤ) * m + z

def outsideCells (r C : ℕ) (Y η : ℝ) (n : ℕ) : Finset (Fin (cellCount r C Y η)) :=
  univ.filter fun b => outsideHit d r (coverIndex (physicalCell r C Y η b).1 n)
    (LambertDigits.Additive.Model.TameParameters.LPrime C Y) (physicalCell r C Y η b).2

theorem innerCount_eq_allCount (r L m len z : ℕ) (ξ : Fin L)
    (h : ¬outsideHit d r m len z) :
    innerCount d r L m len z ξ = allCount d r L ((r : ℤ) * m + z) ξ := by
  let T := (Ioc m (m + len)).filter
    (fun q => physicalHeight d r q = (r : ℤ) * m + z ∧ q % L = ξ.val)
  have hs (q : ℕ) : q ∈ T ↔
      0 < q ∧ physicalHeight d r q = (r : ℤ) * m + z ∧ q % L = ξ.val := by
    simp only [T, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hq, _⟩, hh, hξ⟩
      exact ⟨by omega, hh, hξ⟩
    · rintro ⟨hq, hh, hξ⟩
      have hi : q ∈ Ioc m (m + len) := by
        by_contra hn
        exact h ⟨q, hq, hn, hh⟩
      exact ⟨mem_Ioc.mp hi, hh, hξ⟩
  change T.card = Nat.card {q : ℕ //
    0 < q ∧ physicalHeight d r q = (r : ℤ) * m + z ∧ q % L = ξ.val}
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight hs)

theorem full_path_hits_eq_full_cell_count (r C L : ℕ) (hL : 0 < L) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hdQL : ∀ a ∈ words Y η, a * L ∣ Q Y)
    (v : Fin (cellCount r C Y η * L))
    (hv : marksCellProjection v ∉ outsideCells d r C Y η n) :
    ReadField.hits (fullPath d r C Y η
      (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η) s n) v =
      fullCellCount d r C L Y η n v := by
  obtain ⟨⟨b, ξ⟩, rfl⟩ := finProdFinEquiv.surjective v
  rw [full_path_hits_eq_inner_count d r C L hL Y η s n hn hdQ hdQL]
  simp only [fullCellCount, Equiv.symm_apply_apply]
  apply innerCount_eq_allCount d r L _ _ _ ξ
  simpa only [outsideCells, mem_filter, mem_univ, true_and,
    marksCellProjection, Equiv.symm_apply_apply] using hv

def fullWindowChar (r C L : ℕ) (Y η : ℝ) (s : Fin (Q Y)) {R : ℕ}
    (v : Fin R → Fin (cellCount r C Y η * L)) (theta : Fin R → ℝ) : ℂ :=
  ∑ n ∈ classSample Y s, (sampleWeight Y s n : ℂ) *
    windowVectorTest theta (fun j => fullCellCount d r C L Y η n (v j))

theorem fullCellCount_at_window (r C L : ℕ) (Y η : ℝ) {R : ℕ} (n : ℕ)
    (v : {v // v ∈ windowStarts (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) R}) (j : Fin (R * L)) :
    fullCellCount d r C L Y η n
      (windowWithMarks (encodedWindow (words Y η)
        (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) R v) j) =
      allCount d r L ((r : ℤ) * coverIndex v.val.1 n + v.val.2 +
        (finProdFinEquiv.symm j).1.val + 1) (finProdFinEquiv.symm j).2 := by
  simp only [fullCellCount, physicalCell, windowWithMarks,
    Equiv.symm_apply_apply, encodedWindow, windowCell, Nat.cast_add, Nat.cast_one]
  congr 1 <;> omega

def outsideWindowError (r C L : ℕ) (hL : 0 < L) (Y η : ℝ) (R : ℕ)
    (Psi : (Fin (R * L) → ℕ) → ℂ) (s : Fin (Q Y)) (n : ℕ) : ℝ :=
  (∑ v ∈ PartiallyActiveWindow.windows r C L R Y η,
    ‖Psi (fun j => ReadField.hits (fullPath d r C Y η
      (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η) s n) (v j)) -
      Psi (fun j => fullCellCount d r C L Y η n (v j))‖) /
    (PartiallyActiveWindow.windows r C L R Y η).card

/-- A changed physical height pays once for all L source classes. -/
theorem outsideWindowError_le (r C L : ℕ) (hL : 0 < L) (Y η : ℝ)
    (R : ℕ) (hR : 0 < R) (hJ : 0 < cellCount r C Y η)
    (hwide : 2 * R ≤ r * ell Y - r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (Psi : (Fin (R * L) → ℕ) → ℂ) (hPsi : ∀ v, ‖Psi v‖ ≤ 1)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hdQL : ∀ a ∈ words Y η, a * L ∣ Q Y) :
    outsideWindowError d r C L hL Y η R Psi s n ≤
      4 * R * (outsideCells d r C Y η n).card / cellCount r C Y η := by
  let V := windowFamily (words Y η)
    (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) R
  have hJr : (0 : ℝ) < cellCount r C Y η := by exact_mod_cast hJ
  have hd : (1 / 2 : ℝ) * cellCount r C Y η ≤ (V.card : ℝ) :=
    window_family_density _ _ _ _ hR hwide
  have hV : (0 : ℝ) < V.card := lt_of_lt_of_le (by positivity) hd
  have hb : outsideWindowError d r C L hL Y η R Psi s n ≤
      2 * R * (outsideCells d r C Y η n).card / V.card := by
    unfold outsideWindowError PartiallyActiveWindow.windows
    erw [sum_marked_window_family _ _ _ _ _ hL,
      card_marked_window_family _ _ _ _ _ hL]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [mul_one] using marks_window_norm_differences_le V
      (outsideCells d r C Y η n) R
      (fun v _ => window_family_overlap _ _ _ _ hR v)
      (ReadField.hits (fullPath d r C Y η
        (PartiallyActiveMarkField.residueClassesLabel r C L hL Y η) s n))
      (fullCellCount d r C L Y η n) Psi 1 (by norm_num) hPsi
      (fun v hv => full_path_hits_eq_full_cell_count d r C L hL Y η s n hn hdQ hdQL v hv)
  apply hb.trans
  apply (div_le_div_iff₀ hV hJr).mpr
  have hm := mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 4 * (R : ℝ) * (outsideCells d r C Y η n).card)
  nlinarith

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveWindowTransfer
