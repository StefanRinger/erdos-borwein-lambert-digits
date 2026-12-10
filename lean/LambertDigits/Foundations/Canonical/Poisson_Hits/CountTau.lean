import LambertDigits.Poisson.Hits.WindowTauCharacteristic
import LambertDigits.Poisson.Hits.WindowMarksMean
import LambertDigits.Foundations.Canonical.Poisson_Hits.MarksSourceHits
import LambertDigits.Poisson.Hits.OutsideTau

/-! # All marked sources and their strong window costs

The source set is literally the fiber from LambertDigits.Digits.Laws. Exterior sources
only affect the base heights of their windows: all marks are restored
together, without an additional factor from the number of marks.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

theorem inner_tau_sources_eq {m L x R : ℕ} (gamma : LambertDigits.Digits.Laws.OddResidue R)
    (h : ¬ tauOutsideHits m L x) :
    ((Ioc m (m + L)).filter fun q => LambertDigits.Digits.Laws.hTau q = m + x ∧
      LambertDigits.Digits.Laws.markU q % 2 ^ R = gamma.val.val) =
      ((LambertDigits.Digits.Laws.sourcesTau (m + x)).filter fun q =>
        LambertDigits.Digits.Laws.markU q % 2 ^ R = gamma.val.val) := by
  ext q
  simp only [mem_filter, mem_Ioc, LambertDigits.Digits.Laws.mem_sourcesTau]
  constructor
  · rintro ⟨⟨hq, _⟩, he, hg⟩
    exact ⟨⟨by omega, he⟩, hg⟩
  · rintro ⟨⟨hq, he⟩, hg⟩
    have hi : q ∈ Ioc m (m + L) := by
      by_contra hn
      exact h ⟨q, hq, hn, he⟩
    exact ⟨mem_Ioc.mp hi, he, hg⟩

def fullTauCount (Y eta : ℝ) (R : ℕ) (n : ℕ)
    (a : Fin (J Y eta * TauArray.G R)) : ℕ :=
  let c := ((cellsEncoding (words Y eta) (x0 Y) (ell Y)).symm
    (marksCellProjection a)).val
  ((LambertDigits.Digits.Laws.sourcesTau (coverIndex c.1 n + c.2)).filter fun q =>
    LambertDigits.Digits.Laws.markU q % 2 ^ R = (TauArray.cellMark R a).val.val).card

def tauOutsideCells (Y eta : ℝ) (n : ℕ) : Finset (Fin (J Y eta)) :=
  univ.filter fun a =>
    let c := ((cellsEncoding (words Y eta) (x0 Y) (ell Y)).symm a).val
    tauOutsideHits (coverIndex c.1 n) (LPrime Y) c.2

theorem full_tau_count_eq_outside (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ d ∈ words Y eta, d ∣ Q Y)
    (a : Fin (J Y eta * TauArray.G R))
    (ha : marksCellProjection a ∉ tauOutsideCells Y eta n) :
    ReadField.hits (TauArray.fullArithList Y eta R hR s n) a =
      fullTauCount Y eta R n a := by
  rw [TauArray.full_arith_list_hits_eq Y eta R hR s n hn hdQ]
  apply congrArg Finset.card
  apply inner_tau_sources_eq
  simpa only [tauOutsideCells, mem_filter, mem_univ, true_and] using ha

theorem full_tau_count_window (Y eta : ℝ) (R : ℕ) (n : ℕ)
    (d : {d // d ∈ words Y eta}) (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)})
    (j : Fin (R * TauArray.G R)) :
    fullTauCount Y eta R n (windowWithMarks
      (windowFromPair (words Y eta) (x0 Y) (ell Y) R d x) j) =
      tauWindowHits R (coverIndex d.val n + x.val) j := by
  simp only [fullTauCount, marks_projection_window, tau_cell_mark_window,
    windowFromPair, encodedWindow, Equiv.symm_apply_apply, windowCell,
    tauWindowHits, LambertDigits.Digits.Laws.hitTau, Nat.add_assoc]

theorem full_tau_test_window (Y eta : ℝ) {R : ℕ}
    (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) (n : ℕ)
    (d : {d // d ∈ words Y eta}) (x : {x // x ∈ Ioc (x0 Y) (ell Y - R)}) :
    windowVectorTest (tauWindowTheta R theta) (fun j => fullTauCount Y eta R n
      (windowWithMarks (windowFromPair (words Y eta) (x0 Y) (ell Y) R d x) j)) =
      LambertDigits.Digits.Laws.testTau R theta (coverIndex d.val n + x.val) := by
  simp only [full_tau_count_window, window_vector_test_hit_tau]

/-- A change of base height simultaneously pays for all marks above it. -/
theorem marks_window_norm_differences_le {J r G : ℕ}
    (V : Finset (Fin r → Fin J)) (A : Finset (Fin J)) (b : ℕ)
    (hueber : ∀ a ∈ A, (V.filter fun w => ∃ j, w j = a).card ≤ b)
    (N N' : Fin (J * G) → ℕ) (Psi : (Fin (r * G) → ℕ) → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hPsi : ∀ v, ‖Psi v‖ ≤ C)
    (hgleich : ∀ a, marksCellProjection a ∉ A → N a = N' a) :
    (∑ w ∈ V, ‖Psi (fun j => N (windowWithMarks w j)) -
      Psi (fun j => N' (windowWithMarks w j))‖) ≤ 2 * C * b * A.card := by
  let f := fun w : Fin r → Fin J =>
    ‖Psi (fun j => N (windowWithMarks w j)) -
      Psi (fun j => N' (windowWithMarks w j))‖
  have he : ∑ w ∈ perturbedWindow V A, f w = ∑ w ∈ V, f w := by
    apply sum_subset (filter_subset _ _)
    intro w hw hn
    have hnot : ∀ j, w j ∉ A := by
      intro j hj
      exact hn (mem_filter.mpr ⟨hw, j, hj⟩)
    have heq : (fun j => N (windowWithMarks w j)) =
        (fun j => N' (windowWithMarks w j)) := by
      funext j
      exact hgleich _ (by simpa only [marks_projection_window] using
        (hnot (finProdFinEquiv.symm j).1))
    simp only [f, heq, sub_self, norm_zero]
  change (∑ w ∈ V, f w) ≤ _
  rw [← he]
  have hc : ((perturbedWindow V A).card : ℝ) ≤ (b : ℝ) * A.card := by
    exact_mod_cast card_perturbed_window_le V A b hueber
  calc
    _ ≤ ∑ _w ∈ perturbedWindow V A, 2 * C := by
      apply sum_le_sum
      intro w _
      have hb := norm_sub_le (Psi (fun j => N (windowWithMarks w j)))
        (Psi (fun j => N' (windowWithMarks w j)))
      dsimp [f]
      linarith [hPsi (fun j => N (windowWithMarks w j)),
        hPsi (fun j => N' (windowWithMarks w j))]
    _ = 2 * C * ((perturbedWindow V A).card : ℝ) := by simp; ring
    _ ≤ 2 * C * ((b : ℝ) * A.card) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

theorem full_tau_window_error_le (Y eta : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ d ∈ words Y eta, d ∣ Q Y)
    (theta : Fin (R * TauArray.G R) → ℝ) :
    (∑ w ∈ markedWindowFamily (words Y eta) (x0 Y) (ell Y) R (TauArray.G R),
      ‖windowVectorTest theta (fun j =>
          ReadField.hits (TauArray.fullArithList Y eta R hR s n) (w j)) -
        windowVectorTest theta (fun j => fullTauCount Y eta R n (w j))‖) /
        (markedWindowFamily (words Y eta) (x0 Y) (ell Y) R (TauArray.G R)).card ≤
      2 * R * (tauOutsideCells Y eta n).card /
        (windowFamily (words Y eta) (x0 Y) (ell Y) R).card := by
  rw [sum_marked_window_family _ _ _ _ _ (TauArray.G_pos R hR),
    card_marked_window_family _ _ _ _ _ (TauArray.G_pos R hR)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [mul_one] using marks_window_norm_differences_le
    (windowFamily (words Y eta) (x0 Y) (ell Y) R) (tauOutsideCells Y eta n) R
    (fun a _ => window_family_overlap _ _ _ _ hR a)
    (ReadField.hits (TauArray.fullArithList Y eta R hR s n))
    (fullTauCount Y eta R n) (windowVectorTest theta) 1 (by norm_num)
    (fun v => (norm_window_vector_test theta v).le)
    (fun a ha => full_tau_count_eq_outside Y eta R hR s n hn hdQ a ha)

theorem card_tau_outside_cells (Y eta : ℝ) (n : ℕ) :
    ((tauOutsideCells Y eta n).card : ℝ) =
      ∑ d ∈ words Y eta, ∑ x ∈ Ioc (x0 Y) (ell Y),
        if tauOutsideHits (coverIndex d n) (LPrime Y) x then (1 : ℝ) else 0 := by
  simp only [tauOutsideCells, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  have he := sum_cells_encoding (words Y eta) (x0 Y) (ell Y)
    (fun c => if tauOutsideHits (coverIndex c.1 n) (LPrime Y) c.2 then (1 : ℝ) else 0)
  simpa only [cells, sum_product, J, M] using he

#print axioms inner_tau_sources_eq
#print axioms full_tau_test_window
#print axioms marks_window_norm_differences_le
#print axioms full_tau_window_error_le

end LambertDigits.Poisson.Hits
