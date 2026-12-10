import LambertDigits.Pisot.Transfer.TorusReadMatrix
import LambertDigits.Pisot.Transfer.ActiveCandidates

/-! # The concrete bilateral Pisot read matrix on the active model field -/

noncomputable section
open Finset LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

def activeReadWindow (f : ℕ → ℤ) (c Y : ℝ) : Finset ℤ :=
  Icc (-(activeH f c Y : ℤ)) ((activeEll f Y + activeH f c Y : ℕ) : ℤ)

def activeReadIndex (f : ℕ → ℤ) (c Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (d : ↥(dilations (activeD f Y))) (j : ℤ) :
    ↥(activeShifts f c Y) :=
  if h : activeRowsOffset d.val s.val j ∈ activeShifts f c Y then
    ⟨activeRowsOffset d.val s.val j, h⟩ else ⟨0, active_shifts_zero_mem f c Y⟩

theorem active_read_index_value {f : ℕ → ℤ} {c Y : ℝ}
    (s : Fin (frameworkModulus (activeD f Y))) (d : ↥(dilations (activeD f Y)))
    {j : ℤ} (hj : j ∈ activeReadWindow f c Y) :
    (activeReadIndex f c Y s d j).val = activeRowsOffset d.val s.val j := by
  have hmem := active_rows_offset_mem (s := s.val) (dilatation_pos d.property)
    (dilatation_le d.property) j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  simp only [activeReadIndex, dif_pos hmem]

theorem active_candidates_mem_read_window {f : ℕ → ℤ} {C c β Y : ℝ} {hC : 1 ≤ C}
    {s : Fin (frameworkModulus (activeD f Y))}
    (hL : 0 < activeL0 f Y) (hfit : 2 * activeK f C hC β Y ≤ activeEll f Y)
    {dj : ↥(dilations (activeD f Y)) × ℕ}
    (hj : dj ∈ activeCandidates f C hC β Y s) : (dj.2 : ℤ) ∈ activeReadWindow f c Y := by
  have hb := active_candidates_positions hL hfit hj
  simp only [activeReadWindow, mem_Icc]
  constructor
  · have := Int.natCast_nonneg dj.2
    have := Int.natCast_nonneg (activeH f c Y)
    omega
  · exact_mod_cast (show dj.2 ≤ activeEll f Y + activeH f c Y by omega)

theorem active_read_index_at_candidate {f : ℕ → ℤ} {C c β Y : ℝ} {hC : 1 ≤ C}
    {s : Fin (frameworkModulus (activeD f Y))}
    (hL : 0 < activeL0 f Y) (hfit : 2 * activeK f C hC β Y ≤ activeEll f Y)
    {dj : ↥(dilations (activeD f Y)) × ℕ}
    (hj : dj ∈ activeCandidates f C hC β Y s) :
    activeReadIndex f c Y s dj.1 (dj.2 : ℤ) = activeCandidatesOffset f c Y s dj := by
  apply Subtype.ext
  rw [active_read_index_value s dj.1 (active_candidates_mem_read_window hL hfit hj),
    active_candidates_offset_value hL hfit hj]

def activeTorusReadMatrix {q : ℕ} (β : ℝ) (v : Fin q → ℝ)
    (stable : ℕ → Fin q → ℝ) (f : ℕ → ℤ) (c Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) :
    ↥(dilations (activeD f Y)) → ↥(activeShifts f c Y) → Fin q → ℝ :=
  torusReadMatrix (activeReadWindow f c Y) (activeReadIndex f c Y s)
    (bilateralReadKernel β v stable)

theorem active_torus_read_matrix_at_candidate {q : ℕ} (β : ℝ) (v : Fin q → ℝ)
    (stable : ℕ → Fin q → ℝ) {f : ℕ → ℤ} {C c Y : ℝ} {hC : 1 ≤ C}
    {s : Fin (frameworkModulus (activeD f Y))}
    (hL : 0 < activeL0 f Y) (hfit : 2 * activeK f C hC β Y ≤ activeEll f Y)
    (d d' : ↥(dilations (activeD f Y))) (j : ℕ)
    (hj : (d', j) ∈ activeCandidates f C hC β Y s) :
    activeTorusReadMatrix β v stable f c Y s d (activeCandidatesOffset f c Y s (d', j)) =
      if d' = d then betaPivotWeight β j • v else 0 := by
  apply bilateralReadMatrix_unshared β v stable (activeReadWindow f c Y)
    (activeReadIndex f c Y s) (activeCandidates f C hC β Y s)
    (activeCandidatesOffset f c Y s)
    (fun _ _ h => active_read_index_at_candidate hL hfit h)
    (fun _ _ h => active_candidates_mem_read_window hL hfit h)
    (fun d j h => ?_) (fun d' j h d u hu heq => ?_) d d' j hj
  · exact lt_of_lt_of_le (hL.trans_le (active_l0_le_k f C hC β Y))
      (active_candidates_positions hL hfit h).1
  · have hv := congrArg Subtype.val heq
    rw [active_read_index_value s d hu] at hv
    exact active_candidates_offset_unique hL hfit h d u hv

def activePisotReadMatrix {β : ℝ} (hβ : IsPisot β) (f : ℕ → ℤ) (c Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) :
    ↥(dilations (activeD f Y)) → ↥(activeShifts f c Y) → Fin (pisotDegree β) → ℝ :=
  activeTorusReadMatrix β (powerVector (pisotDegree β) β) (pisotStableSums hβ) f c Y s

theorem active_pisot_read_matrix_at_candidate {β : ℝ} (hβ : IsPisot β)
    {f : ℕ → ℤ} {C c Y : ℝ} {hC : 1 ≤ C} {s : Fin (frameworkModulus (activeD f Y))}
    (hL : 0 < activeL0 f Y) (hfit : 2 * activeK f C hC β Y ≤ activeEll f Y)
    (d d' : ↥(dilations (activeD f Y))) (j : ℕ)
    (hj : (d', j) ∈ activeCandidates f C hC β Y s) :
    activePisotReadMatrix hβ f c Y s d (activeCandidatesOffset f c Y s (d', j)) =
      if d' = d then betaPivotWeight β j • powerVector (pisotDegree β) β else 0 :=
  active_torus_read_matrix_at_candidate β _ _ hL hfit d d' j hj

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.active_pisot_read_matrix_at_candidate
