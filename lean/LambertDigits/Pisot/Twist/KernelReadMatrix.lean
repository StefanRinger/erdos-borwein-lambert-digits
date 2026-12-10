import LambertDigits.Pisot.Twist.KernelPeriodic
import LambertDigits.Pisot.Transfer.ActiveReadMatrix

/-!
# The twisted bilateral reading matrix

The original candidates and reading coordinates remain the same.
In each row, the kernel carries the periodic value at the lifted
cofactor; zero and backward positions are also included in the matrix.
-/

noncomputable section
open Finset LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Twist

def rowWeightedReadMatrix {I D : Type} {q : ℕ}
    (J : Finset ℤ) (read : D → ℤ → I) (kernel : ℤ → Fin q → ℝ)
    (weights : D → ℤ → ℝ) (d : D) (i : I) : Fin q → ℝ :=
  torusReadMatrix J read (fun j => weights d j • kernel j) d i

theorem rowWeightedReadPoint_eq_affine {I B D : Type}
    [Fintype I] [Fintype B] {q : ℕ}
    (J : Finset ℤ) (read : D → ℤ → I) (kernel : ℤ → Fin q → ℝ)
    (weights : D → ℤ → ℝ) (rest : D → ℤ → ℝ) (value : B → ℝ)
    (z : I × B → ℕ) (d : D) :
    (∑ j ∈ J, (rest d j + ∑ b, value b * (z (read d j, b) : ℝ)) •
      (weights d j • kernel j)) =
      colorAffinePoint (fun d => ∑ j ∈ J, rest d j • (weights d j • kernel j))
        (rowWeightedReadMatrix J read kernel weights) value z d := by
  exact color_read_point_eq_affine J read (fun j => weights d j • kernel j)
    rest value z d

theorem rowWeightedBilateralReadMatrix_unshared {I D : Type} [DecidableEq D] {q : ℕ}
    (β : ℝ) (v : Fin q → ℝ) (stable : ℕ → Fin q → ℝ)
    (J : Finset ℤ) (read : D → ℤ → I) (weights : D → ℤ → ℝ)
    (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (hread : ∀ d j, (d, j) ∈ P → read d (j : ℤ) = offset (d, j))
    (hmem : ∀ d j, (d, j) ∈ P → (j : ℤ) ∈ J)
    (hpos : ∀ d j, (d, j) ∈ P → 0 < j)
    (hunshared : ∀ d' j, (d', j) ∈ P → ∀ d u, u ∈ J →
      read d u = offset (d', j) → d' = d ∧ (j : ℤ) = u)
    (d d' : D) (j : ℕ) (hj : (d', j) ∈ P) :
    rowWeightedReadMatrix J read (bilateralReadKernel β v stable) weights d
      (offset (d', j)) =
      if d' = d then (weights d' (j : ℤ) * betaPivotWeight β j) • v else 0 := by
  unfold rowWeightedReadMatrix
  rw [torusReadMatrix_unshared J read
    (fun t => weights d t • bilateralReadKernel β v stable t)
    P offset hread hmem hunshared d d' j hj]
  rw [bilateralReadKernel_nat_pos β v stable (hpos d' j hj)]
  split_ifs with h
  · subst d'
    rw [smul_smul]
  · rfl

def twistReadWeight (χ : ℤ → ℤ) (k₀ : ℕ) (f : ℕ → ℤ) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (r : Fin k₀)
    (d : ↥(dilations (activeD f Y))) (j : ℤ) : ℝ :=
  (χ (activeRowsValue d.val
    (relativeResidueLift k₀ (frameworkModulus (activeD f Y)) s.val r) j) : ℝ)

/-- This is literally the quotient written in the paper, including signed j. -/
theorem twistReadWeight_eq_cofactor (χ : ℤ → ℤ) (k₀ : ℕ) (f : ℕ → ℤ) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) (r : Fin k₀)
    (d : ↥(dilations (activeD f Y))) (j : ℤ) :
    twistReadWeight χ k₀ f Y s r d j =
      (χ ((((relativeResidueLift k₀ (frameworkModulus (activeD f Y)) s.val r : ℕ) : ℤ) +
        activeRowsOffset d.val s.val j) / (d.val : ℤ)) : ℝ) := by
  have hd : (d.val : ℤ) ≠ 0 := by exact_mod_cast (dilatation_pos d.property).ne'
  rw [active_rows_offset_source_identity (dilatation_pos d.property)
    (dilatation_le d.property) (relativeResidueLift_modEq k₀ _ s.val r) j,
    Int.mul_ediv_cancel_left _ hd]
  rfl

def twistPisotReadMatrix {β : ℝ} (hβ : IsPisot β) (χ : ℤ → ℤ) (k₀ : ℕ)
    (f : ℕ → ℤ) (c Y : ℝ) (s : Fin (frameworkModulus (activeD f Y))) (r : Fin k₀) :
    ↥(dilations (activeD f Y)) → ↥(activeShifts f c Y) → Fin (pisotDegree β) → ℝ :=
  rowWeightedReadMatrix (activeReadWindow f c Y) (activeReadIndex f c Y s)
    (bilateralReadKernel β (powerVector (pisotDegree β) β) (pisotStableSums hβ))
    (twistReadWeight χ k₀ f Y s r)

theorem twist_pisot_read_matrix_at_candidate {β : ℝ} (hβ : IsPisot β)
    (χ : ℤ → ℤ) (k₀ : ℕ) {f : ℕ → ℤ} {C c Y : ℝ} {hC : 1 ≤ C}
    {s : Fin (frameworkModulus (activeD f Y))} (r : Fin k₀)
    (hL : 0 < activeL0 f Y) (hfit : 2 * activeK f C hC β Y ≤ activeEll f Y)
    (d d' : ↥(dilations (activeD f Y))) (j : ℕ)
    (hj : (d', j) ∈ activeCandidates f C hC β Y s) :
    twistPisotReadMatrix hβ χ k₀ f c Y s r d
      (activeCandidatesOffset f c Y s (d', j)) =
      if d' = d then (twistReadWeight χ k₀ f Y s r d' (j : ℤ) * betaPivotWeight β j) •
        powerVector (pisotDegree β) β else 0 := by
  apply rowWeightedBilateralReadMatrix_unshared β _ _ (activeReadWindow f c Y)
    (activeReadIndex f c Y s) (twistReadWeight χ k₀ f Y s r)
    (activeCandidates f C hC β Y s) (activeCandidatesOffset f c Y s)
    (fun _ _ h => active_read_index_at_candidate hL hfit h)
    (fun _ _ h => active_candidates_mem_read_window hL hfit h)
    (fun d j h => ?_) (fun d' j h d u hu heq => ?_) d d' j hj
  · exact lt_of_lt_of_le (hL.trans_le (active_l0_le_k f C hC β Y))
      (active_candidates_positions hL hfit h).1
  · have hv := congrArg Subtype.val heq
    rw [active_read_index_value s d hu] at hv
    exact active_candidates_offset_unique hL hfit h d u hv

theorem twist_read_weight_candidate_bounds {β : ℝ} {χ : ℤ → ℤ} {k₀ : ℕ}
    (hk : 0 < k₀) (hχ : Function.Periodic χ (k₀ : ℤ))
    (hunit : ∀ z : ℤ, Int.gcd z (k₀ : ℤ) = 1 → χ z ≠ 0)
    {f : ℕ → ℤ} {C Y : ℝ} {hC : 1 ≤ C} (hkD : k₀ ≤ activeD f Y)
    {s : Fin (frameworkModulus (activeD f Y))} (r : Fin k₀)
    (d : ↥(dilations (activeD f Y))) (j : ℕ)
    (hj : (d, j) ∈ activeCandidates f C hC β Y s) :
    1 ≤ |twistReadWeight χ k₀ f Y s r d (j : ℤ)| ∧
      |twistReadWeight χ k₀ f Y s r d (j : ℤ)| ≤ (periodicIntegerMax k₀ χ : ℝ) := by
  let s' := relativeResidueLift k₀ (frameworkModulus (activeD f Y)) s.val r
  have hrough := (candidates_field_at_source (mem_candidates_rows_field.mp hj)
    (relativeResidueLift_modEq k₀ (frameworkModulus (activeD f Y)) s.val r)).1
  have hx : ∀ p : ℕ, p.Prime → p ≤ activeD f Y →
      ¬ (p : ℤ) ∣ activeRowsValue d.val s' (j : ℤ) := by
    intro p hp hpD hdiv
    apply hrough p hp hpD
    dsimp only [activeRowsValue, s'] at hdiv
    exact_mod_cast hdiv
  exact (rough_periodic_weight_bounds hk hkD hχ hunit hx).2

theorem liftedRow_modEq {D k₀ n : ℕ} (hk : 0 < k₀)
    (s : Fin (frameworkModulus D)) (hns : Nat.ModEq (frameworkModulus D) n s.val)
    (d : ↥(dilations D)) (j : ℤ) :
    Int.ModEq (k₀ : ℤ) (activeRowsValue d.val n j)
      (activeRowsValue d.val
        (relativeResidueLift k₀ (frameworkModulus D) s.val (sourceLiftDigit k₀ hk (frameworkModulus D) n)) j) := by
  have hdQ : d.val ∣ frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus
      (mem_Icc.mpr ⟨dilatation_pos d.property, dilatation_le d.property⟩)) _
  have hdQz : (d.val : ℤ) ∣ (frameworkModulus D : ℤ) := by exact_mod_cast hdQ
  have hd : (d.val : ℤ) ≠ 0 := by exact_mod_cast (dilatation_pos d.property).ne'
  have hlift := sourceLift_modEq hk s.isLt hns
  have hdiv : (d.val : ℤ) * (k₀ : ℤ) ∣ (k₀ : ℤ) * (frameworkModulus D : ℤ) := by
    simpa only [mul_comm (d.val : ℤ) (k₀ : ℤ)] using
      mul_dvd_mul (dvd_refl (k₀ : ℤ)) hdQz
  have hsmall := (hlift.of_dvd hdiv).add_right (activeRowsOffset d.val s.val j)
  rw [active_rows_offset_source_identity (dilatation_pos d.property)
    (dilatation_le d.property) hns j,
    active_rows_offset_source_identity (dilatation_pos d.property)
      (dilatation_le d.property) (relativeResidueLift_modEq k₀ _ s.val _) j] at hsmall
  exact Int.ModEq.mul_left_cancel' hd hsmall

theorem twist_read_weight_at_source {χ : ℤ → ℤ} {k₀ : ℕ} (hk : 0 < k₀)
    (hχ : Function.Periodic χ (k₀ : ℤ)) (f : ℕ → ℤ) (Y : ℝ)
    (s : Fin (frameworkModulus (activeD f Y))) {n : ℕ}
    (hns : Nat.ModEq (frameworkModulus (activeD f Y)) n s.val)
    (d : ↥(dilations (activeD f Y))) (j : ℤ) :
    twistReadWeight χ k₀ f Y s
      (sourceLiftDigit k₀ hk (frameworkModulus (activeD f Y)) n) d j =
      (χ (activeRowsValue d.val n j) : ℝ) := by
  exact congrArg (fun z : ℤ => (z : ℝ))
    (periodic_eq_of_intModEq hχ (liftedRow_modEq hk s hns d j)).symm

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.twist_pisot_read_matrix_at_candidate
#print axioms LambertDigits.Pisot.Twist.twist_read_weight_candidate_bounds
#print axioms LambertDigits.Pisot.Twist.twist_read_weight_at_source
