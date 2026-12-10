import LambertDigits.Poisson.Hits.MomentsPoissonScales
import LambertDigits.Poisson.Hits.WindowCharacteristic

/-!
# Injective coordinate selection and integer height shifts

An additional export of the established window endpoint.
The existing endpoints are independent of this additional export.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

/-- Fourier coordinates not selected receive parameter zero. -/
def selectionParameter {r R : ℕ} (e : Fin r ↪ Fin R) (theta : Fin r → ℝ) : Fin R → ℝ :=
  Function.extend e theta (fun _ => 0)

@[simp] theorem selection_parameter_image {r R : ℕ} (e : Fin r ↪ Fin R)
    (theta : Fin r → ℝ) (j : Fin r) :
    selectionParameter e theta (e j) = theta j :=
  e.injective.extend_apply theta (fun _ => 0) j

theorem selection_parameter_outside {r R : ℕ} (e : Fin r ↪ Fin R)
    (theta : Fin r → ℝ) (j : Fin R) (hj : j ∉ univ.image e) :
    selectionParameter e theta j = 0 := by
  apply Function.extend_apply'
  rintro ⟨i, rfl⟩
  exact hj (mem_image.mpr ⟨i, mem_univ _, rfl⟩)

theorem sum_selection_parameter {r R : ℕ} (e : Fin r ↪ Fin R)
    (theta : Fin r → ℝ) (v : Fin R → ℝ) :
    (∑ j, selectionParameter e theta j * v j) = ∑ i, theta i * v (e i) := by
  calc
    _ = ∑ j ∈ univ.image e, selectionParameter e theta j * v j := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      rw [selection_parameter_outside e theta j hj, zero_mul]
    _ = _ := by
      rw [sum_image e.injective.injOn]
      simp only [selection_parameter_image]

theorem window_vector_test_selection {r R : ℕ} (e : Fin r ↪ Fin R)
    (theta : Fin r → ℝ) (v : Fin R → ℕ) :
    windowVectorTest (selectionParameter e theta) v =
      windowVectorTest theta (fun i => v (e i)) := by
  unfold windowVectorTest
  congr 1
  exact sum_selection_parameter e theta (fun j => (v j : ℝ))

theorem poisson_minus_selection {r R : ℕ} (e : Fin r ↪ Fin R)
    (theta : Fin r → ℝ) :
    LambertDigits.Digits.Laws.poissonMinus R (selectionParameter e theta) =
      LambertDigits.Digits.Laws.poissonMinus r theta := by
  unfold LambertDigits.Digits.Laws.poissonMinus
  calc
    _ = ∏ j ∈ univ.image e,
        Complex.exp (LambertDigits.Digits.Laws.expI (selectionParameter e theta j) - 1) := by
      symm
      apply prod_subset (subset_univ _)
      intro j _ hj
      rw [selection_parameter_outside e theta j hj]
      simp [LambertDigits.Digits.Laws.expI]
    _ = _ := by
      rw [prod_image e.injective.injOn]
      simp only [selection_parameter_image]

/-- The joint window Fourier endpoint for an arbitrary full count. -/
def windowPoissonOn (H : ℕ → ℕ) (Ys : Set ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ theta : Fin R → ℝ,
    Tendsto (LambertDigits.Digits.Laws.scaleMean
      (fun m => windowVectorTest theta (fun j => H (m + (j.val + 1)))))
      (atTop ⊓ 𝓟 Ys) (𝓝 (LambertDigits.Digits.Laws.poissonMinus R theta))

/-- Every injective selection within an established window has the
corresponding product characteristic function. No new scale set is chosen. -/
theorem window_poisson_selection {H : ℕ → ℕ} {Ys : Set ℝ}
    (h : windowPoissonOn H Ys) {r R : ℕ} (hR : 1 ≤ R)
    (e : Fin r ↪ Fin R) (theta : Fin r → ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean
      (fun m => windowVectorTest theta (fun j => H (m + ((e j).val + 1)))))
      (atTop ⊓ 𝓟 Ys) (𝓝 (LambertDigits.Digits.Laws.poissonMinus r theta)) := by
  simpa only [window_vector_test_selection, poisson_minus_selection] using
    h R hR (selectionParameter e theta)

/-- A fixed integer pattern is embedded in a positive window by a fixed
translation, including when the coordinate set is empty. -/
theorem exists_shifted_window_embedding {r : ℕ} (rho : Fin r → ℤ)
    (hrho : Function.Injective rho) :
    ∃ s R : ℕ, 1 ≤ R ∧ ∃ e : Fin r ↪ Fin R,
      ∀ j, (s : ℤ) + rho j = ((e j).val : ℤ) + 1 := by
  let A := univ.sup (fun j => (rho j).natAbs)
  let s := A + 1
  let R := 2 * A + 2
  have hbound (j : Fin r) : -(A : ℤ) ≤ rho j ∧ rho j ≤ (A : ℤ) := by
    have hnat : (rho j).natAbs ≤ A := le_sup (f := fun j => (rho j).natAbs) (mem_univ j)
    have hcast : ((rho j).natAbs : ℤ) ≤ (A : ℤ) := by exact_mod_cast hnat
    have hp := Int.le_natAbs (a := rho j)
    have hn := Int.le_natAbs (a := -(rho j))
    rw [Int.natAbs_neg] at hn
    omega
  have hpos (j : Fin r) : 1 ≤ (s : ℤ) + rho j := by
    have := (hbound j).1
    dsimp only [s]
    omega
  have hlt (j : Fin r) : ((s : ℤ) + rho j).toNat - 1 < R := by
    have := (hbound j).2
    have := hpos j
    dsimp only [s, R]
    omega
  let e : Fin r ↪ Fin R :=
    ⟨fun j => ⟨((s : ℤ) + rho j).toNat - 1, hlt j⟩, by
      intro i j hij
      have heq := congrArg Fin.val hij
      have hi := hpos i
      have hj := hpos j
      apply hrho
      dsimp only at heq
      omega⟩
  refine ⟨s, R, by dsimp only [R]; omega, e, ?_⟩
  intro j
  have := hpos j
  change (s : ℤ) + rho j = ((((s : ℤ) + rho j).toNat - 1 : ℕ) : ℤ) + 1
  omega

/-- The full natural height count at a fixed integer shift.
The finitely many initial nonpositive heights are asymptotically irrelevant. -/
def countAtShift {r : ℕ} (H : ℕ → ℕ) (rho : Fin r → ℤ)
    (m : ℕ) (j : Fin r) : ℕ := H ((m : ℤ) + rho j).toNat

/-- Fixed positive or negative height shifts: the excess set is unchanged;
the existing 2s/Y theorem accounts for the translation error. -/
theorem window_poisson_integer_valued_shifts {H : ℕ → ℕ} {Ys : Set ℝ}
    (h : windowPoissonOn H Ys) {r : ℕ} (rho : Fin r → ℤ)
    (hrho : Function.Injective rho) (theta : Fin r → ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean
      (fun m => windowVectorTest theta (countAtShift H rho m)))
      (atTop ⊓ 𝓟 Ys) (𝓝 (LambertDigits.Digits.Laws.poissonMinus r theta)) := by
  obtain ⟨s, R, hR, e, he⟩ := exists_shifted_window_embedding rho hrho
  apply scales_limit_of_shift
    (fun m => windowVectorTest theta (countAtShift H rho m))
    (fun m => (norm_window_vector_test theta _).le) inf_le_left s
  have hv (m : ℕ) : countAtShift H rho (m + s) =
      fun j => H (m + ((e j).val + 1)) := by
    funext j
    unfold countAtShift
    congr 1
    have := he j
    omega
  simpa only [hv] using window_poisson_selection h hR e theta

#print axioms window_vector_test_selection
#print axioms poisson_minus_selection
#print axioms exists_shifted_window_embedding
#print axioms window_poisson_integer_valued_shifts

end LambertDigits.Poisson.Hits
