import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! # An elementary conclusion through Vandermonde and Hermite

The coefficients of a polynomial in a second variable are separated
by Vandermonde moments. Sufficiently many vanishing derivatives at
distinct points then force each univariate coefficient polynomial to vanish.
-/

noncomputable section

open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

variable {F : Type*} [Field F] [CharZero F]

/-- Nonvanishing weights do not change invertibility of the
Vandermonde moment matrix. -/
theorem weighted_moments_eq_zero {T : ℕ} (f w v : Fin T → F)
    (hf : Function.Injective f) (hw : ∀ j, w j ≠ 0)
    (hmom : ∀ k : Fin T,
      (∑ j : Fin T, f j ^ (k : ℕ) * w j * v j) = 0) :
    ∀ j, v j = 0 := by
  classical
  have hz : (fun j => w j * v j) = (0 : Fin T → F) :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf (by
      intro k
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hmom k)
  intro j
  have hj : w j * v j = 0 := congrFun hz j
  exact (mul_eq_zero.mp hj).resolve_left (hw j)

/-- In characteristic zero, the frequencies b j are distinct
provided b is nonzero. -/
theorem nat_frequency_injective {T : ℕ} {b : F} (hb : b ≠ 0) :
    Function.Injective (fun j : Fin T => b * ((j : ℕ) : F)) := by
  intro i j hij
  apply Fin.ext
  have hcast : ((i : ℕ) : F) = ((j : ℕ) : F) := mul_left_cancel₀ hb hij
  exact_mod_cast hcast

/-- The Hermite zero conclusion, including the empty boundary cases. -/
theorem polynomial_eq_zero_of_jets {N M : ℕ}
    (x : Fin N → F) (hx : Function.Injective x) (P : Polynomial F)
    (hdegree : P.degree < ((M * N : ℕ) : WithBot ℕ))
    (hjets : ∀ s : Fin N, ∀ r : ℕ, r < M →
      ((Polynomial.derivative^[r]) P).eval (x s) = 0) :
    P = 0 := by
  classical
  by_contra hP
  have hnat : P.natDegree < M * N := by
    rw [Polynomial.degree_eq_natDegree hP] at hdegree
    exact WithBot.coe_lt_coe.mp hdegree
  have hM : 0 < M := by
    by_contra hM
    have hzero : M = 0 := by omega
    simp [hzero] at hnat
  have hmult : ∀ s : Fin N, M ≤ P.rootMultiplicity (x s) := by
    intro s
    have h := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative
      (p := P) (t := x s) (n := M - 1) hP (by
        intro r hr
        change ((Polynomial.derivative^[r]) P).eval (x s) = 0
        exact hjets s r (by omega))
    omega
  have hsubset : Finset.univ.image x ⊆ P.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨s, _hs, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    change P.eval (x s) = 0
    simpa using hjets s 0 hM
  have hsum : (∑ s : Fin N, P.rootMultiplicity (x s)) ≤ P.roots.card := by
    calc
      _ = ∑ z ∈ Finset.univ.image x, P.roots.count z := by
        rw [Finset.sum_image hx.injOn]
        simp only [Polynomial.count_roots]
      _ ≤ ∑ z ∈ P.roots.toFinset, P.roots.count z :=
        Finset.sum_le_sum_of_subset hsubset
      _ = P.roots.card := Multiset.toFinset_sum_count_eq _
  have hlower : M * N ≤ ∑ s : Fin N, P.rootMultiplicity (x s) := by
    calc
      M * N = ∑ _s : Fin N, M := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun s _hs => hmult s)
  have hbad : M * N ≤ P.natDegree :=
    hlower.trans (hsum.trans (Polynomial.card_roots' P))
  omega

/-- Rectangular conclusion for a family Q_j of polynomials in X. -/
theorem mixed_moment_closure {N M T D : ℕ}
    (x : Fin N → F) (hx : Function.Injective x)
    (y : Fin N → F) (hy : ∀ s, y s ≠ 0) (b : F) (hb : b ≠ 0)
    (Q : Fin T → Polynomial F)
    (hdegree : ∀ j, (Q j).degree < (D : WithBot ℕ))
    (hsize : D ≤ M * N)
    (hmom : ∀ s : Fin N, ∀ r : ℕ, r < M → ∀ k : Fin T,
      (∑ j : Fin T, (b * ((j : ℕ) : F)) ^ (k : ℕ) * y s ^ (j : ℕ) *
        ((Polynomial.derivative^[r]) (Q j)).eval (x s)) = 0) :
    ∀ j, Q j = 0 := by
  have hder : ∀ s : Fin N, ∀ r : ℕ, r < M → ∀ j : Fin T,
      ((Polynomial.derivative^[r]) (Q j)).eval (x s) = 0 := by
    intro s r hr
    exact weighted_moments_eq_zero
      (fun j : Fin T => b * ((j : ℕ) : F))
      (fun j : Fin T => y s ^ (j : ℕ))
      (fun j : Fin T => ((Polynomial.derivative^[r]) (Q j)).eval (x s))
      (nat_frequency_injective hb) (fun j => pow_ne_zero _ (hy s)) (hmom s r hr)
  intro j
  apply polynomial_eq_zero_of_jets (M := M) x hx (Q j)
  · exact (hdegree j).trans_le (WithBot.coe_le_coe.mpr hsize)
  · intro s r hr
    exact hder s r hr j

/-- Adapter for data under a total-order bound r + k < S. -/
theorem mixed_moment_closure_of_totalOrder {N S T D : ℕ}
    (x : Fin N → F) (hx : Function.Injective x)
    (y : Fin N → F) (hy : ∀ s, y s ≠ 0) (b : F) (hb : b ≠ 0)
    (Q : Fin T → Polynomial F)
    (hdegree : ∀ j, (Q j).degree < (D : WithBot ℕ))
    (hsize : D ≤ (S + 1 - T) * N)
    (hmom : ∀ s : Fin N, ∀ r k : ℕ, r + k < S →
      (∑ j : Fin T, (b * ((j : ℕ) : F)) ^ k * y s ^ (j : ℕ) *
        ((Polynomial.derivative^[r]) (Q j)).eval (x s)) = 0) :
    ∀ j, Q j = 0 := by
  apply mixed_moment_closure (M := S + 1 - T) x hx y hy b hb Q hdegree hsize
  intro s r hr k
  apply hmom s r (k : ℕ)
  have hk : (k : ℕ) < T := k.isLt
  omega

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.weighted_moments_eq_zero
#print axioms LambertDigits.Transcendence.LinearForms.nat_frequency_injective
#print axioms LambertDigits.Transcendence.LinearForms.polynomial_eq_zero_of_jets
#print axioms LambertDigits.Transcendence.LinearForms.mixed_moment_closure
#print axioms LambertDigits.Transcendence.LinearForms.mixed_moment_closure_of_totalOrder
