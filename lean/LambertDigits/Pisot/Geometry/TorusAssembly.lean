

import LambertDigits.Pisot.Geometry.PreparationTorus
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import LambertDigits.Digits.Laws.CircleFourier
import LambertDigits.Pisot.Geometry.Definitions

section Torus_000

/-!
# The expanding-eigenline adapter for the bilateral identity

The lattice-prefix argument uses inverse powers on the beta eigenline
and an actual scalar HasSum to obtain the required vector HasSum.
-/

noncomputable section

open Finset
open LambertDigits.Averages.MatrixCore

namespace LambertDigits.Pisot.Geometry

section Eigenline

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem linearEquiv_pow_apply_of_eq_smul (e : V ≃ₗ[ℝ] V)
    {β : ℝ} {v : V} (hv : e v = β • v) (n : ℕ) :
    (e ^ n) v = β ^ n • v := by
  by_cases hv0 : v = 0
  · subst v
    simp
  · have he : Module.End.HasEigenvector (e : Module.End ℝ V) β v :=
      ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩
    simpa only [Module.End.pow_apply, LinearEquiv.pow_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap] using
      Module.End.HasEigenvector.pow_apply he n

theorem linearEquiv_inv_apply_of_eq_smul (e : V ≃ₗ[ℝ] V)
    {β : ℝ} {v : V} (hβ : β ≠ 0) (hv : e v = β • v) :
    e⁻¹ v = β⁻¹ • v := by
  apply e.injective
  simp only [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply,
    map_smul, hv, smul_smul, inv_mul_cancel₀ hβ, one_smul]

theorem linearEquiv_inv_pow_apply_of_eq_smul (e : V ≃ₗ[ℝ] V)
    {β : ℝ} {v : V} (hβ : β ≠ 0) (hv : e v = β • v) (n : ℕ) :
    (e⁻¹ ^ n) v = (β ^ n)⁻¹ • v := by
  simpa only [inv_pow] using linearEquiv_pow_apply_of_eq_smul e⁻¹
    (linearEquiv_inv_apply_of_eq_smul e hβ hv) n

end Eigenline

section Series

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasSum_inverse_eigenline (e : V ≃ₗ[ℝ] V)
    {β α : ℝ} {v : V} (hβ : β ≠ 0) (hv : e v = β • v)
    (u : ℕ → ℝ)
    (hs : HasSum (fun n : ℕ => u (n + 1) / β ^ (n + 1)) α) :
    HasSum (fun n : ℕ => u (n + 1) • (e⁻¹ ^ (n + 1)) v) (α • v) := by
  apply HasSum.congr_fun (hs.smul_const v)
  intro n
  rw [linearEquiv_inv_pow_apply_of_eq_smul e hβ hv, smul_smul, div_eq_mul_inv]

end Series

/-- Lemma in the literal beta-eigenline notation, with its actual scalar
convergence premise displayed. No part of the integer-prefix proof is repeated.
The scalar convergence is supplied separately from coefficient growth.
-/
theorem beta_bilateral_identity_of_hasSum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hM : M.det ≠ 0)
    (P S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hPS : P + S = LinearMap.id)
    (u : ℕ → ℤ) (v : ι → ℤ) {β α : ℝ} (hβ : β ≠ 0)
    (hv : integerMatrixEquiv M hM (P (intVectorCast v)) =
      β • P (intVectorCast v))
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α)
    (m : ℕ) :
    torusClass ((integerMatrixEquiv M hM ^ m) (α • P (intVectorCast v))) =
      torusClass ((∑' j : ℕ,
        ((u (m + j + 1) : ℝ) / β ^ (j + 1)) • P (intVectorCast v)) -
        (∑ j ∈ Finset.range m, (u (m - j) : ℝ) •
          (integerMatrixEquiv M hM ^ j) (S (intVectorCast v)))) := by
  have hx := hasSum_inverse_eigenline (integerMatrixEquiv M hM) hβ hv
    (fun n => (u n : ℝ)) hs
  have h := integerMatrix_bilateral_mod_one_of_hasSum M hM P S hPS u v hx m
  simpa only [linearEquiv_inv_pow_apply_of_eq_smul (integerMatrixEquiv M hM) hβ hv,
    smul_smul, div_eq_mul_inv] using h

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.linearEquiv_inv_pow_apply_of_eq_smul
#print axioms LambertDigits.Pisot.Geometry.hasSum_inverse_eigenline
#print axioms LambertDigits.Pisot.Geometry.beta_bilateral_identity_of_hasSum
end
end Torus_000

section Torus_001

/-!
# The companion matrix and the actual torus power orbit

The matrix has superdiagonal ones and the negative polynomial coefficients in
its last row. Its action on the torus uses integer scalar multiplication, so it
is defined without assuming unimodularity. The polynomial root identity proves
the power-vector equation, and scalar semiconjugacy proves the orbit formula.

In degree one the single row is the last row; no argument requires degree two.
This identifies the canonical point alpha times w(beta). The separate trace
vector and spectral projection construction of the paper is not assumed here.
-/

noncomputable section

open scoped Matrix

namespace LambertDigits.Pisot.Geometry

/-- The integer companion matrix, with ones on the superdiagonal. -/
def companionMatrix (p : Polynomial ℤ) :
    Matrix (Fin p.natDegree) (Fin p.natDegree) ℤ :=
  fun i j =>
    if h : i.val + 1 < p.natDegree then
      if j = ⟨i.val + 1, h⟩ then 1 else 0
    else -p.coeff j.val

/-- For the integral minimal polynomial of a nonzero real algebraic integer,
the constant coefficient is nonzero. This uses irreducibility over `ℤ`, not
the field-only minimal-polynomial lemma with the same conclusion. -/
theorem integer_minpoly_coeff_zero_ne_zero {β : ℝ}
    (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) :
    (minpoly ℤ β).coeff 0 ≠ 0 := by
  intro hzero
  have hdiv : (Polynomial.X : Polynomial ℤ) ∣ minpoly ℤ β :=
    Polynomial.X_dvd_iff.mpr hzero
  have hrev : minpoly ℤ β ∣ (Polynomial.X : Polynomial ℤ) :=
    (Polynomial.irreducible_X : Irreducible (Polynomial.X : Polynomial ℤ)).dvd_symm
      (minpoly.irreducible hβ) hdiv
  have heq : minpoly ℤ β = Polynomial.X :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hβ) Polynomial.monic_X
      (associated_of_dvd_dvd hrev hdiv)
  have hroot := minpoly.aeval ℤ β
  rw [heq, Polynomial.aeval_X] at hroot
  exact hβ0 hroot

/-- The superdiagonal rows kill every coordinate except the first; the last
row then kills that coordinate when the constant coefficient is nonzero.
This argument is over `ℤ` itself and also covers degree one. -/
theorem companionMatrix_kernel_eq_zero (p : Polynomial ℤ)
    (hq : 0 < p.natDegree) (hc : p.coeff 0 ≠ 0)
    {x : Fin p.natDegree → ℤ} (hx : companionMatrix p *ᵥ x = 0) :
    x = 0 := by
  have hpos : ∀ j : Fin p.natDegree, 0 < j.val → x j = 0 := by
    intro j hj
    have hjq := j.isLt
    let i : Fin p.natDegree := ⟨j.val - 1, by omega⟩
    have hi : i.val + 1 < p.natDegree := by
      dsimp [i]
      omega
    have hij : (⟨i.val + 1, hi⟩ : Fin p.natDegree) = j := by
      apply Fin.ext
      dsimp [i]
      omega
    have hrow := congrFun hx i
    change (∑ k : Fin p.natDegree, companionMatrix p i k * x k) = 0 at hrow
    simpa [companionMatrix, hi, hij, ite_mul] using hrow
  let first : Fin p.natDegree := ⟨0, hq⟩
  have hfirst : x first = 0 := by
    let last : Fin p.natDegree := ⟨p.natDegree - 1, by omega⟩
    have hlast : ¬last.val + 1 < p.natDegree := by
      dsimp [last]
      omega
    have hrow := congrFun hx last
    change (∑ j : Fin p.natDegree, companionMatrix p last j * x j) = 0 at hrow
    simp only [companionMatrix, dif_neg hlast] at hrow
    rw [Finset.sum_eq_single first] at hrow
    · exact (mul_eq_zero.mp hrow).resolve_left (by
        simpa [first] using (neg_ne_zero.mpr hc))
    · intro j _ hne
      have hj : 0 < j.val := by
        by_contra h
        apply hne
        apply Fin.ext
        dsimp [first]
        omega
      rw [hpos j hj, mul_zero]
    · simp
  funext j
  change x j = 0
  by_cases hj : j.val = 0
  · have heq : j = first := Fin.ext hj
    simpa only [heq] using hfirst
  · exact hpos j (Nat.pos_of_ne_zero hj)

/-- Nonzero constant coefficient makes this integer companion matrix
nonsingular. `exists_mulVec_eq_zero_iff` applies directly over `ℤ`. -/
theorem companionMatrix_det_ne_zero (p : Polynomial ℤ)
    (hq : 0 < p.natDegree) (hc : p.coeff 0 ≠ 0) :
    (companionMatrix p).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hx (companionMatrix_kernel_eq_zero p hq hc hAx)

/-- The concrete minimal-polynomial matrix is nonsingular for every nonzero
real algebraic integer. No Pisot-unit or determinant-one premise is used. -/
theorem minpoly_companionMatrix_det_ne_zero {β : ℝ}
    (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) :
    (companionMatrix (minpoly ℤ β)).det ≠ 0 :=
  companionMatrix_det_ne_zero (minpoly ℤ β) (minpoly.natDegree_pos hβ)
    (integer_minpoly_coeff_zero_ne_zero hβ hβ0)

theorem pisot_companionMatrix_det_ne_zero {β : ℝ} (hβ : IsPisot β) :
    (companionMatrix (minpoly ℤ β)).det ≠ 0 :=
  minpoly_companionMatrix_det_ne_zero hβ.2.1 (lt_trans zero_lt_one hβ.1).ne'

/-- The power vector with coordinates 1, z,..., z^(q-1).
-/
def powerVector {R : Type*} [Monoid R] (q : ℕ) (z : R) : Fin q → R :=
  fun i => z ^ i.val

theorem powerVector_ne_zero {R : Type*} [MonoidWithZero R] [Nontrivial R]
    {q : ℕ} (hq : 0 < q) (z : R) : powerVector q z ≠ 0 := by
  intro hzero
  have hfirst := congrFun hzero ⟨0, hq⟩
  simpa [powerVector] using hfirst

private theorem sum_coeff_mul_pow_eq_neg {R : Type*} [CommRing R]
    (p : Polynomial ℤ) (hp : p.Monic) (z : R)
    (hz : Polynomial.aeval z p = 0) :
    (∑ j : Fin p.natDegree, (p.coeff j.val : R) * z ^ j.val) =
      -z ^ p.natDegree := by
  have hsum := hz
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
    hp.coeff_natDegree] at hsum
  simp only [one_smul, zsmul_eq_mul] at hsum
  calc
    (∑ j : Fin p.natDegree, (p.coeff j.val : R) * z ^ j.val) =
        ∑ j ∈ Finset.range p.natDegree, (p.coeff j : R) * z ^ j :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ => (p.coeff j : R) * z ^ j) p.natDegree
    _ = -z ^ p.natDegree := eq_neg_of_add_eq_zero_left hsum

/-- Every root of a monic integer polynomial satisfies the companion
power-vector equation. The same theorem applies over the real or complex field. -/
theorem companionMatrix_mulVec_powerVector {R : Type*} [CommRing R]
    (p : Polynomial ℤ) (hp : p.Monic) (z : R)
    (hz : Polynomial.aeval z p = 0) :
    (companionMatrix p).map (Int.castRingHom R) *ᵥ powerVector p.natDegree z =
      z • powerVector p.natDegree z := by
  funext i
  change (∑ j : Fin p.natDegree,
      ((companionMatrix p i j : ℤ) : R) * z ^ j.val) = z * z ^ i.val
  by_cases hi : i.val + 1 < p.natDegree
  · simp [companionMatrix, hi, apply_ite, ite_mul, pow_succ']
  · have hiq : i.val + 1 = p.natDegree := by
      have hilt := i.isLt
      omega
    simp only [companionMatrix, dif_neg hi, Int.cast_neg, neg_mul,
      Finset.sum_neg_distrib]
    rw [sum_coeff_mul_pow_eq_neg p hp z hz, neg_neg, ← pow_succ', hiq]

/-- Coordinatewise quotient by the integer lattice. -/
def torusQuotient {q : ℕ} (x : Fin q → ℝ) : UnitAddTorus (Fin q) :=
  fun i => (x i : UnitAddCircle)

/-- An integer matrix acts on the torus by an additive endomorphism. -/
def integerTorusEndomorphism {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ) :
    UnitAddTorus (Fin q) →+ UnitAddTorus (Fin q) where
  toFun := fun x i => ∑ j, A i j • x j
  map_zero' := by
    funext i
    simp
  map_add' := by
    intro x y
    funext i
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem integerTorusEndomorphism_continuous {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) :
    Continuous (integerTorusEndomorphism A :
      UnitAddTorus (Fin q) → UnitAddTorus (Fin q)) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum Finset.univ
    (fun j _ => (continuous_apply j).zsmul (A i j))

/-- The real matrix action descends to the stated integer torus action. -/
theorem integerTorusEndomorphism_torusQuotient {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (x : Fin q → ℝ) :
    integerTorusEndomorphism A (torusQuotient x) =
      torusQuotient (A.map (Int.castRingHom ℝ) *ᵥ x) := by
  funext i
  change (∑ j : Fin q, A i j • (x j : UnitAddCircle)) =
    ((∑ j : Fin q, (A i j : ℝ) * x j : ℝ) : UnitAddCircle)
  calc
    (∑ j : Fin q, A i j • (x j : UnitAddCircle)) =
        ∑ j : Fin q, ((A i j • x j : ℝ) : UnitAddCircle) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (AddCircle.coe_zsmul (p := (1 : ℝ)) (n := A i j) (x := x j)).symm
    _ = ((∑ j : Fin q, A i j • x j : ℝ) : UnitAddCircle) := by
      exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
        (fun j : Fin q => A i j • x j) Finset.univ).symm
    _ = ((∑ j : Fin q, (A i j : ℝ) * x j : ℝ) : UnitAddCircle) := by
      simp only [zsmul_eq_mul]

/-- The exact torus power orbit for a real root of any monic integer polynomial. -/
theorem companionOrbit_of_monic (p : Polynomial ℤ) (hp : p.Monic)
    (β : ℝ) (hroot : Polynomial.aeval β p = 0) (α : ℝ) (m : ℕ) :
    (fun x : UnitAddTorus (Fin p.natDegree) =>
      integerTorusEndomorphism (companionMatrix p) x)^[m]
      (fun i : Fin p.natDegree => ((β ^ i.val * α : ℝ) : UnitAddCircle)) =
    (fun i : Fin p.natDegree =>
      ((β ^ (m + i.val) * α : ℝ) : UnitAddCircle)) := by
  let v : Fin p.natDegree → ℝ := powerVector p.natDegree β
  let F : ℝ → UnitAddTorus (Fin p.natDegree) := fun a => torusQuotient (a • v)
  let T : UnitAddTorus (Fin p.natDegree) → UnitAddTorus (Fin p.natDegree) :=
    fun x => integerTorusEndomorphism (companionMatrix p) x
  have heig : (companionMatrix p).map (Int.castRingHom ℝ) *ᵥ v = β • v := by
    exact companionMatrix_mulVec_powerVector p hp β hroot
  have hsemi : Function.Semiconj F (fun a : ℝ => β * a) T := by
    intro a
    change torusQuotient ((β * a) • v) =
      integerTorusEndomorphism (companionMatrix p) (torusQuotient (a • v))
    rw [integerTorusEndomorphism_torusQuotient, Matrix.mulVec_smul,
      heig, smul_smul]
    rw [mul_comm β a]
  have hiter := (hsemi.iterate_right m) α
  rw [mul_left_iterate_apply] at hiter
  have hstart :
      (fun i : Fin p.natDegree => ((β ^ i.val * α : ℝ) : UnitAddCircle)) = F α := by
    funext i
    change ((β ^ i.val * α : ℝ) : UnitAddCircle) =
      ((α * β ^ i.val : ℝ) : UnitAddCircle)
    exact congrArg (fun x : ℝ => (x : UnitAddCircle)) (mul_comm _ _)
  have hend : F (β ^ m * α) =
      (fun i : Fin p.natDegree =>
        ((β ^ (m + i.val) * α : ℝ) : UnitAddCircle)) := by
    funext i
    change (((β ^ m * α) * β ^ i.val : ℝ) : UnitAddCircle) =
      ((β ^ (m + i.val) * α : ℝ) : UnitAddCircle)
    apply congrArg (fun x : ℝ => (x : UnitAddCircle))
    rw [pow_add]
    ring
  rw [hstart]
  exact hiter.symm.trans hend

theorem pisotDegree_pos_of_isIntegral {β : ℝ} (hβ : IsIntegral ℤ β) :
    0 < pisotDegree β := by
  exact minpoly.natDegree_pos hβ

/-- The paper's consecutive-power torus vector is the companion torus orbit.
Algebraic integrality is the only required hypothesis for this identification. -/
theorem CompanionOrbit {β : ℝ}
    (hβ : IsIntegral ℤ β) (α : ℝ) (m : ℕ) :
    (fun x : UnitAddTorus (Fin (pisotDegree β)) =>
      integerTorusEndomorphism
        (companionMatrix (minpoly ℤ β)) x)^[m]
      (fun i : Fin (pisotDegree β) =>
        ((β ^ i.val * α : ℝ) : UnitAddCircle)) =
    (fun i : Fin (pisotDegree β) =>
      ((β ^ (m + i.val) * α : ℝ) : UnitAddCircle)) := by
  exact companionOrbit_of_monic (minpoly ℤ β) (minpoly.monic hβ)
    β (minpoly.aeval ℤ β) α m

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.companionMatrix_mulVec_powerVector
#print axioms LambertDigits.Pisot.Geometry.minpoly_companionMatrix_det_ne_zero
#print axioms LambertDigits.Pisot.Geometry.integerTorusEndomorphism_torusQuotient
#print axioms LambertDigits.Pisot.Geometry.CompanionOrbit
end
end Torus_001

section Torus_002

/-!
# Distinct integer frequencies for the companion action

The real pairing with the power vector has no nonzero integer kernel.
This follows from Mathlib's rational linear independence of powers and
the exact comparison of integer and rational minimal polynomials.
The transpose companion action multiplies this pairing by the real base,
so its frequency orbit is injective when the base is greater than one.
-/

noncomputable section

open scoped Matrix

namespace LambertDigits.Pisot.Geometry

/-- Pairing of an integer frequency with the real power vector. -/
def integerPowerPairing (β : ℝ) (q : ℕ) (j : Fin q → ℤ) : ℝ :=
  ∑ i, (j i : ℝ) * β ^ i.val

/-- The degree used by the integer companion matrix is the rational degree. -/
theorem pisotDegree_eq_rat_minpoly {β : ℝ} (hβ : IsIntegral ℤ β) :
    pisotDegree β = (minpoly ℚ β).natDegree := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ]
  exact ((minpoly.monic hβ).natDegree_map (algebraMap ℤ ℚ)).symm

/-- The integer character pairing cannot vanish at a nonzero frequency. -/
theorem integerPowerPairing_eq_zero_iff {β : ℝ}
    (hβ : IsIntegral ℤ β) (j : Fin (pisotDegree β) → ℤ) :
    integerPowerPairing β (pisotDegree β) j = 0 ↔ j = 0 := by
  have hlin : LinearIndependent ℚ
      (fun i : Fin (pisotDegree β) => β ^ i.val) := by
    rw [pisotDegree_eq_rat_minpoly hβ]
    exact linearIndependent_pow β
  constructor
  · intro h
    have hs : ∑ i : Fin (pisotDegree β), (j i : ℚ) • β ^ i.val = 0 := by
      simpa only [integerPowerPairing, Algebra.smul_def, map_intCast] using h
    have hz := (Fintype.linearIndependent_iff.mp hlin) (fun i => (j i : ℚ)) hs
    funext i
    exact Int.cast_eq_zero.mp (hz i)
  · rintro rfl
    simp [integerPowerPairing]

/-- The dual companion action multiplies the real pairing by the base. -/
theorem integerPowerPairing_companionTranspose {β : ℝ}
    (hβ : IsIntegral ℤ β) (j : Fin (pisotDegree β) → ℤ) :
    integerPowerPairing β (pisotDegree β)
        ((companionMatrix (minpoly ℤ β))ᵀ *ᵥ j) =
      β * integerPowerPairing β (pisotDegree β) j := by
  dsimp only [pisotDegree] at j ⊢
  let A := companionMatrix (minpoly ℤ β)
  let Aℝ := A.map (Int.castRingHom ℝ)
  let jℝ : Fin (minpoly ℤ β).natDegree → ℝ := fun i => (j i : ℝ)
  let w := powerVector (minpoly ℤ β).natDegree β
  have hcast : (fun i => ((Aᵀ *ᵥ j) i : ℝ)) = Aℝᵀ *ᵥ jℝ := by
    funext i
    exact RingHom.map_mulVec (Int.castRingHom ℝ) Aᵀ j i
  have heig : Aℝ *ᵥ w = β • w :=
    companionMatrix_mulVec_powerVector (minpoly ℤ β) (minpoly.monic hβ)
      β (minpoly.aeval ℤ β)
  change (fun i => ((Aᵀ *ᵥ j) i : ℝ)) ⬝ᵥ w = β * (jℝ ⬝ᵥ w)
  rw [hcast]
  calc
    (Aℝᵀ *ᵥ jℝ) ⬝ᵥ w = w ⬝ᵥ (Aℝᵀ *ᵥ jℝ) := dotProduct_comm _ _
    _ = jℝ ⬝ᵥ (Aℝ *ᵥ w) := Matrix.dotProduct_transpose_mulVec Aℝ w jℝ
    _ = jℝ ⬝ᵥ (β • w) := congrArg (fun z => jℝ ⬝ᵥ z) heig
    _ = β * (jℝ ⬝ᵥ w) := by rw [dotProduct_smul, smul_eq_mul]

/-- The exact pairing along every forward iterate of the frequency. -/
theorem integerPowerPairing_companionTranspose_pow {β : ℝ}
    (hβ : IsIntegral ℤ β) (j : Fin (pisotDegree β) → ℤ) (n : ℕ) :
    integerPowerPairing β (pisotDegree β)
        (((companionMatrix (minpoly ℤ β))ᵀ) ^ n *ᵥ j) =
      β ^ n * integerPowerPairing β (pisotDegree β) j := by
  dsimp only [pisotDegree] at j ⊢
  let A := (companionMatrix (minpoly ℤ β))ᵀ
  change integerPowerPairing β (minpoly ℤ β).natDegree (A ^ n *ᵥ j) = _
  induction n with
  | zero => rw [pow_zero, Matrix.one_mulVec, pow_zero, one_mul]
  | succ n ih =>
    calc
      integerPowerPairing β (minpoly ℤ β).natDegree (A ^ (n + 1) *ᵥ j) =
          integerPowerPairing β (minpoly ℤ β).natDegree (A *ᵥ (A ^ n *ᵥ j)) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      _ = β * integerPowerPairing β (minpoly ℤ β).natDegree (A ^ n *ᵥ j) :=
        integerPowerPairing_companionTranspose hβ _
      _ = β ^ (n + 1) * integerPowerPairing β (minpoly ℤ β).natDegree j := by
        rw [ih, pow_succ', mul_assoc]

/-- Nonzero integer frequencies have no repetitions under the transpose
companion action. Only forward powers occur; no inverse torus map is used. -/
theorem companionTranspose_frequencyOrbit_injective {β : ℝ}
    (hβ : IsPisot β) (j : Fin (pisotDegree β) → ℤ) (hj : j ≠ 0) :
    Function.Injective (fun n : ℕ =>
      (((companionMatrix (minpoly ℤ β))ᵀ) ^ n) *ᵥ j) := by
  intro m n hmn
  dsimp only at hmn
  have hp : β ^ m * integerPowerPairing β (pisotDegree β) j =
      β ^ n * integerPowerPairing β (pisotDegree β) j :=
    (integerPowerPairing_companionTranspose_pow hβ.2.1 j m).symm.trans
      ((congrArg (integerPowerPairing β (pisotDegree β)) hmn).trans
        (integerPowerPairing_companionTranspose_pow hβ.2.1 j n))
  have hpair : integerPowerPairing β (pisotDegree β) j ≠ 0 :=
    fun h => hj ((integerPowerPairing_eq_zero_iff hβ.2.1 j).mp h)
  exact (pow_right_strictMono₀ hβ.1).injective (mul_right_cancel₀ hpair hp)

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.pisotDegree_eq_rat_minpoly
#print axioms LambertDigits.Pisot.Geometry.integerPowerPairing_eq_zero_iff
#print axioms LambertDigits.Pisot.Geometry.integerPowerPairing_companionTranspose
#print axioms LambertDigits.Pisot.Geometry.integerPowerPairing_companionTranspose_pow
#print axioms LambertDigits.Pisot.Geometry.companionTranspose_frequencyOrbit_injective
end
end Torus_002

section Torus_003

/-! # Completing the backward tail of periodic bilateral coefficients

This is the completion step in "Removing prime powers" in Theorem.
A coefficient sequence is extended to all integers. Completing the backward
sum gives an exactly periodic vector sequence. The difference from the finite
backward sum is bounded by the summable norm tail of the stable kernel.

No geometric estimate is reproved, and no normality or torus statement is
postulated. Periodicity of a `tsum` follows from equality of its terms even
without a summability assumption. The error identity and bound use actual
summability of the backward series, obtained by Mathlib's comparison test.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace LambertDigits.Pisot.Geometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The bilateral sequence with both infinite tails and integer time. -/
def periodicBilateral (u : ℤ → ℝ) (a b : ℕ → V) (m : ℤ) : V :=
  (∑' j : ℕ, u (m + (j : ℤ) + 1) • a j) -
    (∑' j : ℕ, u (m - (j : ℤ)) • b j)

/-- The same expression with the backward sum stopping at `m - 1`.
Every subtraction inside `u` is integer subtraction. -/
def finiteBackwardBilateral (u : ℤ → ℝ) (a b : ℕ → V) (m : ℕ) : V :=
  (∑' j : ℕ, u ((m : ℤ) + (j : ℤ) + 1) • a j) -
    (∑ j ∈ Finset.range m, u ((m : ℤ) - (j : ℤ)) • b j)

/-- Completion preserves the integer period exactly. No convergence premise
is needed for this equality of `tsum` expressions. -/
theorem periodicBilateral_periodic
    (u : ℤ → ℝ) (a b : ℕ → V) {T : ℤ}
    (hu : Function.Periodic u T) :
    Function.Periodic (periodicBilateral u a b) T := by
  intro m
  unfold periodicBilateral
  congr 1
  · apply tsum_congr
    intro j
    rw [show m + T + (j : ℤ) + 1 = (m + (j : ℤ) + 1) + T by omega,
      hu (m + (j : ℤ) + 1)]
  · apply tsum_congr
    intro j
    rw [show m + T - (j : ℤ) = (m - (j : ℤ)) + T by omega,
      hu (m - (j : ℤ))]

private theorem summable_bounded_smul_kernel [CompleteSpace V]
    (u : ℤ → ℝ) (b : ℕ → V) {K : ℝ}
    (hK : 0 ≤ K) (hu : ∀ n : ℤ, |u n| ≤ K)
    (hb : Summable (fun j : ℕ => ‖b j‖)) (s : ℕ → ℤ) :
    Summable (fun j : ℕ => u (s j) • b j) := by
  apply (Summable.mul_left K hb).of_norm_bounded
  intro j
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hu (s j)) le_rfl (norm_nonneg (b j)) hK

/-- The completed stable tail is the exact error, including time zero.
The common forward term cancels, so its convergence is not an extra premise. -/
theorem finiteBackwardBilateral_sub_periodicBilateral [CompleteSpace V]
    (u : ℤ → ℝ) (a b : ℕ → V) {K : ℝ}
    (hK : 0 ≤ K) (hu : ∀ n : ℤ, |u n| ≤ K)
    (hb : Summable (fun j : ℕ => ‖b j‖)) (m : ℕ) :
    finiteBackwardBilateral u a b m - periodicBilateral u a b (m : ℤ) =
      ∑' j : ℕ, u (-(j : ℤ)) • b (m + j) := by
  let f : ℕ → V := fun j => u ((m : ℤ) - (j : ℤ)) • b j
  let forward : V := ∑' j : ℕ, u ((m : ℤ) + (j : ℤ) + 1) • a j
  have hf : Summable f :=
    summable_bounded_smul_kernel u b hK hu hb (fun j => (m : ℤ) - (j : ℤ))
  have hsplit := Summable.sum_add_tsum_nat_add m hf
  have htail : (∑' j : ℕ, f (j + m)) =
      ∑' j : ℕ, u (-(j : ℤ)) • b (m + j) := by
    apply tsum_congr
    intro j
    simp only [f, Nat.cast_add]
    rw [show (m : ℤ) - ((j : ℤ) + (m : ℤ)) = -(j : ℤ) by omega,
      Nat.add_comm j m]
  change forward - (∑ j ∈ Finset.range m, f j) -
    (forward - ∑' j : ℕ, f j) = _
  rw [← hsplit, htail]
  abel

/-- The error is controlled by the actual summable stable-kernel norm tail. -/
theorem finiteBackwardBilateral_error_norm_le [CompleteSpace V]
    (u : ℤ → ℝ) (a b : ℕ → V) {K : ℝ}
    (hK : 0 ≤ K) (hu : ∀ n : ℤ, |u n| ≤ K)
    (hb : Summable (fun j : ℕ => ‖b j‖)) (m : ℕ) :
    ‖finiteBackwardBilateral u a b m - periodicBilateral u a b (m : ℤ)‖ ≤
      K * ∑' j : ℕ, ‖b (m + j)‖ := by
  rw [finiteBackwardBilateral_sub_periodicBilateral u a b hK hu hb]
  have htail : Summable (fun j : ℕ => ‖b (m + j)‖) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff m).mpr hb
  apply tsum_of_norm_bounded (HasSum.mul_left K htail.hasSum)
  intro j
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hu (-(j : ℤ))) le_rfl (norm_nonneg (b (m + j))) hK

/-- Completing the backward sum changes the sequence by a vector tending
to zero. The decay is Mathlib's general tail theorem, with no new geometric
or asymptotic hypothesis. -/
theorem finiteBackwardBilateral_error_tendsto_zero [CompleteSpace V]
    (u : ℤ → ℝ) (a b : ℕ → V) {K : ℝ}
    (hK : 0 ≤ K) (hu : ∀ n : ℤ, |u n| ≤ K)
    (hb : Summable (fun j : ℕ => ‖b j‖)) :
    Tendsto
      (fun m : ℕ => finiteBackwardBilateral u a b m -
        periodicBilateral u a b (m : ℤ)) atTop (𝓝 0) := by
  have htail : Tendsto (fun m : ℕ => ∑' j : ℕ, ‖b (m + j)‖) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add (fun j : ℕ => ‖b j‖)
  have hbound : Tendsto (fun m : ℕ => K * ∑' j : ℕ, ‖b (m + j)‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using htail.const_mul K
  exact squeeze_zero_norm
    (finiteBackwardBilateral_error_norm_le u a b hK hu hb) hbound

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.periodicBilateral_periodic
#print axioms LambertDigits.Pisot.Geometry.finiteBackwardBilateral_sub_periodicBilateral
#print axioms LambertDigits.Pisot.Geometry.finiteBackwardBilateral_error_norm_le
#print axioms LambertDigits.Pisot.Geometry.finiteBackwardBilateral_error_tendsto_zero
end
end Torus_003

section Torus_004

/-!
# The actual Haar distribution and consecutive-power orbit

This does not redefine beta normality. The relation with the full greedy
definition is a separately stated Bertrand--Mathis standard-theory input.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace LambertDigits.Pisot.Geometry

/-- Ordinary Cesàro genericity against every continuous complex test function,
for the actual product Haar probability on the finite-dimensional torus. -/
def HaarGeneric {ι : Type*} [Fintype ι]
    (x : ℕ → UnitAddTorus ι) : Prop :=
  ∀ F : C(UnitAddTorus ι, ℂ),
    Tendsto (fun N => LambertDigits.Averages.jointTorusCesaro x F N) atTop
      (𝓝 (∫ w, F w ∂LambertDigits.Averages.jointTorusHaar ι))

/-- The consecutive powers occurring literally in Lemma.
These are distinct from iterates of the greedy beta map.
-/
def torusPowerOrbit (β t : ℝ) (q : ℕ) : ℕ → UnitAddTorus (Fin q) :=
  fun n i => ((β ^ (n + i.val) * t : ℝ) : UnitAddCircle)

end LambertDigits.Pisot.Geometry
end
end Torus_004

section Torus_005

/-!
# The analytic contradiction in the Pisot trace argument

An integer approximation forces one nonzero Fourier character to converge
to one, hence also forces its ordinary Cesaro means to converge to one.
The actual product Haar measure gives that character integral zero.

All Fourier and Haar facts are taken from the existing libraries; the
general joint Weyl criterion is not reproved here. The arithmetic source
of the integer approximation is a separate statement in the algebraic trace module.
-/

open Filter Finset MeasureTheory
open scoped Topology

namespace LambertDigits.Pisot.Geometry

/-- Integer perturbations tending to zero make the actual circle character
converge to one. -/
theorem tendsto_phaseChar_one_of_integer_approx
    (u : ℕ → ℝ) (z : ℕ → ℤ)
    (h : Tendsto (fun n => u n - (z n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => LambertDigits.Digits.Laws.phaseChar (u n)) atTop (𝓝 1) := by
  have hp : Tendsto
      (fun n => LambertDigits.Digits.Laws.phaseChar (u n - (z n : ℝ))) atTop (𝓝 1) := by
    have hc : Tendsto
        (fun n => LambertDigits.Digits.Laws.phaseChar (u n - (z n : ℝ))) atTop
          (𝓝 (LambertDigits.Digits.Laws.phaseChar (0 : ℝ))) :=
      (LambertDigits.Digits.Laws.continuous_phaseChar.tendsto (0 : ℝ)).comp h
    simpa only [LambertDigits.Digits.Laws.phaseChar_zero] using hc
  apply hp.congr'
  exact Eventually.of_forall fun n => by
    simpa only [sub_add_cancel] using
      (LambertDigits.Digits.Laws.phaseChar_add_intCast (u n - (z n : ℝ)) (z n)).symm

/-- An integer-frequency monomial supported on one coordinate is exactly
the corresponding circle character on that coordinate. -/
theorem mFourier_single_int
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (a : ℤ) (x : UnitAddTorus ι) :
    UnitAddTorus.mFourier (Pi.single i a) x = fourier a (x i) := by
  change (∏ j, fourier ((Pi.single i a : ι → ℤ) j) (x j)) = fourier a (x i)
  calc
    (∏ j, fourier ((Pi.single i a : ι → ℤ) j) (x j)) =
        fourier ((Pi.single i a : ι → ℤ) i) (x i) := by
      apply Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
      intro j _ hji
      simp only [Pi.single_eq_of_ne hji, fourier_zero]
    _ = fourier a (x i) := by rw [Pi.single_eq_same]

/-- Mathlib's real scalar Cesaro normalization is the ordinary complex
normalization used by the existing joint-torus library. -/
theorem tendsto_jointTorusCesaro_of_tendsto
    {ι : Type*} [Fintype ι]
    (x : ℕ → UnitAddTorus ι) (F : C(UnitAddTorus ι, ℂ)) (L : ℂ)
    (h : Tendsto (fun n => F (x n)) atTop (𝓝 L)) :
    Tendsto (fun N => LambertDigits.Averages.jointTorusCesaro x F N)
      atTop (𝓝 L) := by
  simpa only [LambertDigits.Averages.jointTorusCesaro, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]
    using h.cesaro_smul

/-- Actual Haar genericity forces every nonzero integer monomial mean to
converge to its Haar integral, which is zero. -/
theorem haarGeneric_fourier_zero
    {ι : Type*} [Fintype ι] {x : ℕ → UnitAddTorus ι}
    (hx : HaarGeneric x) (a : ι → ℤ) (ha : a ≠ 0) :
    Tendsto
      (fun N => LambertDigits.Averages.jointTorusCesaro x
        (UnitAddTorus.mFourier a) N) atTop (𝓝 0) := by
  simpa only [LambertDigits.Averages.jointTorusHaar_integral_mFourier, if_neg ha]
    using hx (UnitAddTorus.mFourier a)

/-- The existing joint Weyl criterion expressed in the common torus
genericity interface. Its density proof is reused without modification. -/
theorem haarGeneric_iff_fourier
    {ι : Type*} [Fintype ι] (x : ℕ → UnitAddTorus ι) :
    HaarGeneric x ↔
      ∀ a : ι → ℤ, a ≠ 0 →
        Tendsto
          (fun N => LambertDigits.Averages.jointTorusCesaro x
            (UnitAddTorus.mFourier a) N) atTop (𝓝 0) := by
  constructor
  · intro hx a ha
    exact haarGeneric_fourier_zero hx a ha
  · intro hx F
    exact LambertDigits.Averages.tendsto_jointCesaro_of_mFourier x hx F

/-- A nonzero integer multiple of one coordinate cannot approach integers
along a Haar-generic torus sequence. -/
theorem not_haar_generic_of_integer_approx
    {ι : Type*} [Fintype ι]
    (i : ι) (x : ℕ → UnitAddTorus ι) (u : ℕ → ℝ)
    (a : ℤ) (ha : a ≠ 0)
    (hx : ∀ n, x n i = (u n : UnitAddCircle))
    (z : ℕ → ℤ)
    (happrox : Tendsto
      (fun n => (a : ℝ) * u n - (z n : ℝ)) atTop (𝓝 0)) :
    ¬ HaarGeneric x := by
  classical
  intro hhaar
  let frequency : ι → ℤ := Pi.single i a
  have hfrequency : frequency ≠ 0 := by
    intro heq
    have hi := congrFun heq i
    exact ha (by simpa only [frequency, Pi.single_eq_same, Pi.zero_apply] using hi)
  have hzero := haarGeneric_fourier_zero hhaar frequency hfrequency
  have hphase := tendsto_phaseChar_one_of_integer_approx
    (fun n => (a : ℝ) * u n) z happrox
  have hpoint :
      (fun n => UnitAddTorus.mFourier frequency (x n)) =
      (fun n => LambertDigits.Digits.Laws.phaseChar ((a : ℝ) * u n)) := by
    funext n
    change UnitAddTorus.mFourier (Pi.single i a) (x n) = _
    rw [mFourier_single_int, hx n, LambertDigits.Digits.Laws.fourier_unit_coe]
  have honePoint : Tendsto
      (fun n => UnitAddTorus.mFourier frequency (x n)) atTop (𝓝 1) := by
    rw [hpoint]
    exact hphase
  have hone := tendsto_jointTorusCesaro_of_tendsto x
    (UnitAddTorus.mFourier frequency) 1 honePoint
  exact zero_ne_one (tendsto_nhds_unique hzero hone)

/-- The first coordinate of the paper's consecutive-power orbit already
detects the obstruction supplied by the trace approximation. -/
theorem not_haarGeneric_torusPowerOrbit_of_integer_approx
    (β t : ℝ) (q : ℕ) (hq : 0 < q)
    (a : ℤ) (ha : a ≠ 0) (z : ℕ → ℤ)
    (happrox : Tendsto
      (fun n => (a : ℝ) * t * β ^ n - (z n : ℝ)) atTop (𝓝 0)) :
    ¬ HaarGeneric (torusPowerOrbit β t q) := by
  apply not_haar_generic_of_integer_approx
    (⟨0, hq⟩ : Fin q) (torusPowerOrbit β t q) (fun n => β ^ n * t)
    a ha (by intro n; simp [torusPowerOrbit]) z
  convert happrox using 1
  funext n
  ring

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.tendsto_phaseChar_one_of_integer_approx
#print axioms LambertDigits.Pisot.Geometry.mFourier_single_int
#print axioms LambertDigits.Pisot.Geometry.tendsto_jointTorusCesaro_of_tendsto
#print axioms LambertDigits.Pisot.Geometry.haarGeneric_fourier_zero
#print axioms LambertDigits.Pisot.Geometry.haarGeneric_iff_fourier
#print axioms LambertDigits.Pisot.Geometry.not_haar_generic_of_integer_approx
#print axioms LambertDigits.Pisot.Geometry.not_haarGeneric_torusPowerOrbit_of_integer_approx
end Torus_005

section Torus_006

/-! # The algebraic trace obstruction in the paper's Theorem

The simple real field `ℚ(β)` is the actual intermediate field generated by
`β`. Clearing a denominator makes the powers have integral traces. The
trace formula splits off the distinguished real embedding; all other
embeddings contract by the literal Pisot condition in `LambertDigits.Pisot.Geometry.Definitions`.

The final nonmembership theorem is obtained from these concrete algebraic
facts and the analytic Fourier contradiction in the analytic trace module. No trace,
integer-approximation or nonmembership assumption is introduced.
-/

noncomputable section

open Filter Finset MeasureTheory
open scoped Topology

namespace LambertDigits.Pisot.Geometry

/-- The actual simple intermediate field generated by the real base. -/
abbrev PisotField (β : ℝ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ({β} : Set ℝ)

/-- The distinguished generator, viewed as an element of the simple field. -/
def pisotGenerator (β : ℝ) : PisotField β :=
  IntermediateField.AdjoinSimple.gen ℚ β

/-- The distinguished embedding of the real simple field into `ℂ`. -/
def pisotRealEmbedding (β : ℝ) : PisotField β →ₐ[ℚ] ℂ :=
  (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp (IntermediateField.val (PisotField β))

@[simp] theorem pisotGenerator_coe (β : ℝ) :
    (pisotGenerator β : ℝ) = β := rfl

@[simp] theorem pisotRealEmbedding_apply (β : ℝ) (x : PisotField β) :
    pisotRealEmbedding β x = ((x : ℝ) : ℂ) := rfl

@[simp] theorem pisotRealEmbedding_generator (β : ℝ) :
    pisotRealEmbedding β (pisotGenerator β) = (β : ℂ) := rfl

/-- A Pisot generator gives a finite extension of `ℚ`. -/
theorem pisotField_finiteDimensional {β : ℝ} (hβ : IsPisot β) :
    FiniteDimensional ℚ (PisotField β) :=
  IntermediateField.adjoin.finiteDimensional
    (show IsIntegral ℚ β from hβ.2.1.tower_top)

/-- The generator remains integral when viewed inside its simple field. -/
theorem isIntegral_pisotGenerator {β : ℝ} (hβ : IsPisot β) :
    IsIntegral ℤ (pisotGenerator β) := by
  apply (isIntegral_algebraMap_iff (R := ℤ) (A := PisotField β) (B := ℝ)).mp
  change IsIntegral ℤ β
  exact hβ.2.1

/-- Passing to the simple-field subtype does not change the integer
minimal polynomial. -/
theorem minpoly_pisotGenerator (β : ℝ) :
    minpoly ℤ (pisotGenerator β) = minpoly ℤ β := by
  exact (minpoly.algebraMap_eq (A := ℤ) (B := PisotField β) (B' := ℝ)
    (algebraMap (PisotField β) ℝ).injective (pisotGenerator β)).symm

/-- A complex embedding of the simple field is determined by the generator,
so every nondistinguished embedding has a contracting generator image. -/
theorem pisot_embedding_strict_contraction
    {β : ℝ} (hβ : IsPisot β)
    (σ : PisotField β →ₐ[ℚ] ℂ)
    (hσ : σ ≠ pisotRealEmbedding β) :
    ‖σ (pisotGenerator β)‖ < 1 := by
  apply hβ.2.2 (σ (pisotGenerator β))
  · have hroot := minpoly.aeval_algHom ℤ (σ.restrictScalars ℤ) (pisotGenerator β)
    change Polynomial.aeval (σ (pisotGenerator β))
      (minpoly ℤ (pisotGenerator β)) = 0 at hroot
    rw [minpoly_pisotGenerator] at hroot
    exact hroot
  · intro heq
    apply hσ
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro y hy
    have hy' : y = β := Set.mem_singleton_iff.mp hy
    subst y
    change σ (pisotGenerator β) = pisotRealEmbedding β (pisotGenerator β)
    simpa only [pisotRealEmbedding_generator] using heq

/-- Clearing an algebraic element's denominator yields a nonzero integer
multiple integral over `ℤ`. The sign of the multiple is irrelevant for
the nonzero Fourier character used below. -/
theorem exists_nonzero_integral_int_mul
    {K : Type*} [Field K] [Algebra ℚ K]
    {x : K} (hx : IsAlgebraic ℚ x) :
    ∃ a : ℤ, a ≠ 0 ∧ IsIntegral ℤ ((a : K) * x) := by
  have hxZ : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr hx
  obtain ⟨a, ha, haint⟩ := hxZ.exists_integral_multiple
  refine ⟨a, ha, ?_⟩
  simpa only [zsmul_eq_mul] using haint

/-- Products of integral elements have integer rational traces. -/
theorem trace_powers_are_integers
    {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {u b : K} (hu : IsIntegral ℤ u) (hb : IsIntegral ℤ b) :
    ∃ z : ℕ → ℤ,
      ∀ n, Algebra.trace ℚ K (u * b ^ n) = (z n : ℚ) := by
  have hn : ∀ n : ℕ, ∃ z : ℤ,
      Algebra.trace ℚ K (u * b ^ n) = (z : ℚ) := by
    intro n
    have htrace : IsIntegral ℤ (Algebra.trace ℚ K (u * b ^ n)) :=
      Algebra.isIntegral_trace (L := ℚ) (hu.mul (hb.pow n))
    obtain ⟨z, hz⟩ :=
      IsIntegrallyClosed.algebraMap_eq_of_integral (R := ℤ) (K := ℚ) htrace
    exact ⟨z, by simpa using hz.symm⟩
  exact ⟨fun n => Classical.choose (hn n), fun n => Classical.choose_spec (hn n)⟩

open scoped Classical in
/-- The trace formula, with one distinguished embedding separated from
the finite sum of the remaining embeddings. -/
theorem trace_powers_split
    {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [Algebra.IsSeparable ℚ K]
    (σ₀ : K →ₐ[ℚ] ℂ) (u b : K) (n : ℕ) :
    σ₀ u * (σ₀ b) ^ n
      + ∑ σ ∈ Finset.univ.erase σ₀, σ u * (σ b) ^ n
      = (Algebra.trace ℚ K (u * b ^ n) : ℂ) := by
  classical
  calc
    σ₀ u * (σ₀ b) ^ n
        + ∑ σ ∈ Finset.univ.erase σ₀, σ u * (σ b) ^ n
        = ∑ σ : K →ₐ[ℚ] ℂ, σ u * (σ b) ^ n :=
      Finset.add_sum_erase Finset.univ
        (fun σ : K →ₐ[ℚ] ℂ => σ u * (σ b) ^ n) (Finset.mem_univ σ₀)
    _ = ∑ σ : K →ₐ[ℚ] ℂ, σ (u * b ^ n) := by
      apply Finset.sum_congr rfl
      intro σ _
      simp only [map_mul, map_pow]
    _ = (Algebra.trace ℚ K (u * b ^ n) : ℂ) := by
      simpa using
        (trace_eq_sum_embeddings (K := ℚ) (L := K) (E := ℂ) (x := u * b ^ n)).symm

/-- A finite sum of constant multiples of contracting geometric powers
converges to zero. -/
theorem finset_geometric_sum_tendsto_zero
    {ι : Type*} (s : Finset ι) (c ρ : ι → ℂ)
    (hρ : ∀ i ∈ s, ‖ρ i‖ < 1) :
    Tendsto (fun n : ℕ => ∑ i ∈ s, c i * ρ i ^ n) atTop (𝓝 0) := by
  have h : ∀ i ∈ s,
      Tendsto (fun n : ℕ => c i * ρ i ^ n) atTop (𝓝 (0 : ℂ)) := by
    intro i hi
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hρ i hi)).const_mul (c i)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum s h

/-- Membership in the Pisot field yields precisely the integer approximation
used by the trace argument in Theorem.
-/
theorem pisot_integer_approximation_of_mem_adjoin
    {β α : ℝ} (hβ : IsPisot β)
    (hα : α ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ)) :
    ∃ a : ℤ, a ≠ 0 ∧ ∃ z : ℕ → ℤ,
      Tendsto (fun n : ℕ => (a : ℝ) * α * β ^ n - (z n : ℝ))
        atTop (𝓝 0) := by
  classical
  letI : FiniteDimensional ℚ (PisotField β) := pisotField_finiteDimensional hβ
  let αK : PisotField β := ⟨α, hα⟩
  obtain ⟨a, ha, haIntegral⟩ :=
    exists_nonzero_integral_int_mul (IsAlgebraic.of_finite ℚ αK)
  obtain ⟨z, hz⟩ := trace_powers_are_integers haIntegral (isIntegral_pisotGenerator hβ)
  let s : Finset (PisotField β →ₐ[ℚ] ℂ) :=
    Finset.univ.erase (pisotRealEmbedding β)
  let e : ℕ → ℂ := fun n =>
    ∑ σ ∈ s, σ ((a : PisotField β) * αK) * (σ (pisotGenerator β)) ^ n
  have he : Tendsto e atTop (𝓝 0) := by
    apply finset_geometric_sum_tendsto_zero s
      (fun σ => σ ((a : PisotField β) * αK)) (fun σ => σ (pisotGenerator β))
    intro σ hσ
    exact pisot_embedding_strict_contraction hβ σ (Finset.mem_erase.mp hσ).1
  have hsplit : ∀ n : ℕ,
      (a : ℂ) * (α : ℂ) * (β : ℂ) ^ n + e n = (z n : ℂ) := by
    intro n
    have ht := trace_powers_split (pisotRealEmbedding β)
      ((a : PisotField β) * αK) (pisotGenerator β) n
    rw [hz n] at ht
    simpa [e, s, αK] using ht
  have herr : Tendsto
      (fun n : ℕ => (a : ℂ) * (α : ℂ) * (β : ℂ) ^ n - (z n : ℂ))
      atTop (𝓝 0) := by
    have hfun :
        (fun n : ℕ => (a : ℂ) * (α : ℂ) * (β : ℂ) ^ n - (z n : ℂ)) =
        (fun n => -e n) := by
      funext n
      calc
        (a : ℂ) * (α : ℂ) * (β : ℂ) ^ n - (z n : ℂ)
            = (a : ℂ) * (α : ℂ) * (β : ℂ) ^ n -
              ((a : ℂ) * (α : ℂ) * (β : ℂ) ^ n + e n) := by rw [hsplit n]
        _ = -e n := by ring
    rw [hfun]
    simpa only [neg_zero] using he.neg
  refine ⟨a, ha, z, ?_⟩
  have herrReal : Tendsto
      (fun n : ℕ => (((a : ℝ) * α * β ^ n - (z n : ℝ) : ℝ) : ℂ))
      atTop (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_intCast] using herr
  have hre := (Complex.continuous_re.tendsto (0 : ℂ)).comp herrReal
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using hre

/-- The trace conclusion of Theorem: a Haar-generic consecutive-power orbit
forces the real coefficient to lie outside `ℚ(β)`.
-/
theorem not_mem_adjoin_of_powerOrbit_haar
    {β α : ℝ} (hβ : IsPisot β)
    (hhaar : HaarGeneric (torusPowerOrbit β α (pisotDegree β))) :
    α ∉ IntermediateField.adjoin ℚ ({β} : Set ℝ) := by
  intro hα
  obtain ⟨a, ha, z, hz⟩ := pisot_integer_approximation_of_mem_adjoin hβ hα
  exact not_haarGeneric_torusPowerOrbit_of_integer_approx β α (pisotDegree β)
    (minpoly.natDegree_pos hβ.2.1) a ha z hz hhaar

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.pisot_embedding_strict_contraction
#print axioms LambertDigits.Pisot.Geometry.exists_nonzero_integral_int_mul
#print axioms LambertDigits.Pisot.Geometry.trace_powers_are_integers
#print axioms LambertDigits.Pisot.Geometry.trace_powers_split
#print axioms LambertDigits.Pisot.Geometry.finset_geometric_sum_tendsto_zero
#print axioms LambertDigits.Pisot.Geometry.pisot_integer_approximation_of_mem_adjoin
#print axioms LambertDigits.Pisot.Geometry.not_mem_adjoin_of_powerOrbit_haar
end
end Torus_006

section Torus_007

/-!
# The paper's actual integer trace vector

The coordinate `i` is the integer trace of `β ^ i`. Its complex expression
separates the distinguished real embedding from all other embeddings. The
zeroth coordinate is positive because it is the field degree.

The final statements concern only the explicit finite conjugate sums and
their limits. They do not assert a global spectral projection.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace LambertDigits.Pisot.Geometry

/-- The integral traces of powers give the integer vector in the paper. -/
theorem exists_pisot_trace_vector {β : ℝ} (hβ : IsPisot β) :
    ∃ v : Fin (pisotDegree β) → ℤ, ∀ i,
      (v i : ℚ) = Algebra.trace ℚ (PisotField β) ((pisotGenerator β) ^ i.val) := by
  letI : FiniteDimensional ℚ (PisotField β) := pisotField_finiteDimensional hβ
  obtain ⟨z, hz⟩ := trace_powers_are_integers
    (u := (1 : PisotField β)) isIntegral_one (isIntegral_pisotGenerator hβ)
  refine ⟨fun i => z i.val, ?_⟩
  intro i
  simpa only [one_mul] using (hz i.val).symm

/-- A concrete integer-valued choice of the paper's trace vector. -/
def pisotTraceVector {β : ℝ} (hβ : IsPisot β) : Fin (pisotDegree β) → ℤ :=
  Classical.choose (exists_pisot_trace_vector hβ)

theorem pisotTraceVector_spec {β : ℝ} (hβ : IsPisot β)
    (i : Fin (pisotDegree β)) :
    (pisotTraceVector hβ i : ℚ) =
      Algebra.trace ℚ (PisotField β) ((pisotGenerator β) ^ i.val) :=
  Classical.choose_spec (exists_pisot_trace_vector hβ) i

/-- The finite set of every embedding except the distinguished real one. -/
def pisotOtherEmbeddings {β : ℝ} (hβ : IsPisot β) :
    Finset (PisotField β →ₐ[ℚ] ℂ) := by
  classical
  letI : FiniteDimensional ℚ (PisotField β) := pisotField_finiteDimensional hβ
  exact Finset.univ.erase (pisotRealEmbedding β)

theorem mem_pisotOtherEmbeddings {β : ℝ} (hβ : IsPisot β)
    (σ : PisotField β →ₐ[ℚ] ℂ) :
    σ ∈ pisotOtherEmbeddings hβ ↔ σ ≠ pisotRealEmbedding β := by
  classical
  simp [pisotOtherEmbeddings]

/-- The exact conjugate-sum identity for every coordinate of the integer
trace vector. -/
theorem pisotTraceVector_complex {β : ℝ} (hβ : IsPisot β)
    (i : Fin (pisotDegree β)) :
    (pisotTraceVector hβ i : ℂ) = (β : ℂ) ^ i.val +
      ∑ σ ∈ pisotOtherEmbeddings hβ, (σ (pisotGenerator β)) ^ i.val := by
  classical
  letI : FiniteDimensional ℚ (PisotField β) := pisotField_finiteDimensional hβ
  have ht := trace_powers_split (pisotRealEmbedding β)
    (1 : PisotField β) (pisotGenerator β) i.val
  have htrace :
      Algebra.trace ℚ (PisotField β) (1 * (pisotGenerator β) ^ i.val) =
        (pisotTraceVector hβ i : ℚ) := by
    simpa only [one_mul] using (pisotTraceVector_spec hβ i).symm
  rw [htrace] at ht
  simpa [pisotOtherEmbeddings] using ht.symm

/-- The zeroth trace is the field degree; no comparison between that degree
and the integer minimal-polynomial degree is needed here. -/
theorem pisotTraceVector_first_eq_finrank {β : ℝ} (hβ : IsPisot β) :
    (pisotTraceVector hβ ⟨0, pisotDegree_pos_of_isIntegral hβ.2.1⟩ : ℚ) =
      (Module.finrank ℚ (PisotField β) : ℚ) := by
  letI : FiniteDimensional ℚ (PisotField β) := pisotField_finiteDimensional hβ
  rw [pisotTraceVector_spec]
  simpa only [pow_zero, map_one, nsmul_eq_mul, mul_one] using
    (Algebra.trace_algebraMap (R := ℚ) (S := PisotField β) (1 : ℚ))

theorem pisotTraceVector_first_pos {β : ℝ} (hβ : IsPisot β) :
    0 < pisotTraceVector hβ ⟨0, pisotDegree_pos_of_isIntegral hβ.2.1⟩ := by
  letI : FiniteDimensional ℚ (PisotField β) := pisotField_finiteDimensional hβ
  have hdim : 0 < Module.finrank ℚ (PisotField β) := Module.finrank_pos
  have hq : (0 : ℚ) <
      (pisotTraceVector hβ ⟨0, pisotDegree_pos_of_isIntegral hβ.2.1⟩ : ℚ) := by
    rw [pisotTraceVector_first_eq_finrank]
    exact_mod_cast hdim
  exact_mod_cast hq

theorem pisotTraceVector_ne_zero {β : ℝ} (hβ : IsPisot β) :
    pisotTraceVector hβ ≠ 0 := by
  intro hzero
  have hfirst := congrFun hzero ⟨0, pisotDegree_pos_of_isIntegral hβ.2.1⟩
  exact (ne_of_gt (pisotTraceVector_first_pos hβ))
    (by simpa only [Pi.zero_apply] using hfirst)

/-- The concrete real conjugate sums, with coordinate `i` at time `m`
equal to the real part of the sum of conjugate powers `m + i`. -/
def pisotStableSums {β : ℝ} (hβ : IsPisot β) (m : ℕ) :
    Fin (pisotDegree β) → ℝ := fun i =>
  (∑ σ ∈ pisotOtherEmbeddings hβ,
    (σ (pisotGenerator β)) ^ (m + i.val)).re

/-- At time zero the explicit remainder is exactly the difference between
the real trace vector and the distinguished power vector. -/
theorem pisotTraceVector_real_decomposition {β : ℝ} (hβ : IsPisot β)
    (i : Fin (pisotDegree β)) :
    (pisotTraceVector hβ i : ℝ) = β ^ i.val + pisotStableSums hβ 0 i := by
  have hc : ((pisotTraceVector hβ i : ℝ) : ℂ) =
      ((β ^ i.val : ℝ) : ℂ) +
        ∑ σ ∈ pisotOtherEmbeddings hβ, (σ (pisotGenerator β)) ^ i.val := by
    simpa only [Complex.ofReal_intCast, Complex.ofReal_pow] using
      pisotTraceVector_complex hβ i
  have hr := congrArg Complex.re hc
  simpa only [Complex.ofReal_re, Complex.add_re, pisotStableSums,
    Nat.zero_add] using hr

/-- Each coordinate is a finite sum of summable geometric sequences,
followed by the continuous real-part map. -/
theorem pisotStableSums_coordinate_summable {β : ℝ} (hβ : IsPisot β)
    (i : Fin (pisotDegree β)) :
    Summable (fun m => pisotStableSums hβ m i) := by
  have hc : Summable (fun m : ℕ => ∑ σ ∈ pisotOtherEmbeddings hβ,
      (σ (pisotGenerator β)) ^ (m + i.val)) := by
    apply summable_sum
    intro σ hσ
    have hg := summable_geometric_of_norm_lt_one
      (pisot_embedding_strict_contraction hβ σ
        ((mem_pisotOtherEmbeddings hβ σ).mp hσ))
    simpa only [pow_add, mul_comm] using
      (Summable.mul_left ((σ (pisotGenerator β)) ^ i.val) hg)
  simpa only [pisotStableSums] using (Complex.hasSum_re hc.hasSum).summable

theorem pisotStableSums_summable {β : ℝ} (hβ : IsPisot β) :
    Summable (pisotStableSums hβ) :=
  Pi.summable.mpr (pisotStableSums_coordinate_summable hβ)

/-- Absolute summability in the actual finite-dimensional real norm.
This is the stable-kernel hypothesis needed by periodic tail completion. -/
theorem pisotStableSums_norm_summable {β : ℝ} (hβ : IsPisot β) :
    Summable (fun m => ‖pisotStableSums hβ m‖) :=
  (pisotStableSums_summable hβ).norm

/-- Each fixed coordinate of the finite conjugate sums tends to zero. -/
theorem pisotStableSums_coordinate_tendsto_zero {β : ℝ} (hβ : IsPisot β)
    (i : Fin (pisotDegree β)) :
    Tendsto (fun m => pisotStableSums hβ m i) atTop (𝓝 0) :=
  (pisotStableSums_coordinate_summable hβ i).tendsto_atTop_zero

/-- The entire finite-dimensional sequence of explicit conjugate sums
converges to the zero vector. -/
theorem pisotStableSums_tendsto_zero {β : ℝ} (hβ : IsPisot β) :
    Tendsto (pisotStableSums hβ) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [Pi.zero_apply] using pisotStableSums_coordinate_tendsto_zero hβ i

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.pisotTraceVector_complex
#print axioms LambertDigits.Pisot.Geometry.pisotTraceVector_first_eq_finrank
#print axioms LambertDigits.Pisot.Geometry.pisotTraceVector_ne_zero
#print axioms LambertDigits.Pisot.Geometry.pisotTraceVector_real_decomposition
#print axioms LambertDigits.Pisot.Geometry.pisotStableSums_norm_summable
#print axioms LambertDigits.Pisot.Geometry.pisotStableSums_tendsto_zero
end
end Torus_007
