import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Torsion
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! # Linear independence of the Feldman power basis

Source: Cijsouw--Waldschmidt, Linear forms and simultaneous approximations,
Compositio Math. 34 (1977), Lemma, p.181. The step cited there about
translations is carried out here with Hasse derivatives and Vandermonde.
-/

noncomputable section

open scoped BigOperators IsDomain
open Polynomial

namespace LambertDigits.Transcendence.LinearForms

variable {F : Type*} [Field F] [CharZero F]

theorem translate_top_coefficients_injective {R : ℕ}
    (P : F[X]) (hP : P ≠ 0) (hR : R ≤ P.natDegree + 1)
    (x : Fin R → F) (hx : Function.Injective x) (c : Fin R → F)
    (htop : ∀ k : Fin R,
      (∑ r : Fin R, c r • taylor (x r) P).coeff
        (P.natDegree - (k : ℕ)) = 0) :
    ∀ r, c r = 0 := by
  classical
  let H : Fin R → F[X] := fun k => hasseDeriv (P.natDegree - (k : ℕ)) P
  have hk_le (k : Fin R) : (k : ℕ) ≤ P.natDegree := by
    have hk := k.isLt
    omega
  have hHdeg (k : Fin R) : (H k).natDegree = (k : ℕ) := by
    dsimp [H]
    rw [natDegree_hasseDeriv]
    have hk := hk_le k
    omega
  have hHne (k : Fin R) : H k ≠ 0 := by
    have hchoose :
        ((P.natDegree.choose (P.natDegree - (k : ℕ)) : ℕ) : F) ≠ 0 := by
      exact_mod_cast (Nat.choose_ne_zero (Nat.sub_le P.natDegree (k : ℕ)))
    have hc : (H k).coeff (k : ℕ) ≠ 0 := by
      dsimp [H]
      rw [hasseDeriv_coeff,
        show (k : ℕ) + (P.natDegree - (k : ℕ)) = P.natDegree by
          have hk := hk_le k
          omega,
        coeff_natDegree]
      exact mul_ne_zero hchoose (leadingCoeff_ne_zero.mpr hP)
    intro hzero
    exact hc (by simp [hzero])
  let Hmonic : Fin R → F[X] := fun k => H k * C (((H k).leadingCoeff)⁻¹)
  have hmonic (k : Fin R) : (Hmonic k).Monic := by
    exact monic_mul_leadingCoeff_inv (hHne k)
  have hmonic_deg (k : Fin R) : (Hmonic k).natDegree = (k : ℕ) := by
    dsimp [Hmonic]
    rw [natDegree_mul_leadingCoeff_inv (H k) (hHne k)]
    exact hHdeg k
  have hdet : (Matrix.of (fun r k => (Hmonic k).eval (x r))).det ≠ 0 := by
    rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      x Hmonic hmonic_deg hmonic]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hmoment (k : Fin R) : ∑ r : Fin R, c r * (H k).eval (x r) = 0 := by
    simpa only [finsetSum_coeff, coeff_smul, smul_eq_mul, taylor_coeff, H]
      using htop k
  have hc : c = (0 : Fin R → F) := by
    apply Matrix.eq_zero_of_vecMul_eq_zero hdet
    funext k
    change (∑ r : Fin R, c r * (Hmonic k).eval (x r)) = 0
    simp only [Hmonic, eval_mul, eval_C, ← mul_assoc]
    rw [← Finset.sum_mul, hmoment k, zero_mul]
  intro r
  exact congrFun hc r

theorem translated_powers_coefficients_eq_zero {R : ℕ}
    (P : F[X]) (hP : P ≠ 0) (hR : R ≤ P.natDegree)
    (x : Fin R → F) (hx : Function.Injective x) (L : ℕ) :
    ∀ c : Fin L → Fin R → F,
      (∑ l : Fin L, ∑ r : Fin R,
        c l r • taylor (x r) (P ^ ((l : ℕ) + 1))) = 0 →
      ∀ l r, c l r = 0 := by
  classical
  induction L with
  | zero =>
      intro c hsum l
      exact Fin.elim0 l
  | succ L ih =>
      intro c hsum
      have hsplit :
          (∑ l : Fin L, ∑ r : Fin R,
            c l.castSucc r • taylor (x r) (P ^ ((l : ℕ) + 1))) +
          (∑ r : Fin R,
            c (Fin.last L) r • taylor (x r) (P ^ (L + 1))) = 0 := by
        simpa only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
          using hsum
      have hRtop : R ≤ (P ^ (L + 1)).natDegree + 1 := by
        rw [natDegree_pow, Nat.add_mul, one_mul]
        omega
      have hlast : ∀ r, c (Fin.last L) r = 0 := by
        apply translate_top_coefficients_injective
          (P ^ (L + 1)) (pow_ne_zero _ hP) hRtop x hx
        intro k
        have hlow :
            (∑ l : Fin L, ∑ r : Fin R,
              c l.castSucc r • taylor (x r) (P ^ ((l : ℕ) + 1))).coeff
                ((P ^ (L + 1)).natDegree - (k : ℕ)) = 0 := by
          simp only [finsetSum_coeff]
          apply Finset.sum_eq_zero
          intro l _
          apply Finset.sum_eq_zero
          intro r _
          have hldeg :
              (taylor (x r) (P ^ ((l : ℕ) + 1))).natDegree <
                (P ^ (L + 1)).natDegree - (k : ℕ) := by
            calc
              (taylor (x r) (P ^ ((l : ℕ) + 1))).natDegree =
                  ((l : ℕ) + 1) * P.natDegree := by
                    simp only [natDegree_taylor, natDegree_pow]
              _ ≤ L * P.natDegree :=
                Nat.mul_le_mul_right _ (Nat.succ_le_of_lt l.isLt)
              _ < (P ^ (L + 1)).natDegree - (k : ℕ) := by
                rw [natDegree_pow, Nat.add_mul, one_mul]
                have hk : (k : ℕ) < P.natDegree := lt_of_lt_of_le k.isLt hR
                omega
          rw [coeff_smul, coeff_eq_zero_of_natDegree_lt hldeg, smul_zero]
        have hcoeff := congrArg
          (fun Q : F[X] => Q.coeff ((P ^ (L + 1)).natDegree - (k : ℕ))) hsplit
        simpa only [coeff_add, coeff_zero, hlow, zero_add] using hcoeff
      have hlast_sum :
          (∑ r : Fin R,
            c (Fin.last L) r • taylor (x r) (P ^ (L + 1))) = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        rw [hlast r, zero_smul]
      have hsmall :
          (∑ l : Fin L, ∑ r : Fin R,
            c l.castSucc r • taylor (x r) (P ^ ((l : ℕ) + 1))) = 0 := by
        simpa only [hlast_sum, add_zero] using hsplit
      have hsmall_coeff := ih (fun l r => c l.castSucc r) hsmall
      intro l r
      by_cases hl : (l : ℕ) = L
      · have heq : l = Fin.last L := Fin.ext hl
        rw [heq]
        exact hlast r
      · have hl' : (l : ℕ) < L := by
          have hlt := l.isLt
          omega
        let j : Fin L := ⟨l, hl'⟩
        have heq : j.castSucc = l := Fin.ext rfl
        rw [← heq]
        exact hsmall_coeff j r

theorem linearIndependent_translated_powers {R L : ℕ}
    (P : F[X]) (hP : P ≠ 0) (hR : R ≤ P.natDegree)
    (x : Fin R → F) (hx : Function.Injective x) :
    LinearIndependent F (fun i : Fin R × Fin L =>
      (taylor (x i.1) P) ^ ((i.2 : ℕ) + 1)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hsum i
  have hsum' :
      (∑ l : Fin L, ∑ r : Fin R,
        c (r, l) • taylor (x r) (P ^ ((l : ℕ) + 1))) = 0 := by
    rw [Finset.sum_comm]
    simpa only [Fintype.sum_prod_type, taylor_pow] using hsum
  exact translated_powers_coefficients_eq_zero P hP hR x hx L
    (fun l r => c (r, l)) hsum' i.2 i.1

def feldmanDelta (F : Type*) [Field F] (R : ℕ) : F[X] :=
  taylor (1 : F) (ascPochhammer F R) * C ((R.factorial : F)⁻¹)

private theorem ascPochhammer_eval_product (R : ℕ) (z : F) :
    (ascPochhammer F R).eval z = ∏ m ∈ Finset.range R, (z + (m : F)) := by
  induction R with
  | zero => simp
  | succ R ih =>
      rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

theorem feldmanDelta_eval (R : ℕ) (z : F) :
    (feldmanDelta F R).eval z =
      (∏ m ∈ Finset.range R, (z + (m : F) + 1)) / (R.factorial : F) := by
  simp [feldmanDelta, taylor_eval, ascPochhammer_eval_product, div_eq_mul_inv,
    add_assoc, add_left_comm, add_comm]

@[simp]
theorem feldmanDelta_eval_zero (R : ℕ) : (feldmanDelta F R).eval 0 = 1 := by
  have hfac : (R.factorial : F) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero R
  simp [feldmanDelta, taylor_eval, ascPochhammer_eval_one, hfac]

theorem feldmanDelta_ne_zero (R : ℕ) : feldmanDelta F R ≠ 0 := by
  intro h
  have heval := feldmanDelta_eval_zero (F := F) R
  simpa only [h, eval_zero, zero_ne_one] using heval

@[simp]
theorem feldmanDelta_natDegree (R : ℕ) : (feldmanDelta F R).natDegree = R := by
  have hfac : (R.factorial : F) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero R
  rw [feldmanDelta, natDegree_mul_C (inv_ne_zero hfac), natDegree_taylor,
    ascPochhammer_natDegree]

theorem feldmanBasis_linearIndependent_of_le {k R L : ℕ} (hR : R ≤ k) :
    LinearIndependent F (fun i : Fin R × Fin L =>
      ((feldmanDelta F k).comp (X + C ((i.1 : ℕ) : F))) ^ ((i.2 : ℕ) + 1)) := by
  have hx : Function.Injective (fun r : Fin R => ((r : ℕ) : F)) := by
    intro i j hij
    apply Fin.ext
    change ((i : ℕ) : F) = ((j : ℕ) : F) at hij
    exact_mod_cast hij
  have hdegree : R ≤ (feldmanDelta F k).natDegree := by simpa using hR
  simpa only [taylor_apply] using
    (linearIndependent_translated_powers (L := L) (feldmanDelta F k)
      (feldmanDelta_ne_zero k) hdegree (fun r : Fin R => ((r : ℕ) : F)) hx)

theorem feldmanBasis_linearIndependent (R L : ℕ) :
    LinearIndependent F (fun i : Fin R × Fin L =>
      ((feldmanDelta F R).comp (X + C ((i.1 : ℕ) : F))) ^ ((i.2 : ℕ) + 1)) :=
  feldmanBasis_linearIndependent_of_le (le_refl R)

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.translate_top_coefficients_injective
#print axioms LambertDigits.Transcendence.LinearForms.translated_powers_coefficients_eq_zero
#print axioms LambertDigits.Transcendence.LinearForms.linearIndependent_translated_powers
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_eval
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_eval_zero
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_ne_zero
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_natDegree
#print axioms LambertDigits.Transcendence.LinearForms.feldmanBasis_linearIndependent_of_le
#print axioms LambertDigits.Transcendence.LinearForms.feldmanBasis_linearIndependent
