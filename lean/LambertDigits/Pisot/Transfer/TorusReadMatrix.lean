import LambertDigits.Pisot.Transfer.AdditiveAffineAtoms

/-!
# The actual signed read matrix of the bilateral point

The finite Fubini identity is proved on the unchanged colored field.
An undivided positive candidate then has exactly the coefficient β⁻ʲv
in its own row; the stable part vanishes.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

def bilateralReadKernel {q : ℕ} (β : ℝ) (v : Fin q → ℝ)
    (stable : ℕ → Fin q → ℝ) (j : ℤ) : Fin q → ℝ :=
  if 0 < j then betaPivotWeight β j.toNat • v else -(stable (-j).toNat)

theorem bilateralReadKernel_nat_pos {q : ℕ} (β : ℝ) (v : Fin q → ℝ)
    (stable : ℕ → Fin q → ℝ) {j : ℕ} (hj : 0 < j) :
    bilateralReadKernel β v stable (j : ℤ) = betaPivotWeight β j • v := by
  simp only [bilateralReadKernel, Int.natCast_pos.mpr hj, if_true, Int.toNat_natCast]

theorem bilateralReadKernel_neg_nat {q : ℕ} (β : ℝ) (v : Fin q → ℝ)
    (stable : ℕ → Fin q → ℝ) (j : ℕ) :
    bilateralReadKernel β v stable (-(j : ℤ)) = -(stable j) := by
  have hj : ¬ (0 : ℤ) < -(j : ℤ) := by omega
  simp only [bilateralReadKernel, hj, if_false, neg_neg, Int.toNat_natCast]

def torusReadMatrix {I D : Type} {q : ℕ}
    (J : Finset ℤ) (read : D → ℤ → I) (kernel : ℤ → Fin q → ℝ)
    (d : D) (i : I) : Fin q → ℝ :=
  ∑ j ∈ J, if read d j = i then kernel j else 0

theorem torusReadMatrix_sum {I D : Type} [Fintype I] {q : ℕ}
    (J : Finset ℤ) (read : D → ℤ → I) (kernel : ℤ → Fin q → ℝ)
    (a : I → ℝ) (d : D) :
    (∑ j ∈ J, a (read d j) • kernel j) =
      ∑ i, a i • torusReadMatrix J read kernel d i := by
  unfold torusReadMatrix
  simp_rw [Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  symm
  rw [sum_eq_single (read d j)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · intro hn
    exact (hn (mem_univ _)).elim

theorem color_read_point_eq_affine {I B D : Type} [Fintype I] [Fintype B] {q : ℕ}
    (J : Finset ℤ) (read : D → ℤ → I) (kernel : ℤ → Fin q → ℝ)
    (rest : D → ℤ → ℝ) (value : B → ℝ) (z : I × B → ℕ) (d : D) :
    (∑ j ∈ J, (rest d j + ∑ b, value b * (z (read d j, b) : ℝ)) • kernel j) =
      colorAffinePoint (fun d => ∑ j ∈ J, rest d j • kernel j)
        (torusReadMatrix J read kernel) value z d := by
  simp_rw [add_smul]
  rw [sum_add_distrib, torusReadMatrix_sum J read kernel
    (fun i => ∑ b, value b * (z (i, b) : ℝ)) d]
  unfold colorAffinePoint
  congr 1
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  exact Finset.sum_smul

/-- This is the exact sparse read matrix obtained from signed unsharedness,
including the possible contracting reads at zero and negative positions. -/
theorem torusReadMatrix_unshared {I D : Type} [DecidableEq D] {q : ℕ}
    (J : Finset ℤ) (read : D → ℤ → I) (kernel : ℤ → Fin q → ℝ)
    (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (hread : ∀ d j, (d, j) ∈ P → read d (j : ℤ) = offset (d, j))
    (hmem : ∀ d j, (d, j) ∈ P → (j : ℤ) ∈ J)
    (hunshared : ∀ d' j, (d', j) ∈ P → ∀ d u, u ∈ J →
      read d u = offset (d', j) → d' = d ∧ (j : ℤ) = u)
    (d d' : D) (j : ℕ) (hj : (d', j) ∈ P) :
    torusReadMatrix J read kernel d (offset (d', j)) =
      if d' = d then kernel (j : ℤ) else 0 := by
  unfold torusReadMatrix
  by_cases hd : d' = d
  · subst d'
    rw [if_pos rfl, sum_eq_single (j : ℤ)]
    · exact if_pos (hread d j hj)
    · intro u hu hne
      apply if_neg
      intro heq
      exact hne ((hunshared d j hj d u hu heq).2.symm)
    · intro hnot
      exact (hnot (hmem d j hj)).elim
  · rw [if_neg hd]
    apply sum_eq_zero
    intro u hu
    apply if_neg
    intro heq
    exact hd (hunshared d' j hj d u hu heq).1

theorem bilateralReadMatrix_unshared {I D : Type} [DecidableEq D] {q : ℕ}
    (β : ℝ) (v : Fin q → ℝ) (stable : ℕ → Fin q → ℝ)
    (J : Finset ℤ) (read : D → ℤ → I) (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (hread : ∀ d j, (d, j) ∈ P → read d (j : ℤ) = offset (d, j))
    (hmem : ∀ d j, (d, j) ∈ P → (j : ℤ) ∈ J)
    (hpos : ∀ d j, (d, j) ∈ P → 0 < j)
    (hunshared : ∀ d' j, (d', j) ∈ P → ∀ d u, u ∈ J →
      read d u = offset (d', j) → d' = d ∧ (j : ℤ) = u)
    (d d' : D) (j : ℕ) (hj : (d', j) ∈ P) :
    torusReadMatrix J read (bilateralReadKernel β v stable) d (offset (d', j)) =
      if d' = d then betaPivotWeight β j • v else 0 := by
  rw [torusReadMatrix_unshared J read (bilateralReadKernel β v stable) P offset
    hread hmem hunshared d d' j hj,
    bilateralReadKernel_nat_pos β v stable (hpos d' j hj)]

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.color_read_point_eq_affine
#print axioms LambertDigits.Pisot.Transfer.bilateralReadMatrix_unshared
