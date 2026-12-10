import LambertDigits.Rates.Pisot.DigitProjection
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Exact coordinate widths from the Pisot conjugates

The radius is the maximum modulus of the actual nondistinguished
conjugates. The bounds retain the explicit constant in 
`lem:itinerary-digits`.
-/

noncomputable section
open Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry
open scoped Classical NNReal

namespace LambertDigits.Pisot.Rates

def conjugateRadius {β : ℝ} (hβ : IsPisot β) : ℝ :=
  ((pisotOtherEmbeddings hβ).sup (fun σ => ‖σ (pisotGenerator β)‖₊) : ℝ≥0)

theorem conjugateRadius_nonneg {β : ℝ} (hβ : IsPisot β) :
    0 ≤ conjugateRadius hβ := NNReal.coe_nonneg _

theorem conjugateRadius_lt_one {β : ℝ} (hβ : IsPisot β) :
    conjugateRadius hβ < 1 := by
  have hh : (pisotOtherEmbeddings hβ).sup
      (fun σ => ‖σ (pisotGenerator β)‖₊) < (1 : ℝ≥0) := by
    apply (Finset.sup_lt_iff (by norm_num : (0 : ℝ≥0)<1)).mpr
    intro σ hσ
    exact_mod_cast pisot_embedding_strict_contraction hβ σ
      ((mem_pisotOtherEmbeddings hβ σ).mp hσ)
  exact_mod_cast hh

theorem norm_conjugate_le_radius {β : ℝ} (hβ : IsPisot β)
    (σ : PisotField β →ₐ[ℚ] ℂ) (hσ : σ∈pisotOtherEmbeddings hβ) :
    ‖σ (pisotGenerator β)‖ ≤ conjugateRadius hβ := by
  exact_mod_cast (Finset.le_sup (f := fun τ => ‖τ (pisotGenerator β)‖₊) hσ : ‖σ (pisotGenerator β)‖₊ ≤
    (pisotOtherEmbeddings hβ).sup (fun τ => ‖τ (pisotGenerator β)‖₊))

theorem pisotOtherEmbeddings_card_le {β : ℝ} (hβ : IsPisot β) :
    (pisotOtherEmbeddings hβ).card ≤ pisotDegree β-1 := by
  letI : FiniteDimensional ℚ (PisotField β) := pisotField_finiteDimensional hβ
  have hrank : Module.finrank ℚ (PisotField β)=pisotDegree β := by
    exact (IntermediateField.adjoin.finrank
      (show IsIntegral ℚ β from hβ.2.1.tower_top)).trans
        (pisotDegree_eq_rat_minpoly hβ.2.1).symm
  have hc : Fintype.card (PisotField β →ₐ[ℚ] ℂ) ≤ pisotDegree β := by
    simpa only [Nat.card_eq_fintype_card,hrank] using
      card_algHom_le_finrank ℚ (PisotField β) ℂ
  simpa only [pisotOtherEmbeddings,Finset.card_erase_of_mem (mem_univ _),card_univ]
    using Nat.sub_le_sub_right hc 1

theorem pisotStableSums_coordinate_le {β : ℝ} (hβ : IsPisot β)
    (n : ℕ) (i : Fin (pisotDegree β)) :
    |pisotStableSums hβ n i| ≤
      (pisotDegree β-1 : ℕ) * conjugateRadius hβ^(n+i.val) := by
  calc
    _ ≤ ‖∑ σ∈pisotOtherEmbeddings hβ,
        σ (pisotGenerator β)^(n+i.val)‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ σ∈pisotOtherEmbeddings hβ,
        ‖σ (pisotGenerator β)^(n+i.val)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ∈pisotOtherEmbeddings hβ,
        conjugateRadius hβ^(n+i.val) := by
      apply sum_le_sum
      intro σ hσ
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_conjugate_le_radius hβ σ hσ) _
    _ = ((pisotOtherEmbeddings hβ).card : ℝ)*conjugateRadius hβ^(n+i.val) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast pisotOtherEmbeddings_card_le hβ)
      (pow_nonneg (conjugateRadius_nonneg hβ) _)

theorem greedyStablePast_iterate_coordinate_le {β x : ℝ} (hβ : IsPisot β)
    (hx : x∈Set.Icc (0:ℝ) 1) (n k : ℕ) (i : Fin (pisotDegree β)) :
    |((pisotRealEquiv hβ^k) (greedyStablePast hβ x n)) i| ≤
      (pisotDegree β-1 : ℕ)*β*conjugateRadius hβ^(k+i.val)/(1-conjugateRadius hβ) := by
  have hb : 0≤β := (zero_lt_one.trans hβ.1).le
  have hρ := conjugateRadius_nonneg hβ
  have hρ1 := conjugateRadius_lt_one hβ
  have hdigit (j : ℕ) : |(greedyDigit β x (n-j-1) : ℝ)| ≤ β := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (by exact_mod_cast greedyDigit_le_floor hb hx (n-j-1) :
      (greedyDigit β x (n-j-1):ℝ) ≤ (⌊β⌋₊:ℝ)).trans (Nat.floor_le hb)
  have hid : ((pisotRealEquiv hβ^k) (greedyStablePast hβ x n)) i =
      -∑ j∈range n, (greedyDigit β x (n-j-1) : ℝ)*pisotStableSums hβ (k+j) i := by
    simp only [greedyStablePast,map_neg,map_sum,map_smul,pisotRealEquiv_stable,
      Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hid,abs_neg]
  calc
    _ ≤ ∑ j∈range n, |(greedyDigit β x (n-j-1):ℝ)*pisotStableSums hβ (k+j) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈range n,
        ((pisotDegree β-1 : ℕ)*β*conjugateRadius hβ^(k+i.val))*conjugateRadius hβ^j := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      calc
        _ ≤ β*((pisotDegree β-1:ℕ)*conjugateRadius hβ^(k+j+i.val)) :=
          mul_le_mul (hdigit j) (pisotStableSums_coordinate_le hβ (k+j) i)
            (abs_nonneg _) hb
        _ = _ := by rw [show k+j+i.val=(k+i.val)+j by omega,pow_add]; ring
    _ = ((pisotDegree β-1 : ℕ)*β*conjugateRadius hβ^(k+i.val))*
        ∑ j∈range n, conjugateRadius hβ^j := by rw [mul_sum]
    _ ≤ ((pisotDegree β-1 : ℕ)*β*conjugateRadius hβ^(k+i.val))*
        ∑' j : ℕ, conjugateRadius hβ^j := by
      apply mul_le_mul_of_nonneg_left
      · exact (summable_geometric_of_lt_one hρ hρ1).sum_le_tsum _
          (fun j _ => pow_nonneg hρ j)
      · positivity
    _ = _ := by rw [tsum_geometric_of_lt_one hρ hρ1]; ring

#print axioms conjugateRadius_nonneg
#print axioms conjugateRadius_lt_one
#print axioms norm_conjugate_le_radius
#print axioms pisotOtherEmbeddings_card_le
#print axioms pisotStableSums_coordinate_le
#print axioms greedyStablePast_iterate_coordinate_le

end LambertDigits.Pisot.Rates
