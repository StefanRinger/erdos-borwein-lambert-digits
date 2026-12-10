import LambertDigits.Additive.NonlinearCoupling
import LambertDigits.Arithmetic.Model.ClassesExceptions

/-! # Both true initial class exclusions on the nonlinear offset set

The finite class argument is copied from `LambertDigits.Arithmetic.Model.ClassesExceptions`, replacing
only the original candidate set by the actual nonlinear offsets.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive.Nonlinear
open PaperParameter
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), both actual
initial exclusions retain their unchanged uniform original class weights. -/
def classFailureMass (alpha Y : ℝ) : ℝ :=
  ∑a : Fin (Q Y),(Q Y : ℝ)⁻¹*(if ¬initialGood alpha Y a then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
exceptional-class mass is nonnegative at every scale. -/
theorem classFailureMassNonneg (alpha Y : ℝ) : 0≤classFailureMass alpha Y := by
  apply sum_nonneg
  intro a ha
  exact mul_nonneg (by positivity) (by split_ifs <;> norm_num)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the finite
class union pays saturation and the true small-part Omega cap once each. -/
theorem classFailureMassLeSaturationAndCap (alpha Y : ℝ) :
    classFailureMass alpha Y≤
      residueAverage (Q Y) (fun a => if saturationFailure alpha Y a then (1 : ℝ) else 0)+
      residueAverage (Q Y) (fun a => if ∃t∈offsets alpha Y,
        (w Y : ℝ)<(OmegaIn {p : ℕ | p≤P Y} (Nat.gcd (Q Y) (a+t)) : ℝ)
        then (1 : ℝ) else 0) := by
  have hOmega (a t : ℕ) : ArithmeticFunction.cardFactors (Nat.gcd (Q Y) (a+t))=
      OmegaIn {p : ℕ | p≤P Y} (Nat.gcd (Q Y) (a+t)) := by
    rw [←OmegaIn_univ_eq_cardFactors]
    exact OmegaIn_univ_gcd_eq_bounded (fun p hp hpQ => prime_dvd_Q_le_P Y hp hpQ)
  have hsite (a : Fin (Q Y)) :
      (if ¬initialGood alpha Y a then (1 : ℝ) else 0)≤
      (if saturationFailure alpha Y a.val then (1 : ℝ) else 0)+
      (if ∃t∈offsets alpha Y,(w Y : ℝ)<
        (OmegaIn {p : ℕ | p≤P Y} (Nat.gcd (Q Y) (a.val+t)) : ℝ)
        then (1 : ℝ) else 0) := by
    by_cases hs : saturationFailure alpha Y a.val
    · rw [if_pos hs]
      split_ifs <;> norm_num
    by_cases hc : ∃t∈offsets alpha Y,(w Y : ℝ)<
        (OmegaIn {p : ℕ | p≤P Y} (Nat.gcd (Q Y) (a.val+t)) : ℝ)
    · rw [if_pos hc]
      split_ifs <;> norm_num
    have hg : initialGood alpha Y a := by
      refine ⟨hs,?_⟩
      intro t ht
      have hnot : ¬(w Y : ℝ)<
          (OmegaIn {p : ℕ | p≤P Y} (Nat.gcd (Q Y) (a.val+t)) : ℝ) :=
        fun h => hc ⟨t,ht,h⟩
      have hn : OmegaIn {p : ℕ | p≤P Y} (Nat.gcd (Q Y) (a.val+t))≤w Y := by
        exact_mod_cast le_of_not_gt hnot
      simpa only [coloredSmallPart,hOmega] using hn
    simp only [hg,not_true_eq_false,ite_false,hs,hc,add_zero,le_refl]
  have hmean (f : ℕ → ℝ) :
      (∑a : Fin (Q Y),(Q Y : ℝ)⁻¹*f a.val)=residueAverage (Q Y) f := by
    simpa only [initialWeight,one_div] using PaperArray.initial_weight_residue_average Y f
  unfold classFailureMass
  calc
    _ ≤ ∑a : Fin (Q Y),(Q Y : ℝ)⁻¹*
        ((if saturationFailure alpha Y a.val then (1 : ℝ) else 0)+
        (if ∃t∈offsets alpha Y,(w Y : ℝ)<
          (OmegaIn {p : ℕ | p≤P Y} (Nat.gcd (Q Y) (a.val+t)) : ℝ)
          then (1 : ℝ) else 0)) :=
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hsite a) (by positivity))
    _ = _ := by
      simp only [mul_add,sum_add_distrib]
      rw [hmean (fun a => if saturationFailure alpha Y a then (1 : ℝ) else 0),
        hmean (fun a => if ∃t∈offsets alpha Y,(w Y : ℝ)<
          (OmegaIn {p : ℕ | p≤P Y} (Nat.gcd (Q Y) (a+t)) : ℝ)
          then (1 : ℝ) else 0)]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
class exclusions satisfy the existing finite moment bound for the new T. -/
theorem classFailureMassFiniteBound (alpha Y : ℝ) (hlambda : 0<scale Y)
    {z : ℝ} (hz1 : 1<z) (hz2 : z<2) :
    classFailureMass alpha Y≤
      ((offsets alpha Y).card : ℝ)*P Y*(scale Y)^(-30 : ℝ)+
      ((offsets alpha Y).card : ℝ)*z^(-(w Y : ℝ))*
        exp ((z-1)*∑p∈(P Y).primesLE,(p : ℝ)⁻¹+momentError z) := by
  refine (classFailureMassLeSaturationAndCap alpha Y).trans (add_le_add ?_ ?_)
  · have hh := saturation_bound Y hlambda (offsets alpha Y)
    convert hh using 1
    · congr 1
      funext a
      unfold saturationFailure
      split_ifs <;> rfl
    · rfl
  · exact residueAverage_capped_union_tail_le {p : ℕ | p≤P Y}
      (Q_pos Y) hz1 hz2 (fun p _ hp => hp) (offsets alpha Y) (w Y : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
new class mass has the same explicit cubic-candidate majorant. -/
theorem classFailureMassSimpleBound (alpha Y : ℝ) (hlambda : 1≤scale Y)
    (hnu : 1≤nu Y) (hcard : ((offsets alpha Y).card : ℝ)≤(scale Y)^3) :
    classFailureMass alpha Y≤2*(scale Y)^(-15 : ℝ)+exp 3*
      ((scale Y)^3*(3/2 : ℝ)^(-(w Y : ℝ))*exp (7*nu Y)) := by
  have hlambda0 : 0<scale Y := by linarith
  have hs : ((offsets alpha Y).card : ℝ)*P Y*(scale Y)^(-30 : ℝ)≤2*(scale Y)^(-15 : ℝ) := by
    calc
      _ ≤ (scale Y)^3*(2*(scale Y)^12)*(scale Y)^(-30 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hcard (P_le_two_lambda_pow hlambda) (Nat.cast_nonneg _) (by positivity))
          (rpow_nonneg hlambda0.le _)
      _ = _ := by
        calc
          _ = 2*((scale Y)^3*(scale Y)^12*(scale Y)^(-30 : ℝ)) := by ring
          _ = _ := by
            rw [←rpow_natCast (scale Y) 3,←rpow_natCast (scale Y) 12,
              ←rpow_add hlambda0,←rpow_add hlambda0]
            norm_num
  have he : exp (((3/2 : ℝ)-1)*∑p∈(P Y).primesLE,(p : ℝ)⁻¹+momentError (3/2))≤
      exp 3*exp (7*nu Y) := by
    rw [←exp_add]
    apply exp_le_exp.mpr
    have hh := PaperArray.small_prime_reciprocal_le Y hlambda hnu
    norm_num [momentError]
    linarith
  have hc : ((offsets alpha Y).card : ℝ)*(3/2 : ℝ)^(-(w Y : ℝ))*
      exp (((3/2 : ℝ)-1)*∑p∈(P Y).primesLE,(p : ℝ)⁻¹+momentError (3/2))≤
      exp 3*((scale Y)^3*(3/2 : ℝ)^(-(w Y : ℝ))*exp (7*nu Y)) := by
    calc
      _ ≤ (scale Y)^3*(3/2 : ℝ)^(-(w Y : ℝ))*
          (exp 3*exp (7*nu Y)) := by gcongr
      _ = _ := by ring
  exact (classFailureMassFiniteBound alpha Y hlambda0 (z := (3/2 : ℝ))
    (by norm_num) (by norm_num)).trans (add_le_add hs hc)

end LambertDigits.Additive.Nonlinear

#print axioms LambertDigits.Additive.Nonlinear.classFailureMassFiniteBound
