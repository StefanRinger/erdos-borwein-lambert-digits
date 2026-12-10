import LambertDigits.Rates.Parry.Minorization
import LambertDigits.Probability.Foundations
import Mathlib.Algebra.BigOperators.Fin

/-! # Gibbs bounds for literal finite interval kernels

For a branch kernel with entries zero or `length j / (β * length i)`,
the actual path weight telescopes. The positive uniform constant is a
finite minimum of the initial density times the smallest interval length.
-/
noncomputable section
open Finset Matrix
open scoped Classical
namespace LambertDigits.Rates.Parry
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal stationary weight of a path with `n` transitions. -/
def matrixPathWeight (P : Matrix ι ι ℝ) (π : ι → ℝ) (n : ℕ)
    (x : Fin (n+1) → ι) : ℝ :=
  π (x 0) * ∏ i : Fin n, P (x i.castSucc) (x i.succ)

theorem matrixPathWeight_nonneg {P : Matrix ι ι ℝ} {π : ι → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hπ : ∀ i, 0 ≤ π i)
    (n : ℕ) (x : Fin (n+1) → ι) : 0 ≤ matrixPathWeight P π n x :=
  mul_nonneg (hπ _) (prod_nonneg (fun _ _=>hP _ _))

/-- Consecutive positive interval lengths cancel exactly. -/
theorem product_length_ratios {n : ℕ} (f : Fin (n+1) → ℝ)
    (hf : ∀ i, 0 < f i) {β : ℝ} (hβ : 0 < β) :
    (∏ i : Fin n, f i.succ / (β * f i.castSucc)) =
      f (Fin.last n) / (β^n * f 0) := by
  rw [prod_div_distrib,prod_mul_distrib]
  simp only [prod_const,card_univ,Fintype.card_fin]
  have hfirst : (∏ i : Fin n, f i.castSucc) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _=>(hf i.castSucc).ne')
  have he : f 0 * (∏ i : Fin n, f i.succ) =
      (∏ i : Fin n, f i.castSucc) * f (Fin.last n) :=
    (Fin.prod_univ_succ f).symm.trans (Fin.prod_univ_castSucc f)
  apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero n hβ.ne') hfirst)
    (mul_ne_zero (pow_ne_zero n hβ.ne') (hf 0).ne')).mpr
  calc
    _ = β^n * (f 0 * (∏ i : Fin n, f i.succ)) := by ring
    _ = β^n * ((∏ i : Fin n, f i.castSucc) * f (Fin.last n)) := by rw [he]
    _ = _ := by ring

/-- Every positive literal path in an interval kernel has its exact
telescoping weight. -/
theorem matrixPathWeight_eq_lengths {P : Matrix ι ι ℝ} {π length : ι → ℝ}
    {β : ℝ} (hβ : 0 < β) (hL : ∀ i, 0 < length i)
    (hbranch : ∀ i j, P i j=0 ∨ P i j=length j/(β*length i))
    (n : ℕ) (x : Fin (n+1) → ι) (hx : 0 < matrixPathWeight P π n x) :
    matrixPathWeight P π n x =
      (π (x 0)/length (x 0))*length (x (Fin.last n))/β^n := by
  have hprod : (∏ i : Fin n, P (x i.castSucc) (x i.succ)) ≠ 0 :=
    (mul_ne_zero_iff.mp (ne_of_gt hx)).2
  have hedge (i : Fin n) : P (x i.castSucc) (x i.succ) =
      length (x i.succ)/(β*length (x i.castSucc)) :=
    (hbranch _ _).resolve_left (prod_ne_zero_iff.mp hprod i (mem_univ i))
  unfold matrixPathWeight
  simp_rw [hedge]
  rw [product_length_ratios (fun i=>length (x i)) (fun i=>hL (x i)) hβ]
  field_simp
  <;> ring

variable [Nonempty ι]

/-- A literal positive Gibbs coefficient for the finite interval kernel. -/
def pathGibbsCoefficient (π length : ι → ℝ) : ℝ :=
  stationaryMinimum (fun i=>π i/length i) * stationaryMinimum length

theorem pathGibbsCoefficient_pos {π length : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hL : ∀ i, 0 < length i) :
    0 < pathGibbsCoefficient π length :=
  mul_pos (stationaryMinimum_pos (fun i=>div_pos (hπ i) (hL i)))
    (stationaryMinimum_pos hL)

/-- Finite-kernel Gibbs step: every positive actual
path has weight at least the fixed coefficient times `β^(-n)`. -/
theorem matrixPathWeight_gibbs {P : Matrix ι ι ℝ} {π length : ι → ℝ}
    {β : ℝ} (hβ : 0 < β) (hπ : ∀ i, 0 < π i) (hL : ∀ i, 0 < length i)
    (hbranch : ∀ i j, P i j=0 ∨ P i j=length j/(β*length i))
    (n : ℕ) (x : Fin (n+1) → ι) (hx : 0 < matrixPathWeight P π n x) :
    pathGibbsCoefficient π length / β^n ≤ matrixPathWeight P π n x := by
  rw [matrixPathWeight_eq_lengths hβ hL hbranch n x hx]
  apply div_le_div_of_nonneg_right _ (pow_pos hβ n).le
  exact mul_le_mul (stationaryMinimum_le (fun i=>π i/length i) (x 0))
    (stationaryMinimum_le length (x (Fin.last n)))
    (stationaryMinimum_pos hL).le (div_pos (hπ _) (hL _)).le

/-- The same Gibbs bound survives every finite deterministic observation
of paths, so it applies to digit words whenever their actual mass is positive. -/
theorem observed_path_gibbs {P : Matrix ι ι ℝ} {π length : ι → ℝ}
    {β : ℝ} (hβ : 0 < β) (hP : ∀ i j, 0 ≤ P i j)
    (hπ : ∀ i, 0 < π i) (hL : ∀ i, 0 < length i)
    (hbranch : ∀ i j, P i j=0 ∨ P i j=length j/(β*length i))
    (n : ℕ) {α : Type*} (f : (Fin (n+1) → ι) → α) (w : α)
    (hw : 0 < LambertDigits.Probability.imageWeight (matrixPathWeight P π n) f w) :
    pathGibbsCoefficient π length / β^n ≤
      LambertDigits.Probability.imageWeight (matrixPathWeight P π n) f w := by
  classical
  have hnn (x : Fin (n+1) → ι) :
      0 ≤ if f x=w then matrixPathWeight P π n x else 0 := by
    split_ifs
    · exact matrixPathWeight_nonneg hP (fun i=>(hπ i).le) n x
    · exact le_rfl
  simp only [LambertDigits.Probability.imageWeight] at hw ⊢
  obtain ⟨x,hx,hpos⟩ := (sum_pos_iff_of_nonneg (fun x (_ : x∈(univ : Finset (Fin (n+1) → ι)))=>hnn x)).mp hw
  have he : f x=w := by by_contra he; simp [he] at hpos
  have hp : 0 < matrixPathWeight P π n x := by simpa [he] using hpos
  apply (matrixPathWeight_gibbs hβ hπ hL hbranch n x hp).trans
  have hs := single_le_sum (fun y _=>hnn y) hx
  simpa only [LambertDigits.Probability.imageWeight,if_pos he] using hs

#print axioms matrixPathWeight_gibbs
#print axioms observed_path_gibbs
end LambertDigits.Rates.Parry
