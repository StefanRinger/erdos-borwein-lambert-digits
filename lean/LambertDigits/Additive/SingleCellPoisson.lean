import LambertDigits.Additive.PhaseCollisionKernel
import LambertDigits.Poisson.Hits.WindowRates
import LambertDigits.Poisson.Hits.KernelAdapter

/-! # The proved Poisson kernel for all single cells

Every original target cell is retained, including empty cells.  The family
contains one single-cell window per target, with exact density and overlap
one.  Its error is measured under the original initial distribution.
-/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

def singleCellWindow {J : ℕ} (a : Fin J) : Fin 1 → Fin J := fun _ => a

def singleCellWindows (J : ℕ) : Finset (Fin 1 → Fin J) :=
  univ.image singleCellWindow

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The single-cell code loses no target cells. -/
theorem singleCellWindowInjective {J : ℕ} :
    Function.Injective (singleCellWindow (J := J)) := by
  intro a b h
  exact congrFun h 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The original number of windows equals the original number of cells. -/
@[simp] theorem singleCellWindowsCard (J : ℕ) : (singleCellWindows J).card = J := by
  rw [singleCellWindows,card_image_of_injective _ singleCellWindowInjective]
  simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every original cell belongs to at most one single-cell window. -/
theorem singleCellWindowsOverlap {J : ℕ} (a : Fin J) :
    ((singleCellWindows J).filter (fun w => ∃ j, w j = a)).card ≤ 1 := by
  have hs : (singleCellWindows J).filter (fun w => ∃ j, w j = a) ⊆
      {singleCellWindow a} := by
    intro w hw
    obtain ⟨_, j, hj⟩ := mem_filter.mp hw
    apply mem_singleton.mpr
    funext l
    have hl : l = j := Subsingleton.elim _ _
    simpa only [hl,singleCellWindow] using hj
  exact (card_le_card hs).trans_eq (card_singleton _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The full single-cell family satisfies every finite S-W window condition. -/
def singleCellSchema {S : Type*} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Probability.ReadField S J k) : LambertDigits.Probability.WindowScheme F 1 1 1 where
  window := fun _ => singleCellWindows J
  distinct := by intro s w hw a b hab; exact Subsingleton.elim _ _
  density := by intro s; simp
  overlap := by intro s a; exact_mod_cast singleCellWindowsOverlap a
  singleHits := by
    intro s i z hz w hw
    exact (card_filter_le _ _).trans_eq (Fintype.card_fin 1)

/-- The averaged absolute characteristic error, before any source transfer. -/
def singleCellPoissonError {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (β theta : ℝ) : ℝ :=
  LambertDigits.Poisson.Hits.windowErrorFamily (LambertDigits.Poisson.Hits.arithToKernel F)
    (fun _ => singleCellWindows J) (fun _ _ => β) (fun _ => theta)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The error is the average of absolute errors of the actual one-cell laws. -/
theorem singleCellPoissonErrorEq {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (β theta : ℝ) :
    singleCellPoissonError F β theta =
      ∑ s, F.π s * ((∑ a : Fin J,
        ‖(∑ x, (F.P s x : ℂ) * Complex.exp
          (Complex.I * (theta : ℂ) * (ReadField.hits x a : ℂ))) -
          Complex.exp ((β : ℂ) * (Complex.exp (Complex.I * theta) - 1))‖) / J) := by
  unfold singleCellPoissonError LambertDigits.Poisson.Hits.windowErrorFamily
  simp only [singleCellWindowsCard]
  apply sum_congr rfl
  intro s hs
  congr 2
  rw [singleCellWindows,sum_image]
  · apply sum_congr rfl
    intro a ha
    simp only [LambertDigits.Probability.ReadField.windowChar,LambertDigits.Probability.ReadField.expectationC,
      LambertDigits.Probability.ReadField.poissonKernel,Fin.sum_univ_one,singleCellWindow,
      LambertDigits.Poisson.Hits.arithToKernel,LambertDigits.Poisson.Hits.kernel_n_eq_arith_hits,mul_assoc]
    norm_cast
  · intro a ha b hb hab
    exact singleCellWindowInjective hab

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The constant-target first-moment input is exactly beta times the mean error. -/
theorem singleCellFirstError {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (β : ℝ) (hJ : 0 < J) :
    ((LambertDigits.Poisson.Hits.arithToKernel F).Flambda (fun _ _ => β) -
      (LambertDigits.Poisson.Hits.arithToKernel F).Qlambda (fun _ _ => β)) / J = β*(F.b-β) := by
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  rw [sub_div,LambertDigits.Poisson.Hits.arith_to_kernel_flambda,LambertDigits.Poisson.Hits.arith_to_kernel_qlambda,
    phaseTargetFirstMoment,phaseTargetSecondMoment]
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The constant-target pair input uses only the actual positive pair excess. -/
theorem singleCellPairError {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (β : ℝ) (hJ : 0 < J) :
    ((LambertDigits.Poisson.Hits.arithToKernel F).P2 -
      (LambertDigits.Poisson.Hits.arithToKernel F).Qlambda (fun _ _ => β)) / J = F.Ptwo/J-β^2 := by
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  rw [sub_div,LambertDigits.Poisson.Hits.arith_to_kernel_p2,LambertDigits.Poisson.Hits.arith_to_kernel_qlambda,
    phaseTargetSecondMoment]
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A concrete normalized bound for the actual S-W rest; no characteristic
or Poisson conclusion is present among its hypotheses. -/
theorem singleCellRestNormalizedBound {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (I c mStar : ℕ) (eta β L σ χ r : ℝ)
    (hJ : 0 < J) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hχ : 0 ≤ χ) (hr : 0 ≤ r)
    (hI : (I : ℝ)/J ≤ r) (hS : F.s2Star I mStar eta/J ≤ σ)
    (hK : (c : ℝ)*F.Kbar/J ≤ χ) :
    (LambertDigits.Poisson.Hits.arithToKernel F).restA I c (L+2)
        ((LambertDigits.Poisson.Hits.arithToKernel F).s2Star I mStar eta) (fun _ _ => β) / J ≤
      max 0 (F.Ptwo/J-β^2) + 2*β*|F.b-β| + σ +
        2*χ + 4*Real.sqrt ((L+2)*r*χ) := by
  have hK0 : 0 ≤ (c : ℝ)*F.Kbar/J := by
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) F.Kbar_nonneg) (Nat.cast_nonneg _)
  have hprod := mul_le_mul
    (mul_le_mul_of_nonneg_left hI (by linarith : 0 ≤ L+2)) hK hK0
      (by positivity : 0 ≤ (L+2)*r)
  have hsqrt := Real.sqrt_le_sqrt hprod
  have hraw := LambertDigits.Poisson.Hits.kernel_remainder_a_div_le (LambertDigits.Poisson.Hits.arithToKernel F) I c (L+2)
    ((LambertDigits.Poisson.Hits.arithToKernel F).s2Star I mStar eta) (fun _ _ => β)
  rw [singleCellFirstError F β hJ,singleCellPairError F β hJ,
    LambertDigits.Poisson.Hits.arith_to_kernel_s2_star,LambertDigits.Poisson.Hits.kernel_dv_div_eq _ I c (L+2) hJ,
    LambertDigits.Poisson.Hits.arith_to_kernel_kbar,abs_mul,abs_of_nonneg hβ] at hraw
  rw [LambertDigits.Poisson.Hits.arith_to_kernel_s2_star]
  nlinarith

end LambertDigits.Additive
