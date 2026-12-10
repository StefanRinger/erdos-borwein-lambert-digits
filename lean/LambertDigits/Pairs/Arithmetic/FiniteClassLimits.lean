import LambertDigits.Pairs.Arithmetic.PairConditions
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Finite original classes under a total cumulative upper bound

The subtraction lemma gives the finite class estimate. The extended-real endpoint below
expresses the literal lower and upper limits of the statement.
-/
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.NumberFields.Galois

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem component_limits_of_total_upper {A : Type*} [DecidableEq A]
    (S : Finset A) (F : A → ℝ → ℝ) (g : A → ℝ)
    (hlow : ∀ a ∈ S, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, g a - ε ≤ F a X)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, (∑ a ∈ S, F a X) ≤ (∑ a ∈ S, g a) + ε)
    (a : A) (ha : a ∈ S) : Tendsto (F a) atTop (𝓝 (g a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * (S.card + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hall : ∀ᶠ X : ℝ in atTop, ∀ b ∈ S, g b - δ ≤ F b X :=
    (Filter.eventually_all_finset S).mpr (fun b hb => hlow b hb δ hδ)
  filter_upwards [hall, hup δ hδ] with X hlowX hupX
  have hlo := hlowX a ha
  have hother := sum_le_sum (s := S.erase a) (fun b hb => hlowX b (mem_of_mem_erase hb))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hother
  have hg := sum_erase_add S g ha
  have hf := sum_erase_add S (fun b => F b X) ha
  have hcard : ((S.erase a).card : ℝ) ≤ S.card := by exact_mod_cast card_erase_le
  have hδeq : δ * (2 * (S.card + 1)) = ε :=
    div_mul_cancel₀ _ (by positivity : (2 * ((S.card : ℝ) + 1)) ≠ 0)
  have hδsmall : δ < ε := by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hδbound : ((S.erase a).card : ℝ) * δ ≤ S.card * δ :=
    mul_le_mul_of_nonneg_right hcard hδ.le
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> nlinarith

end LambertDigits.NumberFields.Galois

namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
The literal extended-real lower bounds on every original class and
upper bound on their sum force each real component limit.
-/
theorem finiteClassLimitsOfLiminfLimsup {A : Type*} [DecidableEq A]
    (S : Finset A) (F : A → ℝ → ℝ) (g : A → ℝ)
    (hlower : ∀ a ∈ S,
      (g a : EReal) ≤ liminf (fun X : ℝ => (F a X : EReal)) atTop)
    (hupper : limsup (fun X : ℝ => ((∑ a ∈ S, F a X : ℝ) : EReal)) atTop ≤
      ((∑ a ∈ S, g a : ℝ) : EReal)) :
    ∀ a ∈ S, Tendsto (F a) atTop (𝓝 (g a)) := by
  intro a ha
  apply LambertDigits.NumberFields.Galois.component_limits_of_total_upper S F g _ _ a ha
  · intro b hb ε hε
    have hlt : ((g b - ε : ℝ) : EReal) <
        liminf (fun X : ℝ => (F b X : EReal)) atTop :=
      (EReal.coe_lt_coe_iff.mpr (by linarith : g b - ε < g b)).trans_le (hlower b hb)
    exact (eventually_lt_of_lt_liminf hlt).mono
      (fun X hX => (EReal.coe_lt_coe_iff.mp hX).le)
  · intro ε hε
    have hlt : limsup (fun X : ℝ => ((∑ b ∈ S, F b X : ℝ) : EReal)) atTop <
        (((∑ b ∈ S, g b) + ε : ℝ) : EReal) :=
      hupper.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    exact (eventually_lt_of_limsup_lt hlt).mono
      (fun X hX => (EReal.coe_lt_coe_iff.mp hX).le)

end LambertDigits.Pairs.Arithmetic
#print axioms LambertDigits.NumberFields.Galois.component_limits_of_total_upper
#print axioms LambertDigits.Pairs.Arithmetic.finiteClassLimitsOfLiminfLimsup
