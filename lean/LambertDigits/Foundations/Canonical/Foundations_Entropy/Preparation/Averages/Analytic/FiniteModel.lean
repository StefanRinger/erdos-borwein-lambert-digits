import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.QuotientRing

/-! # Finite expectations and the independent residue model

The bandwise CRT comparison of Lemma uses only finite probability samples.
This file supplies uniform expectations, the product-law identity and the exact
Chinese remainder identification of independent residues.
-/

open Finset

namespace LambertDigits.Averages

/-- Uniform expectation on a finite type, used for the residue model in Lemma.
-/
noncomputable def uniformMean {α R : Type*} [Fintype α] [Field R] (f : α → R) : R :=
  (∑ a, f a) / Fintype.card α

/-- Uniform finite expectations are preserved by reindexing.
-/
theorem uniformMean_equiv {α β R : Type*} [Fintype α] [Fintype β] [Field R]
    (e : α ≃ β) (f : β → R) : uniformMean (fun a => f (e a)) = uniformMean f := by
  unfold uniformMean
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ f (fun _ => rfl)]

open Classical in
/-- Independent coordinates factor the expectation of a product.
The identity is a finite sum and does not use measure theory.
-/
theorem uniformMean_pi_prod {ι R : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] [Field R] (f : ∀ i, κ i → R) :
    uniformMean (fun x : ∀ i, κ i => ∏ i, f i (x i)) =
      ∏ i, uniformMean (f i) := by
  classical
  simp only [uniformMean, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib,
    Fintype.prod_sum]

open Classical in
/-- The finite CRT identifies a uniform residue with the independent residue model
of Lemma. The pairwise coprimality and nonzero-modulus assumptions are explicit.
-/
theorem uniformMean_crt_prod {ι R : Type*} [Fintype ι] [Field R] (q : ι → ℕ)
    [∀ i, NeZero (q i)] [NeZero (∏ i, q i)]
    (hcop : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (f : ∀ i, ZMod (q i) → R) :
    uniformMean (fun a : ZMod (∏ i, q i) =>
      ∏ i, f i (ZMod.prodEquivPi q hcop a i)) = ∏ i, uniformMean (f i) := by
  exact (uniformMean_equiv (ZMod.prodEquivPi q hcop).toEquiv
    (fun x : ∀ i, ZMod (q i) => ∏ i, f i (x i))).trans (uniformMean_pi_prod f)

open Classical in
/-- The CRT also factors the unweighted residue `L¹` norm of a product, as required
for the monomial rounding error in Lemma.
-/
theorem sum_norm_crt_prod {ι : Type*} [Fintype ι] (q : ι → ℕ)
    [∀ i, NeZero (q i)] [NeZero (∏ i, q i)]
    (hcop : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (f : ∀ i, ZMod (q i) → ℂ) :
    (∑ a : ZMod (∏ i, q i), ‖∏ i, f i (ZMod.prodEquivPi q hcop a i)‖) =
      ∏ i, ∑ v, ‖f i v‖ := by
  simp only [Complex.norm_prod]
  exact (Fintype.sum_equiv (ZMod.prodEquivPi q hcop).toEquiv _
    (fun x : ∀ i, ZMod (q i) => ∏ i, ‖f i (x i)‖) (fun _ => rfl)).trans
      (Fintype.prod_sum (fun i v => ‖f i v‖)).symm

namespace Sample

variable {ι α : Type*}

/-- Uniform probability weighting of a nonempty finite set.
-/
noncomputable def uniformOn (s : Finset ι) (hs : s.Nonempty) : Sample ι where
  s := s
  w := fun _ => 1 / s.card
  w_nonneg := fun _ _ => by positivity
  sum_w := by
    have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    rw [sum_const, nsmul_eq_mul]
    field_simp

/-- Complex expectation under the paper's finite weighted sample.
-/
noncomputable def complexMean (S : Sample ι) (f : ι → ℂ) : ℂ :=
  ∑ i ∈ S.s, (S.w i : ℂ) * f i

/-- The expectation of the constant one is one.
-/
@[simp] theorem complexMean_one (S : Sample ι) : S.complexMean (fun _ => 1) = 1 := by
  simp only [complexMean, mul_one, ← Complex.ofReal_sum, S.sum_w, Complex.ofReal_one]

/-- Complex expectations respect addition.
-/
theorem complexMean_add (S : Sample ι) (f g : ι → ℂ) :
    S.complexMean (fun i => f i + g i) = S.complexMean f + S.complexMean g := by
  simp only [complexMean, mul_add, sum_add_distrib]

/-- Complex expectations respect subtraction.
-/
theorem complexMean_sub (S : Sample ι) (f g : ι → ℂ) :
    S.complexMean (fun i => f i - g i) = S.complexMean f - S.complexMean g := by
  simp only [complexMean, mul_sub, sum_sub_distrib]

/-- The norm of a finite expectation is bounded by the expected norm.
-/
theorem norm_complexMean_le (S : Sample ι) (f : ι → ℂ) :
    ‖S.complexMean f‖ ≤ ∑ i ∈ S.s, S.w i * ‖f i‖ := by
  unfold complexMean
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro i hi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (S.w_nonneg i hi)]

/-- A complex expectation can be computed from the complete finite law.
-/
theorem complexMean_eq_sum_law [Fintype α] [DecidableEq α] (S : Sample ι)
    (X : ι → α) (f : α → ℂ) :
    S.complexMean (fun i => f (X i)) = ∑ a, (S.law X a : ℂ) * f a := by
  unfold complexMean
  rw [← sum_fiberwise_of_maps_to (s := S.s) (t := univ) (g := X)
    (fun _ _ => mem_univ _) (fun i => (S.w i : ℂ) * f (X i))]
  refine sum_congr rfl fun a _ => ?_
  rw [law, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

/-- An atomwise discrepancy bound controls every finite observable by its unweighted
`L¹` norm. This is the rounding estimate used for each CRT monomial in Lemma.
-/
theorem norm_complexMean_sub_uniformMean_le [Fintype α] [DecidableEq α]
    (S : Sample ι) (X : ι → α) (f : α → ℂ) {ε : ℝ}
    (hε : ∀ a, |S.law X a - 1 / (Fintype.card α : ℝ)| ≤ ε) :
    ‖S.complexMean (fun i => f (X i)) - uniformMean f‖ ≤ ε * ∑ a, ‖f a‖ := by
  have heq : S.complexMean (fun i => f (X i)) - uniformMean f =
      ∑ a, ((S.law X a - 1 / (Fintype.card α : ℝ) : ℝ) : ℂ) * f a := by
    rw [S.complexMean_eq_sum_law, uniformMean, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    push_cast
    ring
  rw [heq, mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine sum_le_sum fun a _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hε a) (norm_nonneg _)

/-- Uniform finite samples agree with the usual uniform expectation.
-/
theorem complexMean_uniformOn_univ [Fintype ι] [Nonempty ι] (f : ι → ℂ) :
    (uniformOn (univ : Finset ι) univ_nonempty).complexMean f = uniformMean f := by
  simp only [complexMean, uniformOn, card_univ, uniformMean, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_natCast, div_mul_eq_mul_div, one_mul, sum_div]

end Sample

end LambertDigits.Averages
