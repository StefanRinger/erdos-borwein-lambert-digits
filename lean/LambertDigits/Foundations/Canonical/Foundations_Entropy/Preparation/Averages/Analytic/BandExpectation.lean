import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.IndependentSymmetric
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.BandPolynomials
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.BandDegrees
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Geometric

/-! # Independent expectations and the band comparison triangle

This file records the finite-probability part of Lemma. Disjoint band
polynomials factor under the independent model, and a deterministic envelope
transfers truncation errors between two arbitrary finite samples.
-/

open Finset

namespace LambertDigits.Averages

open Classical in
/-- Polynomials on disjoint coordinate bands factor under the independent product
model. The assertion follows from their distinct monomial expansion.
-/
theorem uniformMean_prod_bandPolynomials {ι κ R : Type*} [Fintype ι] [Fintype κ]
    {δ : κ → Type*} [∀ p, Fintype (δ p)] [∀ p, Nonempty (δ p)] [Field R] [CharZero R]
    (I : ι → Finset κ) (A : ι → Finset (Finset κ))
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    (hA : ∀ i E, E ∈ A i → E ⊆ I i) (f : ∀ p, δ p → R) :
    uniformMean (fun x : ∀ p, δ p => ∏ i, ∑ E ∈ A i, ∏ p ∈ E, f p (x p)) =
      ∏ i, ∑ E ∈ A i, ∏ p ∈ E, uniformMean (f p) := by
  simp_rw [prod_bandPolynomials_eq_sum I A hdisj hA]
  rw [uniformMean_sum]
  exact sum_congr rfl fun E _ => uniformMean_pi_prod_subset E f

open Classical in
/-- The complete independent remainder envelope factors into the local symmetric
means.
-/
theorem uniformMean_prod_remainderEnvelope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {δ : κ → Type*} [∀ p, Fintype (δ p)] [∀ p, Nonempty (δ p)]
    (I : ι → Finset κ) (m : ι → ℕ)
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j)) (hm : ∀ i, 0 < m i)
    (f : ∀ p, δ p → ℝ) :
    uniformMean (fun x : ∀ p, δ p =>
      ∏ i, (1 + elementarySymmetric (I i) (fun p => f p (x p)) (m i))) =
      ∏ i, (1 + elementarySymmetric (I i) (fun p => uniformMean (f p)) (m i)) := by
  have hA : ∀ i E, E ∈ remainderMonomials (I i) (m i) → E ⊆ I i :=
    fun i _ hE => mem_powerset.mp (remainderMonomials_subset_powerset _ _ hE)
  simpa only [sum_remainderMonomials_eq _ _ (hm _)] using
    uniformMean_prod_bandPolynomials I (fun i => remainderMonomials (I i) (m i)) hdisj hA f

open Classical in
/-- A single band's symmetric mean obeys the local exponential remainder bound
from Lemma, without requiring that the band contain every coordinate.
-/
theorem elementarySymmetric_mean_norm_le_four_inv_pow {ι : Type*}
    (I : Finset ι) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (f : ∀ i, ZMod (q i) → ℂ) (G B₀ : ℝ) (m : ℕ)
    (hG : 0 ≤ G) (hbudget : ∀ i ∈ I, ∑ v, ‖f i v‖ ≤ G)
    (hmass : (∑ i ∈ I, (1 : ℝ) / q i) ≤ B₀)
    (hm : 4 * Real.exp 1 * (G * B₀) ≤ m) :
    elementarySymmetric I (fun i => uniformMean (fun v => ‖f i v‖)) m ≤
      (4 : ℝ)⁻¹ ^ m := by
  have hmean : (∑ i ∈ I, uniformMean (fun v => ‖f i v‖)) ≤ G * B₀ := by
    calc
      (∑ i ∈ I, uniformMean (fun v => ‖f i v‖)) ≤ ∑ i ∈ I, G / (q i : ℝ) := by
        refine sum_le_sum fun i hi => ?_
        rw [uniformMean, ZMod.card]
        exact div_le_div_of_nonneg_right (hbudget i hi) (Nat.cast_nonneg _)
      _ = G * ∑ i ∈ I, (1 : ℝ) / q i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ G * B₀ := mul_le_mul_of_nonneg_left hmass hG
  apply elementarySymmetric_le_four_inv_pow I _ m
  · intro i _
    exact uniformMean_nonneg _ (fun _ => norm_nonneg _)
  · exact (mul_le_mul_of_nonneg_left hmean (by positivity)).trans hm

/-- Real uniform expectations embed into complex uniform expectations.
-/
theorem uniformMean_ofReal {α : Type*} [Fintype α] (f : α → ℝ) :
    uniformMean (fun x => (f x : ℂ)) = ((uniformMean f : ℝ) : ℂ) := by
  simp only [uniformMean, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

open Classical in
/-- The independent remainder envelope is small once the band moment degrees and
summed geometric tail budget are known.
-/
theorem uniformMean_remainderEnvelope_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : κ → ℕ) [∀ p, NeZero (q p)] (f : ∀ p, ZMod (q p) → ℂ)
    (I : ι → Finset κ) (m : ι → ℕ)
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j)) (hmpos : ∀ i, 0 < m i)
    (G B₀ δ : ℝ) (hG : 0 ≤ G) (hδ : δ ≤ 1)
    (hbudget : ∀ p, ∑ v, ‖f p v‖ ≤ G)
    (hmass : ∀ i, (∑ p ∈ I i, (1 : ℝ) / q p) ≤ B₀)
    (hm : ∀ i, 4 * Real.exp 1 * (G * B₀) ≤ m i)
    (htail : (∑ i, (4 : ℝ)⁻¹ ^ m i) ≤ δ / 2) :
    uniformMean (fun x : ∀ p, ZMod (q p) =>
      ∏ i, (1 + elementarySymmetric (I i) (fun p => ‖f p (x p)‖) (m i))) ≤ 1 + δ := by
  rw [uniformMean_prod_remainderEnvelope I m hdisj hmpos (fun p v => ‖f p v‖)]
  let r : ι → ℝ := fun i =>
    elementarySymmetric (I i) (fun p => uniformMean (fun v => ‖f p v‖)) (m i)
  have hr : ∀ i, 0 ≤ r i := fun i => elementarySymmetric_nonneg (I i) _ _
    (fun p _ => uniformMean_nonneg _ (fun _ => norm_nonneg _))
  have hbound : ∀ i, r i ≤ (4 : ℝ)⁻¹ ^ m i := fun i =>
    elementarySymmetric_mean_norm_le_four_inv_pow (I i) q f G B₀ (m i) hG
      (fun p _ => hbudget p) (hmass i) (hm i)
  have hsum₀ : 0 ≤ ∑ i, r i := sum_nonneg fun i _ => hr i
  have hsum : (∑ i, r i) ≤ δ / 2 := (sum_le_sum fun i _ => hbound i).trans htail
  have he := Real.abs_exp_sub_one_le (x := ∑ i, r i)
    (by rw [abs_of_nonneg hsum₀]; linarith)
  rw [abs_of_nonneg hsum₀] at he
  have hp := prod_one_add_le_exp_sum univ r (fun i _ => hr i)
  have ha := le_abs_self (Real.exp (∑ i, r i) - 1)
  change (∏ i, (1 + r i)) ≤ 1 + δ
  linarith

namespace Sample

/-- Real expectations embed into complex expectations.
-/
theorem complexMean_ofReal {α : Type*} (S : Sample α) (f : α → ℝ) :
    S.complexMean (fun x => (f x : ℂ)) = (S.mean f : ℂ) := by
  simp only [complexMean, mean, Complex.ofReal_sum, Complex.ofReal_mul]

/-- A uniform sample's real mean is the uniform finite expectation.
-/
theorem mean_uniformOn_univ {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (uniformOn (univ : Finset α) univ_nonempty).mean f = uniformMean f := by
  simp only [mean, uniformOn, card_univ, uniformMean, div_mul_eq_mul_div, one_mul, sum_div]

/-- Pointwise approximation errors bound the error between finite expectations.
-/
theorem norm_complexMean_sub_le_mean {α : Type*} (S : Sample α)
    (f g : α → ℂ) (r : α → ℝ) (h : ∀ x ∈ S.s, ‖f x - g x‖ ≤ r x) :
    ‖S.complexMean f - S.complexMean g‖ ≤ S.mean r := by
  rw [← complexMean_sub]
  exact (norm_complexMean_le _ _).trans (S.mean_mono h)

/-- The band comparison triangle from Lemma. A common deterministic
approximation envelope transfers its independent mean to the original sample.
-/
theorem norm_complexMean_sub_le_of_envelope {α β : Type*} (S : Sample α) (T : Sample β)
    (f p : α → ℂ) (g q : β → ℂ) (r : α → ℝ) (v : β → ℝ) (ε : ℝ)
    (hS : ∀ x ∈ S.s, ‖f x - p x‖ ≤ r x - 1)
    (hT : ∀ x ∈ T.s, ‖g x - q x‖ ≤ v x - 1) (hε : T.mean v ≤ 1 + ε) :
    ‖S.complexMean f - T.complexMean g‖ ≤ 2 * ε +
      ‖S.complexMean p - T.complexMean q‖ + |S.mean r - T.mean v| := by
  have hsub (U : Sample α) (w : α → ℝ) : U.mean (fun x => w x - 1) = U.mean w - 1 := by
    simp only [mean, mul_sub, mul_one, sum_sub_distrib, U.sum_w]
  have hsubT : T.mean (fun x => v x - 1) = T.mean v - 1 := by
    simp only [mean, mul_sub, mul_one, sum_sub_distrib, T.sum_w]
  have hs := S.norm_complexMean_sub_le_mean f p _ hS
  have ht := T.norm_complexMean_sub_le_mean g q _ hT
  rw [hsub] at hs
  rw [hsubT, norm_sub_rev] at ht
  have he := le_abs_self (S.mean r - T.mean v)
  calc
    ‖S.complexMean f - T.complexMean g‖ ≤
        ‖S.complexMean f - S.complexMean p‖ +
        ‖S.complexMean p - T.complexMean q‖ +
        ‖T.complexMean q - T.complexMean g‖ :=
by
      have h₁ := dist_triangle (S.complexMean f) (T.complexMean q) (T.complexMean g)
      have h₂ := dist_triangle (S.complexMean f) (S.complexMean p) (T.complexMean q)
      have htri := h₁.trans (add_le_add h₂ (le_refl (dist (T.complexMean q) (T.complexMean g))))
      simpa only [dist_eq_norm] using htri
    _ ≤ 2 * ε + ‖S.complexMean p - T.complexMean q‖ + |S.mean r - T.mean v| := by
      linarith

open Classical in
/-- The band comparison triangle against a uniform independent model, expressed
without an auxiliary sample object.
-/
theorem norm_complexMean_sub_uniformMean_le_of_envelope {α β : Type*}
    [Fintype β] [Nonempty β] (S : Sample α) (X : α → β)
    (f p : β → ℂ) (r : β → ℝ) (ε : ℝ)
    (herr : ∀ x, ‖f x - p x‖ ≤ r x - 1) (hε : uniformMean r ≤ 1 + ε) :
    ‖S.complexMean (fun x => f (X x)) - uniformMean f‖ ≤ 2 * ε +
      ‖S.complexMean (fun x => p (X x)) - uniformMean p‖ +
      |S.mean (fun x => r (X x)) - uniformMean r| := by
  let T : Sample β := uniformOn univ univ_nonempty
  have h := S.norm_complexMean_sub_le_of_envelope T (fun x => f (X x))
    (fun x => p (X x)) f p (fun x => r (X x)) r ε
    (fun x _ => herr (X x)) (fun x _ => herr x)
    (by simpa only [T, mean_uniformOn_univ] using hε)
  simpa only [T, complexMean_uniformOn_univ, mean_uniformOn_univ] using h

end Sample

end LambertDigits.Averages
