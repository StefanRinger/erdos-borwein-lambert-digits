import LambertDigits.Probability.BudgetBasis

/-! # Lemma / S-B: the finite entropy budget of the sites read

`Z` has a product law. `W` may be coupled arbitrarily with the entire
vector `Z`. The reference at site `i` is the image of the product of
the `Z_i` law and the actual `W_i` marginal law.

The proof uses KL data processing directly on the joint pair field `(Z,W)`.
Its atom mass is at most the corresponding `Z` marginal mass. Thus even
factor one in front of ∑ H(W_i) is valid. The exported paper contract
retains the required injectivity and factor two. This is an alternative
proof of the same contract, not an additional assumption or a claim
about a Poisson source.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability

/-- The actual remainder marginals, without an independence assertion. -/
def budgetRest {Ω ι : Type*} [Fintype Ω] {β : ι → Type*}
    (P : Ω → ℝ) (W : Ω → ∀ i, β i) (i : ι) : β i → ℝ :=
  imageWeight P (fun ω => W ω i)

/-- The image of the independent one-site product; the full reference
is then the product of exactly these rows. -/
def budgetReference {ι : Type*} {α β γ : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (p : ∀ i, α i → ℝ) (r : ∀ i, β i → ℝ)
    (f : ∀ i, α i → β i → γ i) (i : ι) : γ i → ℝ :=
  imageWeight (fun zw : α i × β i => p i zw.1 * r i zw.2)
    (fun zw => f i zw.1 zw.2)

/-- The joint pair field: independence of the Z vector alone pays
for the KL budget through the sum of remainder entropies. -/
theorem budget_pair_field {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (R : Law (∀ i, α i × β i)) (p : ∀ i, Law (α i))
    (hZ : imageWeight R.mass (fun y => fun i => (y i).1) =
      fun z => ∏ i, (p i).mass (z i)) :
    let r := fun i => imageWeight R.mass (fun y => (y i).2)
    let Q := fun y : ∀ i, α i × β i => ∏ i, (p i).mass (y i).1 * r i (y i).2
    absoluteContinuous R.mass Q ∧ kl R.mass Q ≤ ∑ i, entropy (r i) := by
  dsimp only
  let r := fun i => imageWeight R.mass (fun y : ∀ i, α i × β i => (y i).2)
  let Q := fun y : ∀ i, α i × β i => ∏ i, (p i).mass (y i).1 * r i (y i).2
  change absoluteContinuous R.mass Q ∧ kl R.mass Q ≤ ∑ i, entropy (r i)
  have hRZ (y : ∀ i, α i × β i) : R.mass y ≤ ∏ i, (p i).mass (y i).1 := by
    have hh := weight_le_image_weight R.nonneg (fun y => fun i => (y i).1) y
    rw [hZ] at hh
    exact hh
  have hRr (y : ∀ i, α i × β i) (i : ι) : R.mass y ≤ r i (y i).2 :=
    weight_le_image_weight R.nonneg (fun y => (y i).2) y
  have hri (y : ∀ i, α i × β i) (hy : R.mass y ≠ 0) (i : ι) :
      0 < r i (y i).2 := (lt_of_le_of_ne (R.nonneg y) (Ne.symm hy)).trans_le (hRr y i)
  have hprod (y : ∀ i, α i × β i) (hy : R.mass y ≠ 0) :
      0 < ∏ i, (p i).mass (y i).1 :=
    (lt_of_le_of_ne (R.nonneg y) (Ne.symm hy)).trans_le (hRZ y)
  have hRQ : absoluteContinuous R.mass Q := by
    intro y hy
    dsimp only [Q]
    rw [prod_mul_distrib]
    exact mul_ne_zero (hprod y hy).ne' (prod_ne_zero_iff.mpr (fun i _ => (hri y hy i).ne'))
  refine ⟨hRQ, ?_⟩
  have hpoint (y : ∀ i, α i × β i) :
      R.mass y * (Real.log (R.mass y) - Real.log (Q y)) ≤
        R.mass y * (∑ i, -Real.log (r i (y i).2)) := by
    by_cases hy : R.mass y = 0
    · simp [hy]
    · have hpos : 0 < R.mass y := lt_of_le_of_ne (R.nonneg y) (Ne.symm hy)
      have hp := Real.log_le_log hpos (hRZ y)
      have hQlog : Real.log (Q y) = Real.log (∏ i, (p i).mass (y i).1) +
          ∑ i, Real.log (r i (y i).2) := by
        dsimp only [Q]
        rw [prod_mul_distrib, Real.log_mul (hprod y hy).ne'
          (prod_ne_zero_iff.mpr (fun i _ => (hri y hy i).ne')),
          Real.log_prod (fun i _ => (hri y hy i).ne')]
      rw [hQlog, sum_neg_distrib]
      exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
  calc
    kl R.mass Q = expectation R.mass (fun y => Real.log (R.mass y) - Real.log (Q y)) := by
      rw [kl_eq_sum_log_sub hRQ]
      rfl
    _ ≤ expectation R.mass (fun y => ∑ i, -Real.log (r i (y i).2)) :=
      sum_le_sum (fun y _ => hpoint y)
    _ = ∑ i, expectation R.mass (fun y => -Real.log (r i (y i).2)) := expectation_sum _ _
    _ = ∑ i, entropy (r i) := by
      apply sum_congr rfl
      intro i _
      exact (entropy_image_weight R.mass (fun y => (y i).2)).symm

/-- The complete finite budget adapter, including the required absolute
continuity and with the stronger constant one. -/
theorem budget_finite_basis {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    {α β γ : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]
    (P : Law Ω) (p : ∀ i, Law (α i))
    (Z : Ω → ∀ i, α i) (W : Ω → ∀ i, β i)
    (f : ∀ i, α i → β i → γ i)
    (hZ : imageWeight P.mass Z = fun z => ∏ i, (p i).mass (z i)) :
    let PX := imageWeight P.mass (fun ω => fun i => f i (Z ω i) (W ω i))
    let q := budgetReference (fun i => (p i).mass) (budgetRest P.mass W) f
    absoluteContinuous PX (fun x => ∏ i, q i (x i)) ∧
      kl PX (fun x => ∏ i, q i (x i)) ≤ ∑ i, entropy (budgetRest P.mass W i) := by
  dsimp only
  let Y : Ω → ∀ i, α i × β i := fun ω i => (Z ω i, W ω i)
  let R : Law (∀ i, α i × β i) :=
    ⟨imageWeight P.mass Y, image_weight_nonneg P.nonneg Y,
      by rw [image_weight_sum, P.sum_eq_one]⟩
  let r := fun i => imageWeight R.mass (fun y => (y i).2)
  let Q := fun y : ∀ i, α i × β i => ∏ i, (p i).mass (y i).1 * r i (y i).2
  let fY : (∀ i, α i × β i) → ∀ i, γ i := fun y i => f i (y i).1 (y i).2
  have hRZ : imageWeight R.mass (fun y => fun i => (y i).1) =
      fun z => ∏ i, (p i).mass (z i) := by
    change imageWeight (imageWeight P.mass Y) (fun y => fun i => (y i).1) = _
    rw [image_weight_comp]
    exact hZ
  have hr (i : ι) : r i = budgetRest P.mass W i := by
    change imageWeight (imageWeight P.mass Y) (fun y => (y i).2) = _
    rw [image_weight_comp]
    rfl
  have hpair := budget_pair_field R p hRZ
  change absoluteContinuous R.mass Q ∧ kl R.mass Q ≤ ∑ i, entropy (r i) at hpair
  have hQ : ∀ y, 0 ≤ Q y := fun y => prod_nonneg fun i _ =>
    mul_nonneg ((p i).nonneg _) (image_weight_nonneg R.nonneg (fun y => (y i).2) _)
  have hPX : imageWeight R.mass fY =
      imageWeight P.mass (fun ω => fun i => f i (Z ω i) (W ω i)) := by
    change imageWeight (imageWeight P.mass Y) fY = _
    rw [image_weight_comp]
  have hQX : imageWeight Q fY =
      fun x => ∏ i, budgetReference (fun i => (p i).mass) (budgetRest P.mass W) f i (x i) := by
    change imageWeight (fun y : ∀ i, α i × β i =>
      ∏ i, (p i).mass (y i).1 * r i (y i).2)
      (fun y => fun i => f i (y i).1 (y i).2) = _
    have hh := image_weight_product_dependent
      (fun i (zw : α i × β i) => (p i).mass zw.1 * r i zw.2)
      (fun i (zw : α i × β i) => f i zw.1 zw.2)
    simpa only [hr, budgetReference] using hh
  have hac := image_weight_absolute_continuous R.nonneg hQ hpair.1 fY
  have hkl := kl_data_processing R.nonneg hQ hpair.1 fY
  rw [hPX, hQX] at hac hkl
  refine ⟨hac, hkl.trans ?_⟩
  simpa only [hr] using hpair.2

/-- A stronger finite auxiliary form: deterministic site maps need no
injectivity for this direct data-processing proof. -/
theorem budget_finite_sharp {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    {α β γ : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]
    (P : Law Ω) (p : ∀ i, Law (α i))
    (Z : Ω → ∀ i, α i) (W : Ω → ∀ i, β i)
    (f : ∀ i, α i → β i → γ i)
    (hZ : imageWeight P.mass Z = fun z => ∏ i, (p i).mass (z i)) :
    kl (imageWeight P.mass (fun ω => fun i => f i (Z ω i) (W ω i)))
      (fun x => ∏ i, budgetReference (fun i => (p i).mass) (budgetRest P.mass W) f i (x i)) ≤
        ∑ i, entropy (budgetRest P.mass W i) :=
  (budget_finite_basis P p Z W f hZ).2

/-- Lemma / S-B, the finite paper contract with the required
injectivity assumption and exactly factor two.
-/
theorem budget_finite {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    {α β γ : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]
    (P : Law Ω) (p : ∀ i, Law (α i))
    (Z : Ω → ∀ i, α i) (W : Ω → ∀ i, β i)
    (f : ∀ i, α i → β i → γ i)
    (hZ : imageWeight P.mass Z = fun z => ∏ i, (p i).mass (z i))
    (_hinjektiv : ∀ i w, Function.Injective (fun z => f i z w)) :
    kl (imageWeight P.mass (fun ω => fun i => f i (Z ω i) (W ω i)))
      (fun x => ∏ i, budgetReference (fun i => (p i).mass) (budgetRest P.mass W) f i (x i)) ≤
        2 * ∑ i, entropy (budgetRest P.mass W i) := by
  have h := budget_finite_sharp P p Z W f hZ
  have hH : 0 ≤ ∑ i, entropy (budgetRest P.mass W i) := by
    apply sum_nonneg
    intro i _
    exact entropy_nonneg (image_weight_nonneg P.nonneg _)
      (by rw [budgetRest, image_weight_sum, P.sum_eq_one])
  linarith

#print axioms budget_finite_basis
#print axioms budget_finite_sharp
#print axioms budget_finite

end LambertDigits.Probability
