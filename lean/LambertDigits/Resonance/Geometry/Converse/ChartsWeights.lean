import LambertDigits.Resonance.Geometry.Converse.PoissonScales

/-!
# Actual integer Poisson exponents and the paper's fixed-card comparison

The exponent at site j and card height q is q+ceil(j*alpha)-vbar.
Negative counts have mass zero. Geometry is required only for free sites
and unopened cards, exactly as in the fixed-card exchange theorem.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.PoissonCells
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

def siteOffset (α : ℝ) (vbar j : ℤ) : ℤ := ⌈(j : ℝ) * α⌉ - vbar

def InPaperCell (α μ b H : ℝ) (vbar j : ℤ) : Prop :=
  b ≤ μ + (vbar : ℝ) - (j : ℝ) * α ∧
    μ + (vbar : ℝ) - (j : ℝ) * α < b + H

def integerPoissonWeight (μ : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then poissonWeight μ n.toNat else 0

theorem integerPoissonWeight_of_nonneg {μ : ℝ} {n : ℤ} (hn : 0 ≤ n) :
    integerPoissonWeight μ n = poissonWeight μ n.toNat := if_pos hn

theorem integerPoissonWeight_nonneg {μ : ℝ} (hμ : 0 < μ) (n : ℤ) :
    0 ≤ integerPoissonWeight μ n := by
  unfold integerPoissonWeight
  split_ifs
  · exact (poissonWeight_pos hμ _).le
  · rfl

theorem integerPoissonWeight_pos {μ : ℝ} (hμ : 0 < μ) {n : ℤ} (hn : 0 ≤ n) :
    0 < integerPoissonWeight μ n := by
  rw [integerPoissonWeight_of_nonneg hn]
  exact poissonWeight_pos hμ _

theorem int_toNat_cast_real {n : ℤ} (hn : 0 ≤ n) :
    (n.toNat : ℝ) = (n : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg hn

/-- The original balanced four-mass estimate, on actual integer counts. -/
theorem integerPoisson_pair_le_exp {μ m R D : ℝ}
    (hμ : 0 < μ) (hm : 0 < m) (nu nv qr qs : ℤ)
    (hur : m ≤ ((nu + qr : ℤ) : ℝ)) (hus : m ≤ ((nu + qs : ℤ) : ℝ))
    (hvr : m ≤ ((nv + qr : ℤ) : ℝ)) (hvs : m ≤ ((nv + qs : ℤ) : ℝ))
    (hrow : |(nv : ℝ) - nu| ≤ D) (hcol : |(qr : ℝ) - qs| ≤ R) :
    integerPoissonWeight μ (nu + qr) * integerPoissonWeight μ (nv + qs) ≤
      Real.exp (R * D / m) *
        (integerPoissonWeight μ (nu + qs) * integerPoissonWeight μ (nv + qr)) := by
  have hur₀ : 0 ≤ nu + qr := by exact_mod_cast (hm.le.trans hur)
  have hus₀ : 0 ≤ nu + qs := by exact_mod_cast (hm.le.trans hus)
  have hvr₀ : 0 ≤ nv + qr := by exact_mod_cast (hm.le.trans hvr)
  have hvs₀ : 0 ≤ nv + qs := by exact_mod_cast (hm.le.trans hvs)
  rw [integerPoissonWeight_of_nonneg hur₀, integerPoissonWeight_of_nonneg hus₀,
    integerPoissonWeight_of_nonneg hvr₀, integerPoissonWeight_of_nonneg hvs₀]
  apply poisson_balanced_four_le_exp hμ hm
    (nu + qs).toNat (nu + qr).toNat (nv + qs).toNat (nv + qr).toNat
  · have hreal : ((nu + qs).toNat : ℝ) + (nv + qr).toNat =
        ((nu + qr).toNat : ℝ) + (nv + qs).toNat := by
      rw [int_toNat_cast_real hus₀, int_toNat_cast_real hvr₀,
        int_toNat_cast_real hur₀, int_toNat_cast_real hvs₀]
      push_cast
      ring
    exact_mod_cast hreal
  · rw [int_toNat_cast_real hus₀]; linarith
  · rw [int_toNat_cast_real hur₀]; linarith
  · rw [int_toNat_cast_real hvs₀]; linarith
  · rw [int_toNat_cast_real hvr₀]; linarith
  · rw [int_toNat_cast_real hvs₀, int_toNat_cast_real hus₀]
    simpa only [Int.cast_add, add_sub_add_right_eq_sub] using hrow
  · rw [int_toNat_cast_real hur₀, int_toNat_cast_real hus₀]
    simpa only [Int.cast_add, add_sub_add_left_eq_sub] using hcol

theorem siteOffset_bounds {α μ b H : ℝ} {vbar j : ℤ}
    (hj : InPaperCell α μ b H vbar j) :
    μ - b - H ≤ (siteOffset α vbar j : ℝ) ∧
      (siteOffset α vbar j : ℝ) ≤ μ - b + 1 := by
  unfold siteOffset
  rw [Int.cast_sub]
  obtain ⟨hlo, hhi⟩ := hj
  constructor
  · linarith [Int.le_ceil ((j : ℝ) * α)]
  · linarith [Int.ceil_lt_add_one ((j : ℝ) * α)]

theorem siteOffset_span {α μ b H : ℝ} {vbar j k : ℤ}
    (hj : InPaperCell α μ b H vbar j) (hk : InPaperCell α μ b H vbar k) :
    |(siteOffset α vbar k : ℝ) - siteOffset α vbar j| ≤ H + 1 := by
  have hj' := siteOffset_bounds hj
  have hk' := siteOffset_bounds hk
  rw [abs_le]
  constructor <;> linarith

/-- Every one of the four reassignments lies in the actual Poisson bulk. -/
theorem paper_cell_exponent_bounds {α μ b H : ℝ} {vbar j q : ℤ}
    (hj : InPaperCell α μ b H vbar j)
    (hq : b - 2 * H ≤ (q : ℝ) ∧ (q : ℝ) ≤ b + H) :
    μ - 3 * H ≤ ((siteOffset α vbar j + q : ℤ) : ℝ) ∧
      ((siteOffset α vbar j + q : ℤ) : ℝ) ≤ μ + H + 1 := by
  have hn := siteOffset_bounds hj
  rw [Int.cast_add]
  constructor <;> linarith [hq.1, hq.2]

theorem paper_cell_exponent_nonneg {α μ b : ℝ} {vbar j q : ℤ}
    (hμ : 36 ≤ μ)
    (hj : InPaperCell α μ b (poissonCellHeight μ) vbar j)
    (hq : b - 2 * (poissonCellHeight μ : ℝ) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ b + (poissonCellHeight μ : ℝ)) :
    0 ≤ siteOffset α vbar j + q := by
  exact_mod_cast ((poisson_swap_bulk_pos hμ).1.le.trans (paper_cell_exponent_bounds hj hq).1)

section Cards

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def paperCardWeight (μ α : ℝ) (vbar : ℤ) (j q : ι → ℤ) (u c : ι) : ℝ :=
  integerPoissonWeight μ (siteOffset α vbar (j u) + q c)

/-- The concrete exp(7) comparison on exactly the free sites/cards.
The cardinality of a code fiber and a probability bound are not hypotheses. -/
theorem fixedCardComparison_of_paper_cell
    {α μ b : ℝ} (hμ : 36 ≤ μ) (vbar : ℤ) (j q : ι → ℤ)
    (s : Finset ι) (τ : Equiv.Perm ι) (c₀ : ι) (hc₀ : c₀ ∉ s)
    (hcell : ∀ u ∈ availableLabels s τ,
      InPaperCell α μ b (poissonCellHeight μ) vbar (j u))
    (hcards : ∀ c, c ∉ s →
      b - 2 * (poissonCellHeight μ : ℝ) ≤ (q c : ℝ) ∧
        (q c : ℝ) ≤ b + (poissonCellHeight μ : ℝ)) :
    fixedCardComparison s τ c₀ (paperCardWeight μ α vbar j q) (Real.exp 7) := by
  intro u hu v hv huv c hc hcc
  have hμ₀ : 0 < μ := by linarith
  have hur := (paper_cell_exponent_bounds (hcell u hu) (hcards c₀ hc₀)).1
  have hus := (paper_cell_exponent_bounds (hcell u hu) (hcards c hc)).1
  have hvr := (paper_cell_exponent_bounds (hcell v hv) (hcards c₀ hc₀)).1
  have hvs := (paper_cell_exponent_bounds (hcell v hv) (hcards c hc)).1
  have hrow := siteOffset_span (hcell u hu) (hcell v hv)
  have hcol : |(q c₀ : ℝ) - q c| ≤ 3 * (poissonCellHeight μ : ℝ) := by
    obtain ⟨hrlo, hrhi⟩ := hcards c₀ hc₀
    obtain ⟨hslo, hshi⟩ := hcards c hc
    rw [abs_le]
    constructor <;> linarith
  have hpair := integerPoisson_pair_le_exp hμ₀ (poisson_swap_bulk_pos hμ).1
    (siteOffset α vbar (j u)) (siteOffset α vbar (j v)) (q c₀) (q c)
    hur hus hvr hvs hrow hcol
  have hfinal := hpair.trans (mul_le_mul_of_nonneg_right
    (poisson_swap_exp_le_exp_seven hμ)
    (mul_nonneg (integerPoissonWeight_nonneg hμ₀ _) (integerPoissonWeight_nonneg hμ₀ _)))
  simpa only [paperCardWeight, mul_comm] using hfinal

theorem paperCardWeight_pos_on_free
    {α μ b : ℝ} (hμ : 36 ≤ μ) (vbar : ℤ) (j q : ι → ℤ)
    (s : Finset ι) (τ : Equiv.Perm ι)
    (hcell : ∀ u ∈ availableLabels s τ,
      InPaperCell α μ b (poissonCellHeight μ) vbar (j u))
    (hcards : ∀ c, c ∉ s →
      b - 2 * (poissonCellHeight μ : ℝ) ≤ (q c : ℝ) ∧
        (q c : ℝ) ≤ b + (poissonCellHeight μ : ℝ))
    {u c : ι} (hu : u ∈ availableLabels s τ) (hc : c ∉ s) :
    0 < paperCardWeight μ α vbar j q u c := by
  exact integerPoissonWeight_pos (by linarith)
    (paper_cell_exponent_nonneg hμ (hcell u hu) (hcards c hc))

end Cards

#print axioms integerPoisson_pair_le_exp
#print axioms paper_cell_exponent_bounds
#print axioms fixedCardComparison_of_paper_cell
#print axioms paperCardWeight_pos_on_free

end LambertDigits.Resonance.Geometry.Converse
