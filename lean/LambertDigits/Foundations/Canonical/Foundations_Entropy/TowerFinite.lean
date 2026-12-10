import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.ProbabilityImports

/-!
# Exact pivot-product bound for finite independent contributions

Central conditioning of the Poisson counts in the worked example has
finite support. This specialization uses the actual finite product
convolution. If the interval width plus the remainder range is smaller
than the separation of the current values, at most one value is possible.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.Pivot
open scoped Classical

namespace LambertDigits.Foundations.Entropy

def pivotCapProduct (L : List FiniteSummand) : ℝ := (L.map FiniteSummand.cap).prod

def ShortAtEveryPivot : List FiniteSummand → ℝ → Prop
  | [], _ => True
  | X :: rest, δ => δ + widthSum rest < X.separation ∧ ShortAtEveryPivot rest δ

theorem pivotCapProduct_nonneg (L : List FiniteSummand) : 0 ≤ pivotCapProduct L := by
  induction L with
  | nil => norm_num [pivotCapProduct]
  | cons X rest ih => exact mul_nonneg X.cap_nonneg ih

/-- On an interval narrower than the value separation, the counting factor
is exactly at most one. No additional factor of 2 is lost per pivot. -/
theorem intervalMass_le_pivotCapProduct (L : List FiniteSummand) {δ : ℝ}
    (hδ : 0 ≤ δ) (hshort : ShortAtEveryPivot L δ) (a : ℝ) :
    intervalMass L a (a + δ) ≤ pivotCapProduct L := by
  induction L generalizing a with
  | nil => simp only [intervalMass, pivotCapProduct, List.map_nil, List.prod_nil]; split <;> norm_num
  | cons X rest ih =>
    obtain ⟨hfirst, hrest⟩ := hshort
    let lo := a - upperSum rest
    let hi := a + δ - lowerSum rest
    let S := X.support.filter (fun x => lo ≤ x ∧ x ≤ hi)
    have hwidth : hi - lo = δ + widthSum rest := by
      dsimp [lo, hi]
      rw [widthSum_eq]
      ring
    have hlohi : lo ≤ hi := by
      have hw := widthSum_nonneg rest
      linarith
    have hcard : (S.card : ℝ) ≤ (δ + widthSum rest) / X.separation + 1 := by
      simpa only [S, hwidth] using X.interval_count lo hi hlohi
    have hratio : (δ + widthSum rest) / X.separation < 1 :=
      (div_lt_one X.separation_pos).mpr hfirst
    have hcardlt : (S.card : ℝ) < 2 := by linarith
    have hcardnat : S.card ≤ 1 := by
      have hh : S.card < 2 := by exact_mod_cast hcardlt
      exact Nat.le_of_lt_succ hh
    have hcardone : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcardnat
    have hrestrict : intervalMass (X :: rest) a (a + δ) =
        ∑ x ∈ S, X.mass x * intervalMass rest (a - x) (a + δ - x) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnot
      have hout : ¬(lo ≤ x ∧ x ≤ hi) := by
        simpa only [S, Finset.mem_filter, hx, true_and] using hnot
      have hzero : intervalMass rest (a - x) (a + δ - x) = 0 := by
        apply intervalMass_eq_zero_of_disjoint
        dsimp [lo, hi] at hout
        by_cases hleft : a - upperSum rest ≤ x
        · have hright : a + δ - lowerSum rest < x := lt_of_not_ge (fun h => hout ⟨hleft, h⟩)
          exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rw [hzero, mul_zero]
    rw [hrestrict]
    calc
      _ ≤ ∑ x ∈ S, X.cap * pivotCapProduct rest := by
        apply Finset.sum_le_sum
        intro x hx
        have hxS : x ∈ X.support := (Finset.mem_filter.mp hx).1
        have ht : intervalMass rest (a - x) (a + δ - x) ≤ pivotCapProduct rest := by
          convert ih hrest (a - x) using 1
          congr 1
          ring
        exact mul_le_mul (X.mass_le_cap x hxS) ht
          (intervalMass_nonneg rest _ _) X.cap_nonneg
      _ = (S.card : ℝ) * (X.cap * pivotCapProduct rest) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (X.cap * pivotCapProduct rest) :=
        mul_le_mul_of_nonneg_right hcardone (mul_nonneg X.cap_nonneg (pivotCapProduct_nonneg rest))
      _ = pivotCapProduct (X :: rest) := by simp [pivotCapProduct]

/-- Actual product convolution as the expectation of a real observable. -/
def finiteSumEventMass : List FiniteSummand → (ℝ → ℝ) → ℝ
  | [], f => f 0
  | X :: rest, f => ∑ x ∈ X.support, X.mass x * finiteSumEventMass rest (fun y => f (x + y))

theorem finiteSumEventMass_const (L : List FiniteSummand) (c : ℝ) :
    finiteSumEventMass L (fun _ => c) = c := by
  induction L with
  | nil => rfl
  | cons X rest ih => simp only [finiteSumEventMass, ih, ← Finset.sum_mul, X.mass_sum, one_mul]

theorem finiteSumEventMass_mono (L : List FiniteSummand) (f g : ℝ → ℝ)
    (hfg : ∀ x, lowerSum L ≤ x → x ≤ upperSum L → f x ≤ g x) :
    finiteSumEventMass L f ≤ finiteSumEventMass L g := by
  induction L generalizing f g with
  | nil => exact hfg 0 (by simp [lowerSum]) (by simp [upperSum])
  | cons X rest ih =>
    apply Finset.sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (X.mass_nonneg x hx)
    apply ih
    intro y hyl hyu
    apply hfg
    · change X.lower + lowerSum rest ≤ x + y
      linarith [(X.support_bounds x hx).1]
    · change x + y ≤ X.upper + upperSum rest
      linarith [(X.support_bounds x hx).2]

theorem finiteSumEventMass_interval (L : List FiniteSummand) (a b : ℝ) :
    finiteSumEventMass L (fun x => if a ≤ x ∧ x ≤ b then 1 else 0) = intervalMass L a b := by
  induction L generalizing a b with
  | nil => rfl
  | cons X rest ih =>
    change (∑ x ∈ X.support, X.mass x *
      finiteSumEventMass rest (fun y => if a ≤ x + y ∧ x + y ≤ b then 1 else 0)) = _
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    have he (y : ℝ) : (a ≤ x + y ∧ x + y ≤ b) ↔ (a - x ≤ y ∧ y ≤ b - x) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp_rw [he]
    exact ih (a - x) (b - x)

/-- Periodic or arbitrary separated interval targets: a globally small
pivot range meets at most one target interval. For every fixed translation,
the hit mass is at most the product of the individual atom caps. -/
theorem finite_tower_periodic {ι : Type*} (L : List FiniteSummand) (a b : ι → ℝ)
    {δ gap : ℝ} (hδ : 0 ≤ δ) (hgap : 0 < gap)
    (hlen : ∀ i, b i - a i ≤ δ)
    (hsep : ∀ i j, i ≠ j → b i + gap ≤ a j ∨ b j + gap ≤ a i)
    (hshort : ShortAtEveryPivot L δ) (hwidth : widthSum L < gap) (σ : ℝ) :
    finiteSumEventMass L
      (fun x => if σ + x ∈ ⋃ i, Set.Icc (a i) (b i) then 1 else 0) ≤ pivotCapProduct L := by
  let lo := σ + lowerSum L
  let hi := σ + upperSum L
  have hwidth' : hi - lo < gap := by
    dsimp [lo, hi]
    rw [widthSum_eq] at hwidth
    linarith
  by_cases hex : ∃ i, lo ≤ b i ∧ a i ≤ hi
  · obtain ⟨i, hi0, hi1⟩ := hex
    have hunique (j : ι) (hj0 : lo ≤ b j) (hj1 : a j ≤ hi) : j = i := by
      by_contra hji
      rcases hsep j i hji with h1 | h2 <;> linarith
    have hcompare := finiteSumEventMass_mono L
      (fun x => if σ + x ∈ ⋃ j, Set.Icc (a j) (b j) then 1 else 0)
      (fun x => if a i - σ ≤ x ∧ x ≤ a i - σ + δ then 1 else 0) ?_
    · rw [finiteSumEventMass_interval] at hcompare
      exact hcompare.trans (intervalMass_le_pivotCapProduct L hδ hshort (a i - σ))
    · intro x hxl hxu
      by_cases hx : σ + x ∈ ⋃ j, Set.Icc (a j) (b j)
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
        have hji : j = i := hunique j (by dsimp [lo]; linarith [hj.2])
          (by dsimp [hi]; linarith [hj.1])
        subst j
        have hinterval : a i - σ ≤ x ∧ x ≤ a i - σ + δ := by
          constructor <;> linarith [hj.1, hj.2, hlen i]
        simp [hx, hinterval]
      · simp only [hx, ↓reduceIte]
        split <;> norm_num
  · have hcompare := finiteSumEventMass_mono L
      (fun x => if σ + x ∈ ⋃ i, Set.Icc (a i) (b i) then 1 else 0)
      (fun _ => 0) ?_
    · rw [finiteSumEventMass_const] at hcompare
      exact hcompare.trans (pivotCapProduct_nonneg L)
    · intro x hxl hxu
      have hx : σ + x ∉ ⋃ i, Set.Icc (a i) (b i) := by
        intro h
        obtain ⟨i, hiI⟩ := Set.mem_iUnion.mp h
        exact hex ⟨i, by dsimp [lo]; linarith [hiI.2], by dsimp [hi]; linarith [hiI.1]⟩
      simp [hx]

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.intervalMass_le_pivotCapProduct
#print axioms LambertDigits.Foundations.Entropy.intervalMass_le_pivotCapProduct
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.finite_tower_periodic
#print axioms LambertDigits.Foundations.Entropy.finite_tower_periodic
