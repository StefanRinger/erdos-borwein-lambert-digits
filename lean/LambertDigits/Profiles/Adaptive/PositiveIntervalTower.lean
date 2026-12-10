import LambertDigits.Foundations.Canonical.Foundations_Entropy.TowerFinite

/-! # A finite tower from interval concentration of the genuine coordinates

The the corresponding statement profile image can have plateaus. This adapter uses the proved mass
of each small interval, without strengthening it to separated profile values.
The convolution and its finite product measure are the existing ones.
-/
noncomputable section
open Finset LambertDigits.Digits.Foundation.Pivot LambertDigits.Foundations.Entropy
open scoped Classical

namespace LambertDigits.Profiles.Adaptive.PositiveTower

/-- Paper: lem:tower (Lemma F.13), the actual concentration function
of one finite coordinate at a prescribed interval length. -/
def IntervalConcentration (X : FiniteSummand) (q θ : ℝ) : Prop :=
  ∀ a : ℝ, (∑ x ∈ X.support.filter (fun x => a ≤ x ∧ x ≤ a+q), X.mass x) ≤ θ

/-- Paper: lem:tower (Lemma F.13), decreasing the tested interval
length preserves its mass cap. -/
theorem intervalConcentrationMono {X : FiniteSummand} {q r θ : ℝ}
    (h : IntervalConcentration X q θ) (hr : r ≤ q) :
    IntervalConcentration X r θ := by
  intro a
  apply le_trans _ (h a)
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hxS,hxa,hxr⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxS,hxa,by linarith⟩
  · intro x hx _
    exact X.mass_nonneg x (mem_filter.mp hx).1

/-- Paper: lem:tower (Lemma F.13), the finite single-site condition
at successive coordinates, including the complete later-coordinate range. -/
def IntervalConcentrationChain : List FiniteSummand → ℝ → Prop
  | [], _ => True
  | X :: rest, δ =>
      IntervalConcentration X (δ+widthSum rest) X.cap ∧
        IntervalConcentrationChain rest δ

/-- Paper: lem:tower (Lemma F.13), the exact product cap for the
actual finite independent convolution from one-coordinate interval masses. -/
theorem intervalMassLeConcentrationProduct (L : List FiniteSummand) {δ : ℝ}
    (hδ : 0 ≤ δ) (hchain : IntervalConcentrationChain L δ) (a : ℝ) :
    intervalMass L a (a+δ) ≤ pivotCapProduct L := by
  induction L generalizing a with
  | nil => simp only [intervalMass,pivotCapProduct,List.map_nil,List.prod_nil]; split <;> norm_num
  | cons X rest ih =>
    obtain ⟨hfirst,hrest⟩ := hchain
    let lo := a-upperSum rest
    let hi := a+δ-lowerSum rest
    let S := X.support.filter (fun x => lo ≤ x ∧ x ≤ hi)
    have hwidth : hi = lo+(δ+widthSum rest) := by
      dsimp [lo,hi]
      rw [widthSum_eq]
      ring
    have hlocal : (∑ x ∈ S, X.mass x) ≤ X.cap := by
      simpa only [S,hwidth] using hfirst lo
    have hrestrict : intervalMass (X :: rest) a (a+δ) =
        ∑ x ∈ S, X.mass x * intervalMass rest (a-x) (a+δ-x) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro x hx hnot
      have hout : ¬(lo ≤ x ∧ x ≤ hi) := by
        simpa only [S,mem_filter,hx,true_and] using hnot
      have hzero : intervalMass rest (a-x) (a+δ-x) = 0 := by
        apply intervalMass_eq_zero_of_disjoint
        dsimp [lo,hi] at hout
        by_cases hleft : a-upperSum rest ≤ x
        · have hright : a+δ-lowerSum rest < x := lt_of_not_ge (fun h => hout ⟨hleft,h⟩)
          exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rw [hzero,mul_zero]
    rw [hrestrict]
    calc
      _ ≤ ∑ x ∈ S, X.mass x * pivotCapProduct rest := by
        apply sum_le_sum
        intro x hx
        apply mul_le_mul_of_nonneg_left _ (X.mass_nonneg x (mem_filter.mp hx).1)
        convert ih hrest (a-x) using 1
        congr 1
        ring
      _ = (∑ x ∈ S, X.mass x)*pivotCapProduct rest := (sum_mul _ _ _).symm
      _ ≤ X.cap*pivotCapProduct rest :=
        mul_le_mul_of_nonneg_right hlocal (pivotCapProduct_nonneg rest)
      _ = pivotCapProduct (X :: rest) := by simp [pivotCapProduct]

/-- Paper: lem:tower (Lemma F.13), the interval-concentration tower
for every fixed translation and arbitrary separated target intervals. -/
theorem finiteIntervalTowerPeriodic {ι : Type*} (L : List FiniteSummand) (a b : ι → ℝ)
    {δ gap : ℝ} (hδ : 0 ≤ δ) (hgap : 0 < gap)
    (hlen : ∀ i, b i - a i ≤ δ)
    (hsep : ∀ i j, i ≠ j → b i + gap ≤ a j ∨ b j + gap ≤ a i)
    (hchain : IntervalConcentrationChain L δ) (hwidth : widthSum L < gap) (σ : ℝ) :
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
      exact hcompare.trans (intervalMassLeConcentrationProduct L hδ hchain (a i - σ))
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

end LambertDigits.Profiles.Adaptive.PositiveTower

#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.intervalMassLeConcentrationProduct
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.finiteIntervalTowerPeriodic
