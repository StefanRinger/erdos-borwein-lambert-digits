import LambertDigits.Pisot.Transfer.TargetIntervals

/-! # Isolating torus targets for the multiplicative exchange construction

The expanding variable is scalar. The entire contracting part is an
arbitrary fixed external vector. The target intervals are the actual
shifted cube itineraries from Lemma.
-/

noncomputable section
open Finset LambertDigits.Pisot.Geometry
open scoped Classical

namespace LambertDigits.Pisot.Transfer

/-- The whole pivot-plus-tail range is shorter than the actual target gap. -/
theorem pivot_in_separated_interval_of_total_lt {Ω ι : Type*}
    (P : Ω → Prop) (pivot rest : Ω → ℝ) (a b : ι → ℝ)
    (base width gap H τ : ℝ)
    (hlen : ∀ i, b i - a i ≤ width)
    (hsep : ∀ i j, i ≠ j → b i + gap ≤ a j ∨ b j + gap ≤ a i)
    (hgap : H + τ < gap)
    (hpivot : ∀ ω, P ω → 0 ≤ pivot ω ∧ pivot ω ≤ H)
    (hrest : ∀ ω, P ω → 0 ≤ rest ω ∧ rest ω ≤ τ)
    (htarget : ∀ ω, P ω → base + pivot ω + rest ω ∈ ⋃ i, Set.Icc (a i) (b i)) :
    ∃ u : ℝ, ∀ ω, P ω → u ≤ pivot ω ∧ pivot ω ≤ u + (width + τ) := by
  by_cases hex : ∃ ω, P ω
  · obtain ⟨ω₀, hω₀⟩ := hex
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (htarget ω₀ hω₀)
    refine ⟨a i - base - τ, ?_⟩
    intro ω hω
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (htarget ω hω)
    have heq : i = j := by
      by_contra hne
      rcases hsep i j hne with hij | hji
      · linarith [(hpivot ω₀ hω₀).1, (hrest ω₀ hω₀).1, hi.2,
          (hpivot ω hω).2, (hrest ω hω).2, hj.1]
      · linarith [(hpivot ω₀ hω₀).2, (hrest ω₀ hω₀).2, hi.1,
          (hpivot ω hω).1, (hrest ω hω).1, hj.2]
    subst j
    constructor <;> linarith [(hrest ω hω).1, (hrest ω hω).2, hj.1, hj.2, hlen i]
  · exact ⟨0, fun ω hω => (hex ⟨ω, hω⟩).elim⟩

/-- Uniform geometry for every true word and every fixed outer vector.
Negative exceptional constants are normalized by reflection, as in the paper. -/
theorem cube_pivot_isolation {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (v : Fin q → ℝ) (hv0 : v ≠ 0) (hv : realMatrixMap A v = β • v)
    (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1 / 4) :
    ∃ CT gap : ℝ, 0 < CT ∧ 0 < gap ∧
      ∀ (ell : ℕ), 1 ≤ ell → ∀ θ outer : Fin q → ℝ,
      ∀ word : Fin ell → Fin q → Fin J,
      ∀ (Ω : Type), ∀ P : Ω → Prop, ∀ pivot rest : Ω → ℝ,
      ∀ γ base H τ : ℝ, γ ≠ 0 → H + τ < gap / |γ| →
      (∀ ω, P ω → 0 ≤ pivot ω ∧ pivot ω ≤ H) →
      (∀ ω, P ω → 0 ≤ rest ω ∧ rest ω ≤ τ) →
      (∀ ω, P ω → cubeItinerary A J hJ θ
        (torusQuotient (outer + (γ * (base + pivot ω + rest ω)) • v)) ell 0 = word) →
      ∃ u : ℝ, ∀ ω, P ω →
        u ≤ pivot ω ∧ pivot ω ≤ u + ((CT / β ^ ell) / |γ| + τ) := by
  obtain ⟨CT, gap, hCT, hgap, htargets⟩ := lemma_9_1_targets A β hβ v hv0 hv J hJ hgrid
  refine ⟨CT, gap, hCT, hgap, ?_⟩
  intro ell hell θ outer word Ω P pivot rest γ base H τ hγ hsmall hpivot hrest hword
  obtain ⟨I, _hI, a, b, hcover, hab, hsep⟩ := htargets ell hell θ outer word
  obtain ⟨a', b', hdivide, hab', hsep'⟩ := separated_intervals_divide a b
    (CT / β ^ ell) gap γ hγ (fun i => (hab i).1) (fun i => (hab i).2) hsep
  apply pivot_in_separated_interval_of_total_lt P pivot rest a' b'
    base ((CT / β ^ ell) / |γ|) (gap / |γ|) H τ
    (fun i => (hab' i).2) hsep' hsmall hpivot hrest
  intro ω hω
  apply (hdivide _).mp
  apply hcover
  exact hword ω hω

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.cube_pivot_isolation
