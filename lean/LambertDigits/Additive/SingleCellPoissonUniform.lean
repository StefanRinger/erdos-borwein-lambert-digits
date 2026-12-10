import LambertDigits.Additive.SingleCellPoissonMass

/-! # Uniform actual atom convergence over all genuine field parameters

The parameter type may be empty at invalid early scales.  The pullback
filter retains all original real scales and every genuine coupling at a
valid scale; no sequence or selected coupling is substituted in the result.
-/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Uniform actual characteristic errors imply uniform actual atom errors,
also when the genuine coupling type is available only eventually. -/
theorem singleCellAtomsUniform {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A : α → Type*} {S : α → Type} [∀ a, Fintype (S a)] {J k : α → ℕ}
    (F : ∀ a, A a → ReadField (S a) (J a) (k a))
    (β : ℝ) (hβ : 0 ≤ β) (hJ : ∀ᶠ a in l, 0 < J a)
    (hchar : ∀ theta ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ z : A a,
      singleCellPoissonError (F a z) β theta ≤ ε)
    (v : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ z : A a,
      |singleCellAtomMean (F a z) v-Real.exp (-β)*β^v/(Nat.factorial v : ℝ)| ≤ ε := by
  let lf : Filter (Sigma A) := Filter.comap Sigma.fst l
  have hJ' : ∀ᶠ z : Sigma A in lf, 0 < J z.1 := by
    apply Filter.eventually_comap.mpr
    filter_upwards [hJ] with a ha z hz
    simpa only [hz] using ha
  have hchar' (theta : ℝ) :
      Tendsto (fun z : Sigma A => singleCellPoissonError (F z.1 z.2) β theta) lf (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    apply Filter.eventually_comap.mpr
    filter_upwards [hchar theta (e/2) (by linarith)] with a ha z hz
    rcases z with ⟨a',z⟩
    dsimp only at hz ⊢
    subst a
    have hn : 0 ≤ singleCellPoissonError (F a' z) β theta :=
      LambertDigits.Poisson.Hits.window_error_family_nonneg _ _ _ _
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
    exact (ha z).trans_lt (by linarith)
  have hatom := singleCellAtomTendsto
    (fun z : Sigma A => F z.1 z.2) β hβ hJ' hchar' v
  have he := (Metric.tendsto_nhds.mp hatom) ε hε
  have hb := Filter.eventually_comap.mp he
  filter_upwards [hb] with a ha z
  have hh := ha (⟨a,z⟩ : Sigma A) rfl
  simpa only [Real.dist_eq] using hh.le

end LambertDigits.Additive
