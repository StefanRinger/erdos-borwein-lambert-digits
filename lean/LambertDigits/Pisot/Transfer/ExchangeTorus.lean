import LambertDigits.Pisot.Transfer.ExchangeTorusTargets
import LambertDigits.Resonance.Geometry.Converse.TowerAtoms

/-! # The local exchange construction for actual torus cube words

The existing mantissa counting and fixed chart comparison are used
unchanged. Only the periodic digit targets are replaced by the torus
targets proved in Lemma.
-/

noncomputable section
open Finset Filter LambertDigits.Pisot.Geometry LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Pisot.Transfer

/-- The geometric constants are constructed from the actual torus targets. -/
structure CubeExchangeGeometry {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (β : ℝ) (v : Fin q → ℝ) (J : ℕ) (hJ : 0 < J) where
  width : ℝ
  gap : ℝ
  width_pos : 0 < width
  gap_pos : 0 < gap
  isolate : ∀ (ell : ℕ), 1 ≤ ell → ∀ θ outer : Fin q → ℝ,
    ∀ word : Fin ell → Fin q → Fin J,
    ∀ (Ω : Type), ∀ P : Ω → Prop, ∀ pivot rest : Ω → ℝ,
    ∀ γ base H τ : ℝ, γ ≠ 0 → H + τ < gap / |γ| →
    (∀ ω, P ω → 0 ≤ pivot ω ∧ pivot ω ≤ H) →
    (∀ ω, P ω → 0 ≤ rest ω ∧ rest ω ≤ τ) →
    (∀ ω, P ω → cubeItinerary A J hJ θ
      (torusQuotient (outer + (γ * (base + pivot ω + rest ω)) • v)) ell 0 = word) →
    ∃ u : ℝ, ∀ ω, P ω →
      u ≤ pivot ω ∧ pivot ω ≤ u + ((width / β ^ ell) / |γ| + τ)

def cubeExchangeGeometry {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (β : ℝ) (hβ : 1 < β) (v : Fin q → ℝ) (hv0 : v ≠ 0)
    (hv : realMatrixMap A v = β • v) (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1 / 4) :
    CubeExchangeGeometry A β v J hJ := Classical.choice (by
  obtain ⟨CT, gap, hCT, hgap, h⟩ := cube_pivot_isolation A β hβ v hv0 hv J hJ hgrid
  exact ⟨⟨CT, gap, hCT, hgap, h⟩⟩)

/-- The actual permutation-weighted word atom with a fixed outer vector. -/
theorem conditional_cube_atom_le {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ}
    {β : ℝ} {v : Fin q → ℝ} {J : ℕ} {hJ : 0 < J}
    (G : CubeExchangeGeometry A β v J hJ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (ell : ℕ) (hell : 1 ≤ ell) (θ outer : Fin q → ℝ)
    (word : Fin ell → Fin q → Fin J)
    (s : Finset ι) (σ₀ : Equiv.Perm ι) (r : ι) (hr : r ∉ s)
    (p : ι → ι → ℝ) (hp : ∀ u t, 0 ≤ p u t)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (htotal : 0 < ∑ σ ∈ prefixPerms s σ₀, assignmentWeight p σ)
    (hpair : fixedCardComparison s σ₀ r p Λ)
    (a α : ℝ) (e : ℤ → ℤ) (j₀ : ℤ) {Δ : ℕ}
    (index : ι → Fin Δ) (hinj : Function.Injective index)
    (δ ρmin scale γ base H τ : ℝ) (hscale : 0 < scale) (hγ : γ ≠ 0)
    (hgap : H + τ < G.gap / |γ|)
    (hvalues : ∀ u ∈ availableLabels s σ₀,
      0 ≤ scale * placePower a α e j₀ index u ∧
        scale * placePower a α e j₀ index u ≤ H)
    (tail : Equiv.Perm ι → ℝ)
    (htail : ∀ σ ∈ prefixPerms s σ₀, 0 ≤ tail σ ∧ tail σ ≤ τ)
    (hwidth : ((G.width / β ^ ell) / |γ| + τ) / scale ≤ ρmin * Real.log a * δ)
    (hcount : ∀ u t : ℝ, t - u ≤ ρmin * Real.log a * δ →
      powerMantissaCount a α e j₀ Δ u t ≤ 4 * (Δ : ℝ) * δ) :
    (∑ σ ∈ (prefixPerms s σ₀).filter (fun σ =>
      cubeItinerary A J hJ θ (torusQuotient
        (outer + (γ * (base + scale * placePower a α e j₀ index (σ r) + tail σ)) • v))
          ell 0 = word), assignmentWeight p σ) /
      (∑ σ ∈ prefixPerms s σ₀, assignmentWeight p σ) ≤
        Λ * (4 * (Δ : ℝ) * δ) / (availableLabels s σ₀).card := by
  let event : Equiv.Perm ι → Prop := fun σ =>
    cubeItinerary A J hJ θ (torusQuotient
      (outer + (γ * (base + scale * placePower a α e j₀ index (σ r) + tail σ)) • v)) ell 0 = word
  let domain : Equiv.Perm ι → Prop := fun σ => σ ∈ prefixPerms s σ₀ ∧ event σ
  obtain ⟨u, hu⟩ := G.isolate ell hell θ outer word (Equiv.Perm ι) domain
    (fun σ => scale * placePower a α e j₀ index (σ r)) tail γ base H τ hγ hgap
    (fun σ hσ => hvalues (σ r) (rank_mem_available hr hσ.1))
    (fun σ hσ => htail σ hσ.1) (fun σ hσ => hσ.2)
  let t : ℝ := u + ((G.width / β ^ ell) / |γ| + τ)
  let places := (univ : Finset ι).filter (fun i =>
    u / scale ≤ placePower a α e j₀ index i ∧ placePower a α e j₀ index i ≤ t / scale)
  have hcard : (places.card : ℝ) ≤ 4 * (Δ : ℝ) * δ := by
    apply (card_placePower_interval_le a α e j₀ index hinj (u / scale) (t / scale)).trans
    apply hcount
    have heq : t / scale - u / scale = ((G.width / β ^ ell) / |γ| + τ) / scale := by
      dsimp only [t]
      ring
    rw [heq]
    exact hwidth
  have hsub : (prefixPerms s σ₀).filter event ⊆ placementEvent s σ₀ r places := by
    intro σ hσ
    obtain ⟨hpre, hevent⟩ := mem_filter.mp hσ
    obtain ⟨hlo, hhi⟩ := hu σ ⟨hpre, hevent⟩
    apply mem_filter.mpr
    refine ⟨hpre, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · exact (div_le_iff₀ hscale).mpr (by nlinarith)
    · exact (le_div_iff₀ hscale).mpr (by nlinarith)
  have hmass : (∑ σ ∈ (prefixPerms s σ₀).filter event, assignmentWeight p σ) ≤
      ∑ σ ∈ placementEvent s σ₀ r places, assignmentWeight p σ :=
    sum_le_sum_of_subset_of_nonneg hsub (fun σ _ _ => assignmentWeight_nonneg p hp σ)
  have hx := (div_le_div_of_nonneg_right hmass htotal.le).trans
    (exchange_conditional s σ₀ r hr places p hp Λ hΛ htotal hpair)
  exact hx.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcard (by linarith)) (Nat.cast_nonneg _))

/-- The paper's actual Poisson weight and finite-type mantissa theorem,
with the true cube word and an arbitrary fixed contracting contribution. -/
theorem conditional_pisot_cube_atom_eventually {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ} {J : ℕ} {hJ : 0 < J}
    (G : CubeExchangeGeometry A β v J hJ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {a α κ c₀ : ℝ} (ha : 1 < a) (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|)
    (ell : ℕ) (hell : 1 ≤ ell) (θ outer : Fin q → ℝ)
    (word : Fin ell → Fin q → Fin J)
    (s : Finset ι) (σ₀ : Equiv.Perm ι) (r : ι) (hr : r ∉ s)
    {μ b : ℝ} (hμ : 36 ≤ μ) (vbar : ℤ) (height : ι → ℤ)
    (γ base H τ : ℝ) (hγ : γ ≠ 0) (hgap : H + τ < G.gap / |γ|)
    (tail : Equiv.Perm ι → ℝ)
    (htail : ∀ σ ∈ prefixPerms s σ₀, 0 ≤ tail σ ∧ tail σ ≤ τ) :
    ∀ᶠ Δ : ℕ in atTop, ∀ j₀ : ℤ, ∀ e : ℤ → ℤ, ∀ ρmin : ℝ,
      0 < ρmin →
      (∀ h ∈ range Δ, ρmin ≤ powerMantissaValue a α e (j₀ + (h : ℤ))) →
      ∀ index : ι → Fin Δ, Function.Injective index →
      (∀ u ∈ availableLabels s σ₀,
        InPaperCell α μ b (poissonCellHeight μ) vbar (j₀ + ((index u : ℕ) : ℤ))) →
      (∀ d, d ∉ s → b - 2 * (poissonCellHeight μ : ℝ) ≤ (height d : ℝ) ∧
        (height d : ℝ) ≤ b + (poissonCellHeight μ : ℝ)) →
      (0 < ∑ σ ∈ prefixPerms s σ₀, assignmentWeight
        (paperCardWeight μ α vbar (fun u => j₀ + ((index u : ℕ) : ℤ)) height) σ) →
      (∀ u ∈ availableLabels s σ₀,
        0 ≤ a ^ (height r) * placePower a α e j₀ index u ∧
        a ^ (height r) * placePower a α e j₀ index u ≤ H) →
      ((G.width / β ^ ell) / |γ| + τ) / a ^ (height r) ≤
        ρmin * Real.log a * cellWidth κ Δ →
      (∑ σ ∈ (prefixPerms s σ₀).filter (fun σ =>
        cubeItinerary A J hJ θ (torusQuotient
          (outer + (γ * (base + a ^ (height r) * placePower a α e j₀ index (σ r) + tail σ)) • v))
          ell 0 = word), assignmentWeight
            (paperCardWeight μ α vbar (fun u => j₀ + ((index u : ℕ) : ℤ)) height) σ) /
        (∑ σ ∈ prefixPerms s σ₀, assignmentWeight
          (paperCardWeight μ α vbar (fun u => j₀ + ((index u : ℕ) : ℤ)) height) σ) ≤
          Real.exp 7 * (4 * (Δ : ℝ) * cellWidth κ Δ) / (availableLabels s σ₀).card := by
  filter_upwards [power_bound_for_card_atoms ha hκ hc₀ htype] with Δ hΔ
  intro j₀ e ρmin hρ hρall index hinj hcell hcards htotal hvalues hwidth
  exact conditional_cube_atom_le G ell hell θ outer word s σ₀ r hr
    (paperCardWeight μ α vbar (fun u => j₀ + ((index u : ℕ) : ℤ)) height)
    (fun _ _ => integerPoissonWeight_nonneg (by linarith) _)
    (Real.exp 7) (Real.one_le_exp (by norm_num)) htotal
    (fixedCardComparison_of_paper_cell hμ vbar _ height s σ₀ r hr hcell hcards)
    a α e j₀ index hinj (cellWidth κ Δ) ρmin (a ^ (height r)) γ base H τ
    (zpow_pos (by linarith : 0 < a) _) hγ hgap hvalues tail htail hwidth
    (hΔ j₀ e ρmin hρ hρall)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.cubeExchangeGeometry
#print axioms LambertDigits.Pisot.Transfer.conditional_pisot_cube_atom_eventually
