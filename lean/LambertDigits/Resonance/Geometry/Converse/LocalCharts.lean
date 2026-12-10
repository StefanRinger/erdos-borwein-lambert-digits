import LambertDigits.Resonance.Geometry.Converse.IntervalTower
import LambertDigits.Resonance.Geometry.Converse.ChartsWeights

/-!
# Literal power-coefficient intervals and weighted card atoms

The target is the ordinary digit word of the actual signed scaled sum.
The gap argument, true mantissa count and fixed-card exchange are composed
on the same prefix class. The bound has the paper's form Lambda*n/f.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology

namespace LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def placePower (a α : ℝ) (e : ℤ → ℤ) (j₀ : ℤ) {Δ : ℕ}
    (index : ι → Fin Δ) (u : ι) : ℝ :=
  powerMantissaValue a α e (j₀ + ((index u : ℕ) : ℤ))

theorem card_placePower_interval_le
    (a α : ℝ) (e : ℤ → ℤ) (j₀ : ℤ) {Δ : ℕ}
    (index : ι → Fin Δ) (hinj : Function.Injective index) (u v : ℝ) :
    (((univ : Finset ι).filter
      (fun i => u ≤ placePower a α e j₀ index i ∧ placePower a α e j₀ index i ≤ v)).card : ℝ) ≤
      powerMantissaCount a α e j₀ Δ u v := by
  let A := (univ : Finset ι).filter
    (fun i => u ≤ placePower a α e j₀ index i ∧ placePower a α e j₀ index i ≤ v)
  have hidx : Function.Injective (fun i : ι => (index i : ℕ)) := by
    intro i j hij
    exact hinj (Fin.ext hij)
  have hsub : A.image (fun i => (index i : ℕ)) ⊆
      (range Δ).filter (fun h : ℕ =>
        u ≤ powerMantissaValue a α e (j₀ + (h : ℤ)) ∧
          powerMantissaValue a α e (j₀ + (h : ℤ)) ≤ v) := by
    intro h hh
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hh
    exact mem_filter.mpr ⟨mem_range.mpr (index i).isLt, (mem_filter.mp hi).2⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hidx] at hc
  unfold powerMantissaCount
  exact_mod_cast hc

theorem conditional_signed_word_atom_le
    {B : ℕ} (hB : 0 < B) (L : ℕ) (c : Fin (B ^ L))
    (s : Finset ι) (σ₀ : Equiv.Perm ι) (r : ι) (hr : r ∉ s)
    (p : ι → ι → ℝ) (hp : ∀ u q, 0 ≤ p u q)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (htotal : 0 < ∑ σ ∈ prefixPerms s σ₀, assignmentWeight p σ)
    (hpair : fixedCardComparison s σ₀ r p Λ)
    (a α : ℝ) (e : ℤ → ℤ) (j₀ : ℤ) {Δ : ℕ}
    (index : ι → Fin Δ) (hinj : Function.Injective index)
    (δ ρmin scale γ base H τ : ℝ) (hscale : 0 < scale) (hγ : γ ≠ 0)
    (hgap : H + τ < 1 / |γ| - (1 / (B : ℝ) ^ L) / |γ|)
    (hvalues : ∀ u ∈ availableLabels s σ₀,
      0 ≤ scale * placePower a α e j₀ index u ∧
        scale * placePower a α e j₀ index u ≤ H)
    (tail : Equiv.Perm ι → ℝ)
    (htail : ∀ σ ∈ prefixPerms s σ₀, 0 ≤ tail σ ∧ tail σ ≤ τ)
    (hwidth : ((1 / (B : ℝ) ^ L) / |γ| + τ) / scale ≤ ρmin * Real.log a * δ)
    (hcount : ∀ u v : ℝ, v - u ≤ ρmin * Real.log a * δ →
      powerMantissaCount a α e j₀ Δ u v ≤ 4 * (Δ : ℝ) * δ) :
    (∑ σ ∈ (prefixPerms s σ₀).filter (fun σ =>
      wordCodeFin hB L (γ * (base + scale * placePower a α e j₀ index (σ r) + tail σ)) = c),
        assignmentWeight p σ) /
      (∑ σ ∈ prefixPerms s σ₀, assignmentWeight p σ) ≤
        Λ * (4 * (Δ : ℝ) * δ) / (availableLabels s σ₀).card := by
  let event : Equiv.Perm ι → Prop := fun σ =>
    wordCodeFin hB L (γ * (base + scale * placePower a α e j₀ index (σ r) + tail σ)) = c
  let domain : Equiv.Perm ι → Prop := fun σ => σ ∈ prefixPerms s σ₀ ∧ event σ
  obtain ⟨u, hu⟩ := scaled_word_tower_pivot_in_one_interval hB L c hγ domain
    (fun σ => scale * placePower a α e j₀ index (σ r)) tail base H τ hgap
    (fun σ hσ => hvalues (σ r) (rank_mem_available hr hσ.1))
    (fun σ hσ => htail σ hσ.1) (fun σ hσ => hσ.2)
  let v : ℝ := u + ((1 / (B : ℝ) ^ L) / |γ| + τ)
  let A := (univ : Finset ι).filter
    (fun i => u / scale ≤ placePower a α e j₀ index i ∧
      placePower a α e j₀ index i ≤ v / scale)
  have hcard : (A.card : ℝ) ≤ 4 * (Δ : ℝ) * δ := by
    exact (card_placePower_interval_le a α e j₀ index hinj (u / scale) (v / scale)).trans
      (hcount (u / scale) (v / scale) (by
        have he : v / scale - u / scale = ((1 / (B : ℝ) ^ L) / |γ| + τ) / scale := by
          dsimp only [v]
          ring
        rw [he]
        exact hwidth))
  have hsub : (prefixPerms s σ₀).filter event ⊆ placementEvent s σ₀ r A := by
    intro σ hσ
    obtain ⟨hpre, hevent⟩ := mem_filter.mp hσ
    obtain ⟨hlo, hhi⟩ := hu σ ⟨hpre, hevent⟩
    apply mem_filter.mpr
    refine ⟨hpre, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · exact (div_le_iff₀ hscale).mpr (by nlinarith)
    · exact (le_div_iff₀ hscale).mpr (by nlinarith)
  have hmass : (∑ σ ∈ (prefixPerms s σ₀).filter event, assignmentWeight p σ) ≤
      ∑ σ ∈ placementEvent s σ₀ r A, assignmentWeight p σ :=
    sum_le_sum_of_subset_of_nonneg hsub (fun σ _ _ => assignmentWeight_nonneg p hp σ)
  have hx := (div_le_div_of_nonneg_right hmass htotal.le).trans
    (exchange_conditional s σ₀ r hr A p hp Λ hΛ htotal hpair)
  exact hx.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcard (by linarith)) (Nat.cast_nonneg _))

/-- All power-interval bounds required by the preceding concrete word atom
hold at the same sufficiently large cell lengths, uniformly in its data. -/
theorem power_bound_for_card_atoms {a α κ c₀ : ℝ}
    (ha : 1 < a) (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|) :
    ∀ᶠ Δ : ℕ in atTop, ∀ j₀ : ℤ, ∀ e : ℤ → ℤ, ∀ ρmin : ℝ,
      0 < ρmin →
      (∀ h ∈ range Δ, ρmin ≤ powerMantissaValue a α e (j₀ + (h : ℤ))) →
      ∀ u v : ℝ, v - u ≤ ρmin * Real.log a * cellWidth κ Δ →
        powerMantissaCount a α e j₀ Δ u v ≤ 4 * (Δ : ℝ) * cellWidth κ Δ := by
  filter_upwards [power_intervals_of_width ha hκ hc₀ htype] with Δ hΔ
  intro j₀ e ρmin hρ hvalues u v hwidth
  exact hΔ j₀ e ρmin u v hρ hvalues hwidth

#print axioms card_placePower_interval_le
#print axioms conditional_signed_word_atom_le
#print axioms power_bound_for_card_atoms

/-- The actual Poisson card weight, actual integer height and true signed
digit word satisfy the local bound.  Both the pair comparison and the
mantissa count have been discharged; only the deterministic geometry of
the selected pivot and its lower tail remains in the hypotheses. -/
theorem conditional_paper_word_atom_eventually
    {a α κ c₀ : ℝ} (ha : 1 < a) (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|)
    {B : ℕ} (hB : 0 < B) (L : ℕ) (c : Fin (B ^ L))
    (s : Finset ι) (σ₀ : Equiv.Perm ι) (r : ι) (hr : r ∉ s)
    {μ b : ℝ} (hμ : 36 ≤ μ) (vbar : ℤ) (q : ι → ℤ)
    (γ base H τ : ℝ) (hγ : γ ≠ 0)
    (hgap : H + τ < 1 / |γ| - (1 / (B : ℝ) ^ L) / |γ|)
    (tail : Equiv.Perm ι → ℝ)
    (htail : ∀ σ ∈ prefixPerms s σ₀, 0 ≤ tail σ ∧ tail σ ≤ τ) :
    ∀ᶠ Δ : ℕ in atTop, ∀ j₀ : ℤ, ∀ e : ℤ → ℤ, ∀ ρmin : ℝ,
      0 < ρmin →
      (∀ h ∈ range Δ, ρmin ≤ powerMantissaValue a α e (j₀ + (h : ℤ))) →
      ∀ index : ι → Fin Δ, Function.Injective index →
      (∀ u ∈ availableLabels s σ₀,
        InPaperCell α μ b (poissonCellHeight μ) vbar
          (j₀ + ((index u : ℕ) : ℤ))) →
      (∀ d, d ∉ s → b - 2 * (poissonCellHeight μ : ℝ) ≤ (q d : ℝ) ∧
        (q d : ℝ) ≤ b + (poissonCellHeight μ : ℝ)) →
      (0 < ∑ σ ∈ prefixPerms s σ₀,
        assignmentWeight (paperCardWeight μ α vbar
          (fun u => j₀ + ((index u : ℕ) : ℤ)) q) σ) →
      (∀ u ∈ availableLabels s σ₀,
        0 ≤ a ^ (q r) * placePower a α e j₀ index u ∧
        a ^ (q r) * placePower a α e j₀ index u ≤ H) →
      ((1 / (B : ℝ) ^ L) / |γ| + τ) / a ^ (q r) ≤
        ρmin * Real.log a * cellWidth κ Δ →
      (∑ σ ∈ (prefixPerms s σ₀).filter (fun σ =>
        wordCodeFin hB L
          (γ * (base + a ^ (q r) * placePower a α e j₀ index (σ r) + tail σ)) = c),
        assignmentWeight (paperCardWeight μ α vbar
          (fun u => j₀ + ((index u : ℕ) : ℤ)) q) σ) /
        (∑ σ ∈ prefixPerms s σ₀,
          assignmentWeight (paperCardWeight μ α vbar
            (fun u => j₀ + ((index u : ℕ) : ℤ)) q) σ) ≤
          Real.exp 7 * (4 * (Δ : ℝ) * cellWidth κ Δ) /
            (availableLabels s σ₀).card := by
  filter_upwards [power_bound_for_card_atoms ha hκ hc₀ htype] with Δ hΔ
  intro j₀ e ρmin hρ hρall index hinj hcell hcards htotal hvalues hwidth
  exact conditional_signed_word_atom_le hB L c s σ₀ r hr
    (paperCardWeight μ α vbar (fun u => j₀ + ((index u : ℕ) : ℤ)) q)
    (fun _ _ => integerPoissonWeight_nonneg (by linarith) _)
    (Real.exp 7) (Real.one_le_exp (by norm_num)) htotal
    (fixedCardComparison_of_paper_cell hμ vbar _ q s σ₀ r hr hcell hcards)
    a α e j₀ index hinj (cellWidth κ Δ) ρmin (a ^ (q r)) γ base H τ
    (zpow_pos (by linarith : 0 < a) _) hγ hgap hvalues tail htail hwidth
    (hΔ j₀ e ρmin hρ hρall)

#print axioms conditional_paper_word_atom_eventually

end LambertDigits.Resonance.Geometry.Converse
