import LambertDigits.Profiles.Adaptive.GaussianProduct

/-! # The two limits in the bounded-spread argument

No arithmetic or profile hypothesis is hidden in the limit interchange.
-/
noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Equation bounded:limit.
-/
theorem doubleLimitNorm
    (a : ℕ → ℂ) (trunc : ℕ → ℕ → ℂ) (p : ℕ → ℂ) (d : ℕ → ℝ) (L : ℝ)
    (htrunc : ∀ r, Tendsto (trunc r) atTop (𝓝 (p r)))
    (hp : Tendsto (fun r => ‖p r‖) atTop (𝓝 L))
    (hd : Tendsto d atTop (𝓝 0))
    (herror : ∀ r, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i : ℕ in atTop, |‖a i‖ - ‖trunc r i‖| ≤ ε + d r) :
    Tendsto (fun i => ‖a i‖) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmallD := hd.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
  have hsmallP := (Metric.tendsto_nhds.mp hp) (ε / 4) (by positivity)
  obtain ⟨r, hdr, hpr⟩ := (hsmallD.and hsmallP).exists
  have hsmallT := (Metric.tendsto_nhds.mp (htrunc r).norm) (ε / 4) (by positivity)
  filter_upwards [herror r (ε / 4) (by positivity), hsmallT] with i hi hti
  simp only [Real.dist_eq] at hpr hti ⊢
  have htriangle : |‖a i‖ - L| ≤
      |‖a i‖ - ‖trunc r i‖| + |‖trunc r i‖ - ‖p r‖| + |‖p r‖ - L| := by
    calc
      |‖a i‖ - L| = |(‖a i‖ - ‖trunc r i‖) +
          (‖trunc r i‖ - ‖p r‖) + (‖p r‖ - L)| := by congr 1; ring
      _ ≤ |‖a i‖ - ‖trunc r i‖| + |‖trunc r i‖ - ‖p r‖| + |‖p r‖ - L| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Paper: prop:bounded (Proposition F.33), Equation bounded:limit.
-/
theorem doubleLimitProduct
    {B : ℕ} (hB : 2 ≤ B) (C : ℝ)
    (a : ℕ → ℂ) (trunc : ℕ → ℕ → ℂ) (p F : ℕ → ℂ)
    (hF : Multipliable F)
    (hprodukt : ∀ r, p r = ∏ j ∈ range r, F j)
    (htrunc : ∀ r, Tendsto (trunc r) atTop (𝓝 (p r)))
    (herror : ∀ r, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i : ℕ in atTop, |‖a i‖ - ‖trunc r i‖| ≤ ε + C / (B : ℝ) ^ r) :
    Tendsto (fun i => ‖a i‖) atTop (𝓝 (∏' j, ‖F j‖)) := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hd : Tendsto (fun r : ℕ => C / (B : ℝ) ^ r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hBr)
  have hp : Tendsto (fun r => ‖p r‖) atTop (𝓝 (∏' j, ‖F j‖)) := by
    simpa only [hprodukt, hF.norm_tprod] using hF.tendsto_prod_tprod_nat.norm
  exact doubleLimitNorm a trunc p (fun r => C / (B : ℝ) ^ r)
    (∏' j, ‖F j‖) htrunc hp hd herror

/-- Paper: prop:bounded (Proposition F.33), Equation bounded:limit.
-/
theorem doubleLimitWeylContradiction
    {B : ℕ} (hB : 2 ≤ B) (C : ℝ)
    (a : ℕ → ℂ) (trunc : ℕ → ℕ → ℂ) (p F : ℕ → ℂ)
    (hF : Multipliable F) (hpositiv : 0 < ∏' j, ‖F j‖)
    (hprodukt : ∀ r, p r = ∏ j ∈ range r, F j)
    (htrunc : ∀ r, Tendsto (trunc r) atTop (𝓝 (p r)))
    (herror : ∀ r, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i : ℕ in atTop, |‖a i‖ - ‖trunc r i‖| ≤ ε + C / (B : ℝ) ^ r) :
    ¬ Tendsto a atTop (𝓝 0) := by
  intro hweyl
  have hp := doubleLimitProduct hB C a trunc p F hF hprodukt htrunc herror
  have hz : Tendsto (fun i => ‖a i‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hweyl.norm
  exact (ne_of_gt hpositiv) (tendsto_nhds_unique hp hz)

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.doubleLimitNorm
#print axioms LambertDigits.Profiles.Adaptive.doubleLimitProduct
#print axioms LambertDigits.Profiles.Adaptive.doubleLimitWeylContradiction
