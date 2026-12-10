/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.Translation
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.ASScales



namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface Filter Finset
open scoped Topology
noncomputable section

set_option maxHeartbeats 800000 in
lemma ordered_progression_estimates
    {f g : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {b τ C X u : ℝ} (hb : 0 < b) (hτ : 0 < τ) (hC : 0 < C)
    (hX : 0 < X) (hXsqrt : 8 ≤ Real.sqrt X)
    (hRsmall : asRadius (asExponent b τ) X ≤ Real.sqrt X / 4)
    (hboundary : asRadius (asExponent b τ) X * (asRadius (asExponent b τ) X + 1) /
      Real.sqrt X ≤ Real.exp (-(asExponent b τ * Real.sqrt (lam X))))
    (h ℓ : ℕ) (r m : ℤ)
    (hℓ : (ℓ : ℝ) ≤ asRadius (asExponent b τ) X)
    (hm : |(m : ℝ)| ≤ asRadius (asExponent b τ) X)
    (hu : Real.sqrt X ≤ u) (huX : u ≤ X)
    (hpref : ∀ x : ℝ, Real.sqrt X / 2 ≤ x → x ≤ 3 * X →
      ‖pPrefix f g h ℓ (r + m) x‖ ≤
        C * x * Real.exp (-(b * τ * Real.sqrt (lam X)))) :
    (ℓ : ℝ) / u * ‖progressionCorrelationSum f g m (m + (h : ℤ)) r ℓ 0 ⌊u⌋₊‖ ≤
        (5 * C + 1) * Real.exp (-(asExponent b τ * Real.sqrt (lam X))) ∧
    (ℓ : ℝ) / u * ‖progressionCorrelationSum f g m (m + (h : ℤ)) r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤
        (5 * C + 1) * Real.exp (-(asExponent b τ * Real.sqrt (lam X))) := by
  let R := asRadius (asExponent b τ) X
  let E := Real.exp (-(b * τ * Real.sqrt (lam X)))
  let T := Real.exp (-(asExponent b τ * Real.sqrt (lam X)))
  have hupos : 0 < u := (Real.sqrt_pos.2 hX).trans_le hu
  have hu0 := hupos.le
  have hR0 : 0 ≤ R := (asRadius_pos _ _).le
  have hR1 : 1 ≤ R := asRadius_one_le (asExponent_pos hb hτ).le X
  have hRu : R ≤ u := by dsimp [R]; linarith
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hT0 : 0 ≤ T := (Real.exp_pos _).le
  have hCT : 0 ≤ C * T := mul_nonneg hC.le hT0
  have hnormfac : 0 ≤ (ℓ : ℝ) / u := div_nonneg (Nat.cast_nonneg _) hu0
  have hUFlo : u - 1 ≤ (⌊u⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one u]
  have hUFhi : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
  have hVFlo : 2 * u - 1 ≤ (⌊2 * u⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (2 * u)]
  have hVFhi : (⌊2 * u⌋₊ : ℝ) ≤ 2 * u := Nat.floor_le (by positivity)
  have hUrange := as_shifted_endpoint_range hX.le hXsqrt hRsmall hm hu
    (show u ≤ 2 * X by linarith) hUFlo hUFhi
  have hVrange := as_shifted_endpoint_range hX.le hXsqrt hRsmall hm
    (show Real.sqrt X ≤ 2 * u by linarith) (by linarith : 2 * u ≤ 2 * X) hVFlo hVFhi
  have hUz : 0 ≤ (⌊u⌋₊ : ℤ) + m := by
    have hpos : (0 : ℝ) ≤ (⌊u⌋₊ : ℝ) + (m : ℝ) := by linarith [hUrange.1]
    exact_mod_cast hpos
  have hVz : 0 ≤ (⌊2 * u⌋₊ : ℤ) + m := by
    have hpos : (0 : ℝ) ≤ (⌊2 * u⌋₊ : ℝ) + (m : ℝ) := by linarith [hVrange.1]
    exact_mod_cast hpos
  have hpU := hpref ((⌊u⌋₊ : ℝ) + (m : ℝ)) hUrange.1 hUrange.2
  have hpV := hpref ((⌊2 * u⌋₊ : ℝ) + (m : ℝ)) hVrange.1 hVrange.2
  have hmu : (m : ℝ) ≤ R := (le_abs_self _).trans hm
  have hUupper : (⌊u⌋₊ : ℝ) + (m : ℝ) ≤ 2 * u := by linarith
  have hUVupper : ((⌊u⌋₊ : ℝ) + (m : ℝ)) +
      ((⌊2 * u⌋₊ : ℝ) + (m : ℝ)) ≤ 5 * u := by linarith
  have hprefRaw : ‖progressionCorrelationSum f g m (m + (h : ℤ)) r ℓ 0 ⌊u⌋₊‖ ≤
      2 * C * u * E + R := by
    have hraw := progressionCorrelationSum_translation_prefix_error hf hg h ℓ ⌊u⌋₊ r m hUz
    rw [zPrefix_zProgTerm_int f g h ℓ (r + m) _ hUz] at hraw
    push_cast at hraw
    have hboundU : C * ((⌊u⌋₊ : ℝ) + (m : ℝ)) * E ≤ 2 * C * u * E := by
      nlinarith [mul_le_mul_of_nonneg_left hUupper (mul_nonneg hC.le hE0)]
    exact hraw.trans (by dsimp only [E] at hboundU; linarith)
  have hdyadRaw : ‖progressionCorrelationSum f g m (m + (h : ℤ)) r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤
      5 * C * u * E := by
    rw [progressionCorrelationSum_translation_interval f g h ℓ ⌊u⌋₊ ⌊2 * u⌋₊ r m
      (Nat.floor_mono (by linarith)) hUz]
    push_cast
    have htri := norm_sub_le
      (pPrefix f g h ℓ (r + m) ((⌊2 * u⌋₊ : ℝ) + (m : ℝ)))
      (pPrefix f g h ℓ (r + m) ((⌊u⌋₊ : ℝ) + (m : ℝ)))
    have hsumBound := mul_le_mul_of_nonneg_left hUVupper (mul_nonneg hC.le hE0)
    dsimp only [E] at hsumBound ⊢
    nlinarith
  have hsaving : (ℓ : ℝ) * E ≤ T := by
    have hstrong := as_modulus_saving hb hτ hℓ
    have hpos := mul_nonneg (asExponent_pos hb hτ).le (Real.sqrt_nonneg (lam X))
    have hexp : Real.exp (-(2 * asExponent b τ * Real.sqrt (lam X))) ≤ T := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact hstrong.trans hexp
  have hboundError : (ℓ : ℝ) * R / u ≤ T := by
    calc
      (ℓ : ℝ) * R / u ≤ R * (R + 1) / u := by
        apply div_le_div_of_nonneg_right _ hu0
        have hmR := mul_le_mul_of_nonneg_right hℓ hR0
        nlinarith
      _ ≤ R * (R + 1) / Real.sqrt X :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hX) hu
      _ ≤ T := hboundary
  constructor
  · calc
      (ℓ : ℝ) / u * ‖progressionCorrelationSum f g m (m + (h : ℤ)) r ℓ 0 ⌊u⌋₊‖ ≤
          (ℓ : ℝ) / u * (2 * C * u * E + R) :=
        mul_le_mul_of_nonneg_left hprefRaw hnormfac
      _ = 2 * C * ((ℓ : ℝ) * E) + (ℓ : ℝ) * R / u := by field_simp [hupos.ne']
      _ ≤ (5 * C + 1) * T := by
        have hs := mul_le_mul_of_nonneg_left hsaving (show 0 ≤ 2 * C by positivity)
        nlinarith only [hs, hboundError, hCT]
  · calc
      (ℓ : ℝ) / u * ‖progressionCorrelationSum f g m (m + (h : ℤ)) r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤
          (ℓ : ℝ) / u * (5 * C * u * E) :=
        mul_le_mul_of_nonneg_left hdyadRaw hnormfac
      _ = 5 * C * ((ℓ : ℝ) * E) := by field_simp [hupos.ne']
      _ ≤ (5 * C + 1) * T := by
        have hs := mul_le_mul_of_nonneg_left hsaving (show 0 ≤ 5 * C by positivity)
        nlinarith only [hs, hT0]

/-- The prefix statement supplies both intervals, every residue class,
and both orders of the factors. The constants a and C precede A. -/
theorem fullyActiveCorrelationBound_of_activePrefix (hpraefix : ActivePrefixBound) : FullyActiveCorrelationBound := by
  obtain ⟨b, τ, C, hb, hτ, hτsmall, hC, hmain⟩ := hpraefix
  let a := asExponent b τ
  have ha : 0 < a := asExponent_pos hb hτ
  refine ⟨a, 5 * C + 1, ha, by positivity, ?_⟩
  intro A hA
  obtain ⟨X₁, hX₁⟩ := hmain A hA
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (as_eventual_scale_bounds hb hτ hτsmall)
  refine ⟨max X₁ X₂, ?_⟩
  intro X hXX₀ f g ϑ hf hg hactive haway r h₁ h₂ ℓ hℓpos hℓ
    hneq hh₁ hh₂ u hu huX
  have hprefix := hX₁ X ((le_max_left _ _).trans hXX₀)
  obtain ⟨hX, hXsqrt, hRone, hgap, hRsmall, hboundary⟩ :=
    hX₂ X ((le_max_right _ _).trans hXX₀)
  have hℓR : (ℓ : ℝ) ≤ asRadius (asExponent b τ) X := hℓ
  have hℓL : (ℓ : ℝ) ≤ asRadius b X ^ (1 / 100 : ℝ) := by
    have hR0 := (asRadius_pos (asExponent b τ) X).le
    linarith
  have hordered : ∀ (fMinus fPlus : ℕ → ℂ) (m k : ℤ), m < k →
      UnitBoundedMultiplicative fMinus → UnitBoundedMultiplicative fPlus →
      (FullyActive A X fMinus ϑ ∨ FullyActive A X fPlus ϑ) →
      |(m : ℝ)| ≤ asRadius a X → |(k : ℝ)| ≤ asRadius a X →
      (ℓ : ℝ) / u * ‖progressionCorrelationSum fMinus fPlus m k r ℓ 0 ⌊u⌋₊‖ ≤
          (5 * C + 1) * Real.exp (-(a * Real.sqrt (lam X))) ∧
      (ℓ : ℝ) / u * ‖progressionCorrelationSum fMinus fPlus m k r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤
          (5 * C + 1) * Real.exp (-(a * Real.sqrt (lam X))) := by
    intro fMinus fPlus m k hmk hfMinus hfPlus hact hm hk
    let h : ℕ := (k - m).toNat
    have hhcast : (h : ℤ) = k - m := Int.toNat_of_nonneg (by omega)
    have hhpos : 1 ≤ h := by omega
    have heq : m + (h : ℤ) = k := by omega
    have hhr : (h : ℝ) = (k : ℝ) - (m : ℝ) := by exact_mod_cast hhcast
    have hhbound : (h : ℝ) ≤ 2 * asRadius a X := by
      rcases abs_le.mp hm with ⟨hmlo, hmhi⟩
      rcases abs_le.mp hk with ⟨hklo, hkhi⟩
      linarith
    have hhL : (h : ℝ) ≤ asRadius b X ^ (1 / 100 : ℝ) := hhbound.trans hgap
    have hp : ∀ x : ℝ, Real.sqrt X / 2 ≤ x → x ≤ 3 * X →
        ‖pPrefix fMinus fPlus h ℓ (r + m) x‖ ≤
          C * x * Real.exp (-(b * τ * Real.sqrt (lam X))) := by
      intro x hxlo hxhi
      exact hprefix fMinus fPlus ϑ hfMinus hfPlus hact haway h ℓ (r + m)
        hhpos hhL hℓpos hℓL x hxlo hxhi
    have hx := ordered_progression_estimates hfMinus.1 hfPlus.1 hb hτ hC
      hX hXsqrt hRsmall hboundary h ℓ r m hℓR hm hu huX hp
    simpa only [heq] using hx
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · exact hordered f g h₁ h₂ hlt hf hg (Or.inl hactive) hh₁ hh₂
  · have hs := hordered g f h₂ h₁ hgt hg hf (Or.inr hactive) hh₂ hh₁
    simpa only [progressionCorrelationSum_swap g f h₂ h₁ r ℓ] using hs

end
end LambertDigits.Correlation.Construction
