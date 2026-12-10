import LambertDigits.Digits.Laws.ScalesSelection

/-!
# A common logarithmically full scale set for countably many cutoffs

This is a direct adapter of the existing measurable diagonal selection.
It avoids taking a countable intersection of logarithmically full sets,
which in general need not remain full.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace LambertDigits.Binary
open LambertDigits.Digits.Laws

/-- Every fixed cutoff is eventually respected on one common full scale set. -/
theorem exists_common_logFull_subscale (𝒴 : ℕ → Set ℝ)
    (h𝒴 : ∀ n, LogFullScaleSet (𝒴 n)) :
    ∃ 𝒵 : Set ℝ, LogFullScaleSet 𝒵 ∧
      ∀ n, ∀ᶠ Y in atTop ⊓ 𝓟 𝒵, Y ∈ 𝒴 n := by
  let B : ℕ → Set ℝ := fun n => Set.Ici 2 \ 𝒴 n
  have hBm (n : ℕ) : MeasurableSet (B n) := measurableSet_Ici.diff (h𝒴 n).1
  have hlim (n : ℕ) : Tendsto (logSetDensity (B n)) atTop (𝓝 0) := by
    convert (h𝒴 n).2.2 using 1
    funext X
    have heq : B n ∩ Set.Icc 2 X = Set.Icc 2 X \ 𝒴 n := by
      ext y
      simp only [B, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Ici, Set.mem_Icc]
      tauto
    unfold logSetDensity
    rw [heq, logScaleMeasure_real_eq_integral
      (measurableSet_Icc.diff (h𝒴 n).1) (by
        intro y hy
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hy.1.1)]
  obtain ⟨𝒵, h𝒵, havoid⟩ := exists_logFull_avoiding B hBm hlim
  refine ⟨𝒵, h𝒵, ?_⟩
  intro n
  rw [eventually_inf_principal] at ⊢
  have hh := havoid n
  rw [eventually_inf_principal] at hh
  filter_upwards [hh] with Y hY hYZ
  by_contra hnot
  exact hY hYZ ⟨h𝒵.2.1 hYZ, hnot⟩

/-- Convergence on an original scale set transfers to a common eventual subscale. -/
theorem tendsto_on_common_subscale {α : Type*} [TopologicalSpace α]
    {f : ℝ → α} {a : α} {𝒴 𝒵 : Set ℝ}
    (h : Tendsto f (atTop ⊓ 𝓟 𝒴) (𝓝 a))
    (hsub : ∀ᶠ Y in atTop ⊓ 𝓟 𝒵, Y ∈ 𝒴) :
    Tendsto f (atTop ⊓ 𝓟 𝒵) (𝓝 a) := by
  apply h.mono_left
  exact le_inf inf_le_left (le_principal_iff.mpr hsub)

#print axioms exists_common_logFull_subscale
#print axioms tendsto_on_common_subscale

end LambertDigits.Binary
