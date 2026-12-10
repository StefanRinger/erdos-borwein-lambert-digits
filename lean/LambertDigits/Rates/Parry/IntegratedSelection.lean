import LambertDigits.Rates.Parry.IntegratedFrame

/-! # A genuine near-scale dilation in the integrated Pisot frame

Localization uses nonnegative deficits relative
to the finite alphabet capacity and retains the actual selected dilation.
-/
noncomputable section
open Finset Real MeasureTheory LambertDigits.Foundations.Entropy
open scoped Classical
namespace LambertDigits.Rates.Parry

/-- The integrated true name entropy is bounded by the actual alphabet. -/
theorem integratedWordEntropy_le_capacity {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (a : Θ → ℕ → ℕ)
    (ell : ℕ) (C : Θ → Finset (Fin ell → ℕ)) (K : ℕ)
    (hC : ∀ θ, (C θ).card ≤ K) (hnames : ∀ θ m, name (a θ) ell m∈C θ)
    (hmeas : ∀ m, Measurable (fun θ=>a θ m)) {V : ℝ} (hV : 1 ≤ V) :
    integratedWordEntropy μ a ell V  ≤  logb 2 K := by
  have hi := empirical_names_entropy_integrable μ a hmeas ell V C hnames K hC
  have h := integral_mono hi (integrable_const (logb 2 K))
    (fun θ=>(empirical_entropy_bounds (a θ) ell (C θ) (hnames θ) (hC θ) hV).2)
  simpa only [integratedWordEntropy,integral_const,probReal_univ,smul_eq_mul,one_mul] using h

/-- A genuine reading scale within the required
window has integrated entropy at least `ell*h−3*ell*E/θ`. -/
theorem exists_good_integrated_dilation {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (S : FrameworkScale Θ)
    (a : Θ → ℕ → ℕ) (C : Θ → Finset (Fin S.ell → ℕ)) (K : ℕ)
    (hC : ∀ θ, (C θ).card ≤ K) (hnames : ∀ θ m, name (a θ) S.ell m∈C θ)
    (hmeas : ∀ m, Measurable (fun θ=>a θ m))
    (hD : 0<S.D) (hell : 0<S.ell) {h E θ Y : ℝ}
    (hcap : h ≤ logb 2 K/S.ell) (hθ : 0<θ) (hθmax : θ ≤ 1/6) (hY : 2/θ ≤ Y)
    (hmean :
      ((∑ d : ↥(dilations S.D),
        (logb 2 K/S.ell-integratedWordEntropy μ a S.ell (S.N Y/(d.val : ℝ))/S.ell))/S.M) ≤ E) :
    ∃ d : ↥(dilations S.D),
      Y ≤ S.N Y/(d.val : ℝ) ∧ S.N Y/(d.val : ℝ) ≤ (1+θ)*Y ∧
      (S.ell : ℝ)*h-3*S.ell*E/θ ≤ integratedWordEntropy μ a S.ell (S.N Y/(d.val : ℝ)) := by
  have hY2 := rate_scale_two_le hθ (by linarith) hY
  have hθ1 : 0<1+θ := by linarith
  have hellR : (0:ℝ)<S.ell := by exact_mod_cast hell
  let F : ℕ→ℝ := fun d=>logb 2 K/S.ell-integratedWordEntropy μ a S.ell (S.N Y/(d:ℝ))/S.ell
  let near := Icc ⌈(S.D : ℝ)/(1+θ)⌉₊ S.D
  have hnear : near.Nonempty := by
    refine ⟨S.D,mem_Icc.mpr ⟨?_,le_rfl⟩⟩
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hθ1).mpr
    have hD0 : (0:ℝ) ≤ S.D := Nat.cast_nonneg _
    nlinarith
  obtain ⟨d,hd,hmin⟩ := near.exists_min_image F hnear
  have hsubset : near⊆dilations S.D :=
    LambertDigits.Averages.octave_near_right_subset hD hθ (by linarith)
  have hdil := hsubset hd
  let d' : ↥(dilations S.D) := ⟨d,hdil⟩
  have hF : ∀ n∈dilations S.D,0 ≤ F n := by
    intro n hn
    have hV : 1 ≤ S.N Y/(n:ℝ) :=
      (by linarith : 1 ≤ Y).trans (split_framework_scale_ge S (by linarith) ⟨n,hn⟩)
    have hbound := integratedWordEntropy_le_capacity μ a S.ell C K hC hnames hmeas hV
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right hbound hellR.le)
  have hlocal := deficit_localization hD hθ hθmax F hF (F d) hmin
  have hsum : (∑ n∈dilations S.D,F n)/((dilations S.D).card:ℝ) =
      ((∑ d : ↥(dilations S.D),
        (logb 2 K/S.ell-integratedWordEntropy μ a S.ell (S.N Y/(d.val:ℝ))/S.ell))/S.M) := by
    rw [←Finset.sum_coe_sort (dilations S.D) F]
    rfl
  rw [hsum] at hlocal
  have hfd : F d ≤ 3*E/θ := hlocal.trans
    (div_le_div_of_nonneg_right (by linarith) hθ.le)
  have hdR : (0:ℝ)<d := by exact_mod_cast dilatation_pos hdil
  have hdlo : (S.D:ℝ)/(1+θ) ≤ d :=
    (Nat.le_ceil _).trans (by exact_mod_cast (mem_Icc.mp hd).1)
  have hdhi : S.N Y/(d:ℝ) ≤ (1+θ)*Y := by
    apply (div_le_iff₀ hdR).mpr
    have hh := (div_le_iff₀ hθ1).mp hdlo
    have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ Y by linarith)
    unfold FrameworkScale.N
    nlinarith
  refine ⟨d',split_framework_scale_ge S (by linarith) d',hdhi,?_⟩
  have hlow : h-3*E/θ ≤ integratedWordEntropy μ a S.ell (S.N Y/(d:ℝ))/S.ell := by
    dsimp [F] at hfd
    linarith
  have hh := (le_div_iff₀ hellR).mp hlow
  convert hh using 1 <;> ring

#print axioms exists_good_integrated_dilation
end LambertDigits.Rates.Parry
