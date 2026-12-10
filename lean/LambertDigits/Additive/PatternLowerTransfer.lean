import LambertDigits.Additive.PatternTruncation
import LambertDigits.Additive.Model.Truncation

/-! # Removing fixed cuts and passing pattern lower bounds to natural density -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal finite-pattern lower bound survives the actual prime-power truncation. -/
theorem patternLowerFromCuts {w : ℕ → ℕ} (hw : Class w) (F : Finset ℕ) (d : ℝ)
    (hcuts : ∀P k : ℕ, 2 ≤ P → 1 ≤ k →
      PatternDyadicLower (truncation w P k) F d) : PatternDyadicLower w F d := by
  intro ε hε
  obtain ⟨P,hP,k,hk,hdelta⟩ := LambertDigits.Binary.exists_badTypeError_lt
    (ε := ε/(24*((F.card : ℝ)+1))) (by positivity) 2 1
  obtain ⟨Y₀,hY₀,hcut⟩ := hcuts P k hP hk (ε/2) (by positivity)
  refine ⟨max Y₀ ((F.sup id : ℕ) : ℝ),hY₀.trans (le_max_left _ _),?_⟩
  intro Y hY
  have hYcut : Y₀ ≤ Y := (le_max_left _ _).trans hY
  have hYone : 1 ≤ Y := hY₀.trans hYcut
  have hY0 : 0 < Y := by linarith
  have hcompare := patternTruncationMeanBound w (truncation w P k) F P k
    (fun n hn hgood => truncation_eq_of_not_wild hw P k hn hgood)
    hYone ((le_max_right _ _).trans hY)
  have hdelta0 : 0 ≤ Delta P k := LambertDigits.Binary.badTypeError_nonneg P k
  have hbudget : Delta P k*(24*((F.card : ℝ)+1)) < ε :=
    (lt_div_iff₀ (by positivity : 0 < 24*((F.card : ℝ)+1))).mp hdelta
  have hcost : 6*(F.card : ℝ)*Delta P k < ε/2 := by nlinarith
  have hcutR : d-ε/2 ≤ (patternDyadicVoidCount (truncation w P k) F Y : ℝ)/Y :=
    (le_div_iff₀ hY0).mpr (hcut Y hYcut)
  have hdiff := (abs_le.mp hcompare).1
  have hlow : d-ε ≤ (patternDyadicVoidCount w F Y : ℝ)/Y := by linarith
  exact (le_div_iff₀ hY0).mp hlow

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), only
the tame grouped-cell theorem is needed before removing unrestricted higher-prime-power values. -/
theorem patternLowerFromTame {w : ℕ → ℕ} (hw : Class w) (F : Finset ℕ) (d : ℝ)
    (htame : ∀f : ℕ → ℕ, Class f → tame f → PatternDyadicLower f F d) :
    PatternDyadicLower w F d := by
  apply patternLowerFromCuts hw F d
  intro P k _hP hk
  exact htame _ (truncation_class hw P hk) (truncation_tame w P k)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), every
real dyadic lower bound implies the same bound on the full positive prefix. -/
theorem patternPrefixLowerFromDyadic (w : ℕ → ℕ) (F : Finset ℕ) (d : ℝ)
    (hlocal : PatternDyadicLower w F d) :
    ∀ε : ℝ, 0 < ε → ∃X₀ : ℝ, 1 ≤ X₀ ∧ ∀X : ℝ, X₀ ≤ X →
      (d-ε)*X ≤ (prefixCount (fun m => ∀f∈F,H w (m+f)=0) X : ℝ) := by
  apply global_lower_of_dyadic_increment
    (fun X => (prefixCount (fun m => ∀f∈F,H w (m+f)=0) X : ℝ)) d
    (fun _ => Nat.cast_nonneg _)
  intro ε hε
  obtain ⟨Y₀,hY₀,hY⟩ := hlocal ε hε
  refine ⟨Y₀,hY₀,?_⟩
  intro Y hYY
  have hsum : (prefixCount (fun m => ∀f∈F,H w (m+f)=0) Y : ℝ)+
      (patternDyadicVoidCount w F Y : ℝ)=
      (prefixCount (fun m => ∀f∈F,H w (m+f)=0) (2*Y) : ℝ) := by
    exact_mod_cast prefixCount_add_dyadicCount (fun m => ∀f∈F,H w (m+f)=0) Y
      (by linarith : 0 ≤ Y)
  have hbound := hY Y hYY
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
grouped dyadic bound gives the literal lower natural density of original patterns. -/
theorem patternLowerDensityFromDyadic (w : ℕ → ℕ) (F : Finset ℕ) (d : ℝ)
    (hlocal : PatternDyadicLower w F d) :
    d ≤ lowerNaturalDensity {m | ∀f∈F,H w (m+f)=0} := by
  apply lower_density_ge_of_prefix
  exact patternPrefixLowerFromDyadic w F d hlocal

end LambertDigits.Additive
