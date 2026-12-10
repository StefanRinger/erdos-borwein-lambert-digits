import LambertDigits.Additive.Model.SourcesPairs
import LambertDigits.Additive.Model.TFirstMoment
import LambertDigits.Additive.Model.PrefixScales

/-! # Source balance under an arbitrary sublinear displacement cap

The source-count argument is independent of additivity and correlation.
The final void-to-repeat transfer is copied from BoundedPrimeSources,
with its source mass hypothesis separated and subsequently proved.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
finite source budget loses at most the actual displacement cap. -/
theorem finiteSourceBudget (f : ℕ → ℕ) (N M : ℕ)
    (hbound : ∀n∈Icc 1 N,f n≤M) :
    N≤(∑m∈Icc 1 N,H f m)+M := by
  rw [sum_H_eq_card_sources]
  let good := (Icc 1 N).filter (fun n => shift f n≤N)
  have hsub : Icc 1 N⊆good∪Ioc (N-M) N := by
    intro n hn
    by_cases hh : shift f n≤N
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,hh⟩)
    · have hf := hbound n hn
      have hnN := (mem_Icc.mp hn).2
      have hn1 := (mem_Icc.mp hn).1
      change ¬n+f n≤N at hh
      exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hnN⟩)
  change N≤good.card+M
  calc
    N = (Icc 1 N).card := by simp
    _ ≤ (good∪Ioc (N-M) N).card := card_le_card hsub
    _ ≤ good.card+(Ioc (N-M) N).card := card_union_le _ _
    _ ≤ good.card+M := by simp only [Nat.card_Ioc]; omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), retention
of asymptotically all genuine sources in the positive target prefix. -/
def SourceMassLower (f : ℕ → ℕ) : Prop :=
  ∀ε : ℝ,0<ε → ∃N₀ : ℕ,1≤N₀ ∧ ∀N : ℕ,N₀≤N →
    (1-ε)*(N : ℝ)≤∑m∈Icc 1 N,(H f m : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), a proven
sublinear bound on the actual displacement discharges the source mass. -/
theorem sourceMassLowerOfSublinearCap (f : ℕ → ℕ) (M : ℕ → ℕ)
    (hbound : ∀N n : ℕ,n∈Icc 1 N → f n≤M N)
    (hcap : Tendsto (fun N : ℕ => (M N : ℝ)/(N : ℝ)) atTop (𝓝 0)) :
    SourceMassLower f := by
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hcap.eventually_lt_const hε)
  refine ⟨max 1 N₀,le_max_left _ _,fun N hN => ?_⟩
  have hNp : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hm : (M N : ℝ)≤ε*(N : ℝ) :=
    ((div_lt_iff₀ hNp).mp (hN₀ N ((le_max_right _ _).trans hN))).le
  have hb : (N : ℝ)≤(∑m∈Icc 1 N,(H f m : ℝ))+(M N : ℝ) := by
    exact_mod_cast finiteSourceBudget f N (M N) (hbound N)
  nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
prefix source first moment converges to one without additivity. -/
theorem sourceMassMeanTendsto (f : ℕ → ℕ) (hsource : SourceMassLower f) :
    Tendsto (fun N : ℕ => (∑m∈Icc 1 N,(H f m : ℝ))/(N : ℝ)) atTop (𝓝 1) := by
  have hu (N : ℕ) : (∑m∈Icc 1 N,(H f m : ℝ))≤(N : ℝ) := by
    have hn : (∑m∈Icc 1 N,H f m)≤N := by
      rw [sum_H_eq_card_sources]
      simpa using card_filter_le (Icc 1 N) (fun n => shift f n≤N)
    exact_mod_cast hn
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N₀,hN₀,hN⟩ := hsource (ε/2) (by positivity)
  refine ⟨N₀,fun N hNN => ?_⟩
  have hp : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hl := (le_div_iff₀ hp).mpr (hN N hNN)
  have hh := (div_le_one hp).mpr (hu N)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the same
literal first moment limit holds at every real prefix scale. -/
theorem sourceMassRealMeanTendsto (f : ℕ → ℕ) (hsource : SourceMassLower f) :
    Tendsto (fun X : ℝ => (∑m∈Icc 1 ⌊X⌋₊,(H f m : ℝ))/X) atTop (𝓝 1) := by
  have hh := ((sourceMassMeanTendsto f hsource).comp
    (tendsto_nat_floor_atTop (α := ℝ))).mul (tendsto_nat_floor_div_atTop (R := ℝ))
  simp only [mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hn : (⌊X⌋₊ : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Nat.floor_pos.mpr hX))
  exact div_mul_div_cancel₀ hn

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
finite source balance transfers a genuine void lower density to repeated
sources, once source mass is proved rather than inferred from additivity. -/
theorem repeatedSourcesLowerFromSourceMass (f : ℕ → ℕ) (hsource : SourceMassLower f)
    (d : ℝ) (hvoid : globalLowerBound f d) :
    ∀ε : ℝ,0<ε → ∃X₀ : ℝ,1≤X₀ ∧ ∀X : ℝ,X₀≤X →
      (d-ε)*X≤(repeatedSources f X : ℝ) := by
  apply prefix_lower_real_of_nat
  intro ε hε
  obtain ⟨NS,hNS,hS⟩ := hsource (ε/2) (by positivity)
  obtain ⟨XV,hXV,hV⟩ := hvoid (ε/2) (by positivity)
  refine ⟨max NS ⌈XV⌉₊,hNS.trans (le_max_left _ _),fun N hN => ?_⟩
  have hSN : NS≤N := (le_max_left _ _).trans hN
  have hVN : XV≤(N : ℝ) := (Nat.le_ceil XV).trans (by
    exact_mod_cast (le_max_right NS ⌈XV⌉₊).trans hN)
  have hs := hS N hSN
  have hv := hV (N : ℝ) hVN
  have hf := sum_H_le_nonvalues_add_repeats f N
  change (d-ε)*(N : ℝ)≤(repeatedSources f (N : ℝ) : ℝ)
  nlinarith

end LambertDigits.Additive

#print axioms LambertDigits.Additive.repeatedSourcesLowerFromSourceMass
