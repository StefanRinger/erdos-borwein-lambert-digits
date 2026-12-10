import LambertDigits.Normality.Divergence.ZeroClassScales
import LambertDigits.Normality.Divergence.ZeroJensen
import LambertDigits.Foundations.Canonical.Resonance_Geometry.ClassesClosure

/-! # The complete good-class bound under active divergence -/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry

/-- Paper: lem:zero:class (Lemma F.24). Actual residue classes and finite Jensen on every active scale.
-/
def classJensenBound {c r : ℕ} (d : MStarDataDiv (c ^ r)) (t : ℕ)
    (ε η : ℝ) (L N : ℕ) : ℝ :=
  let f := paperWindow d c r t ε η L N
  (1 / 3 : ℝ) * (1 - Parameter.delta ε / 2) *
      Real.exp (-((1 + 2 * atomEnvelope d t ε L N) * f.meanBound d c r t) /
        (1 - Parameter.delta ε / 2)) -
    Parameter.eta L - f.tupleRemainder (N : ℝ) (Parameter.order L) *
      f.tupleTestCount (Parameter.order L) (f.M₀ c t) -
    (1 / 3 : ℝ) * (supportModulus f.w : ℝ) / N

/-- Paper: lem:zero:class (Lemma F.24). Actual residue classes and finite Jensen on every active scale.
-/
theorem classJensenBound_tendsto {c r t : ℕ} (d : MStarDataDiv (c ^ r))
    (hc : 2 ≤ c) (ht : 1 ≤ t) (ε η : ℝ) (hη : 0 < η) {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (classJensenBound d t ε η L) atTop
      (𝓝 ((1 / 3 : ℝ) * (1 - Parameter.delta ε / 2) *
        Real.exp (-Parameter.averagedHits (c ^ t) ε (supportDensity d.coeff)
          (heightBudget d c) t r L / (1 - Parameter.delta ε / 2)) - Parameter.eta L)) := by
  have hB : 2 ≤ c ^ t := hc.trans (Nat.le_pow (by omega))
  have hM : 0 < Parameter.threshold (c ^ t) ε := by
    unfold Parameter.threshold
    positivity
  have hk : 1 ≤ Parameter.order L := by unfold Parameter.order; nlinarith
  let f := fun N => paperWindow d c r t ε η L N
  have hrem := literal_bonferroni_remainder_tendsto_zero d hB hη hk hM f
    (fun _ => rfl) (fun _ => rfl)
  have hMident (N : ℕ) : (paperWindow d c r t ε η L N).M₀ c t =
      Parameter.threshold (c ^ t) ε := by
    simp only [paperWindow, ZeroWindow.M₀, Parameter.threshold]
    ring
  have hmain := (((((atomEnvelope_tendsto_zero d t ε L).const_mul 2).const_add 1).mul
      (paperWindow_meanBound_tendsto d t ε η L)).neg.div_const
        (1 - Parameter.delta ε / 2)).rexp.const_mul
          ((1 / 3 : ℝ) * (1 - Parameter.delta ε / 2))
  have hlim := ((hmain.sub_const (Parameter.eta L)).sub hrem).sub
    ((zeroSupportModulus_ratio_tendsto_zero d.P₀).const_mul (1 / 3 : ℝ))
  simp only [mul_zero, add_zero, one_mul, sub_zero] at hlim
  convert hlim using 1
  ext N
  simp only [classJensenBound, f]
  rw [hMident]
  simp only [paperWindow, zeroSupportModulus]
  ring

/-- Paper: lem:zero:class (Lemma F.24). Actual residue classes and finite Jensen on every active scale.
-/
theorem zeroGoodFrequencyLower (c r t : ℕ) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (d : MStarDataDiv (c ^ r)) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∀ τ : ℝ, 0 < τ → ∀ᶠ N : ℕ in atTop,
      mainTerm d t ε L - Parameter.eta L - τ ≤
        dyadicFrequency ((paperWindow d c r t ε η L N).good d c r t) N := by
  have hB : 2 ≤ c ^ t := hc.trans (Nat.le_pow (by omega))
  have hδ : 0 < Parameter.delta ε := by unfold Parameter.delta; positivity
  obtain ⟨hp, hp34, hprod⟩ := good_mass_parameter hε hε1
  have hG := good_residues_mass_eventually d hc hr ht hε hη
  filter_upwards [hG, eventually_ge_atTop 22] with L hG hL
  have hL1 : 1 ≤ L := by omega
  have hk : 2 ≤ Parameter.order L := by unfold Parameter.order; nlinarith
  have hsieve := paperWindow_sieveSetup_eventually d (r := r) (ε := ε) hc ht hη hL
  have hS₀ := (zeroSmallCutoff_tendsto d.active_divergence).eventually (exceptional_primes_eventually_below d)
  have hatom := modelHit_le_atomEnvelope_eventually (t := t) d hr ε η hL1
  have hquarter := (atomEnvelope_tendsto_zero d t ε L).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hbudget : ∀ N, (5 / Parameter.delta ε) /
      (paperWindow d c r t ε η L N).M₀ c t ≤ 1 / 2 := by
    intro N
    convert Parameter.threshold_budget hB hε using 1 <;>
      simp only [paperWindow, ZeroWindow.M₀, Parameter.threshold] <;> ring
  have hfinite : ∀ᶠ N : ℕ in atTop, classJensenBound d t ε η L N ≤
      dyadicFrequency ((paperWindow d c r t ε η L N).good d c r t) N := by
    filter_upwards [hsieve, hS₀, hatom, hquarter, hG, eventually_ge_atTop 1]
      with N hs hS ha hq hG hN
    exact (paperWindow d c r t ε η L N).dyadic_good_lower_jensen d hc r t N L
      (Parameter.order L) (Parameter.level L) (by omega) (by omega) rfl rfl hs hk hS
      (Parameter.delta ε) ((activeMass d.P₀ (N : ℝ)) ^ (1 / 4 : ℝ))
      (atomEnvelope d t ε L N) (1 - Parameter.delta ε / 2) hδ hp ha.1 hq.le hG ha.2
      (hbudget N)
  have hA : 0 ≤ Parameter.averagedHits (c ^ t) ε (supportDensity d.coeff)
      (heightBudget d c) t r L := by
    have hD := supportDensity_nonneg d.coeff
    have hH := heightBudget_nonneg d hc
    unfold Parameter.averagedHits
    positivity
  have hcompare := jensen_limit_dominates_main hε hε1 hA
  intro τ hτ
  have hlim := (classJensenBound_tendsto d hc ht ε η hη hL1).eventually
    (lt_mem_nhds (show
      (1 / 3 : ℝ) * (1 - Parameter.delta ε / 2) *
        Real.exp (-Parameter.averagedHits (c ^ t) ε (supportDensity d.coeff)
          (heightBudget d c) t r L / (1 - Parameter.delta ε / 2)) - Parameter.eta L - τ <
      (1 / 3 : ℝ) * (1 - Parameter.delta ε / 2) *
        Real.exp (-Parameter.averagedHits (c ^ t) ε (supportDensity d.coeff)
          (heightBudget d c) t r L / (1 - Parameter.delta ε / 2)) - Parameter.eta L by linarith))
  filter_upwards [hfinite, hlim] with N hfinite hlim
  unfold mainTerm
  linarith

#check @classJensenBound
#print axioms classJensenBound
#check @classJensenBound_tendsto
#print axioms classJensenBound_tendsto
#check @zeroGoodFrequencyLower
#print axioms zeroGoodFrequencyLower

end LambertDigits.Normality.Divergence
