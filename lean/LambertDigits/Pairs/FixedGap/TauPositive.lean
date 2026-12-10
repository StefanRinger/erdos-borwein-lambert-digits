import LambertDigits.Pairs.FixedGap.TauPatternMarks
import LambertDigits.Pairs.FixedGap.TauConstants
import LambertDigits.Pairs.FixedGap.DyadicPhase
import LambertDigits.Arithmetic.Model.ModelProgressionNormalization

/-! # Positivity of every literal odd-ratio density of τ -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Averages LambertDigits.Profiles.Adaptive LambertDigits.Profiles.Adaptive.Adaptive LambertDigits.Foundations.Entropy

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the fixed AP has its
true dyadic size at least N/(2Q), including all endpoint rounding. -/
theorem progressionCardLower {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 2*(Q : ℝ) ≤ N) (s : Fin Q) :
    N/(2*(Q : ℝ)) ≤ ((residueClassesSample N Q s).card : ℝ) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNp : 0 < N := by linarith
  have h := LambertDigits.Arithmetic.Model.ModelImport.sample_card_error_sharp N Q s hNp.le hQ
  rw [LambertDigits.Profiles.Adaptive.PositiveSource.couplingProbeEqFrameProbe] at h
  have hratio : (1 : ℝ) ≤ N/(2*(Q : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by simpa using hN)
  have he : N/(Q : ℝ)=2*(N/(2*(Q : ℝ))) := by field_simp
  have hlo := (abs_lt.mp h).1
  rw [he] at hlo
  linarith

/-- Paper: cor:single-gap (Corollary 4.7), every rational odd-part
constant is strictly positive. A single genuine CRT progression and a
two-site elementary prime-square sieve provide the positive lower bound. -/
theorem tauRatioConstantPositive {a a' : ℕ} (ha : Odd a) (ha' : Odd a') :
    0 < tauRatioConstant a a' := by
  have ha0 : a ≠ 0 := by intro h; exact Nat.not_odd_zero (h ▸ ha)
  have ha'0 : a' ≠ 0 := by intro h; exact Nat.not_odd_zero (h ▸ ha')
  obtain ⟨Q,hQ,s,hcop,hpattern⟩ := tauPatternProgression a a' (by omega) (by omega)
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hphase := dyadicPhaseDensity tauFactors 1 0 (tauOddRatioSet a a')
    (tauRatioConstantPhaseDensity a a' 0)
  have hbound : ∀ᶠ N : ℝ in atTop,
      1/(8*(Q : ℝ)) ≤ dyadicEventMass (phaseEvent tauFactors 1 0 (tauOddRatioSet a a')) N := by
    filter_upwards [eventually_ge_atTop (2*(Q : ℝ)),
      progressionSquareFreeEventually Q hQ s hcop] with N hN hgood
    have hNp : 0 < N := by linarith
    have hne := residue_classes_sample_nonempty hQ hN s
    have hcpos : (0 : ℝ) < (residueClassesSample N Q s).card := by exact_mod_cast card_pos.mpr hne
    have hgood' := hgood hN
    rw [naturalAPSample, sampleEventUniform] at hgood'
    have hcount : (1/4 : ℝ)*((residueClassesSample N Q s).card : ℝ) ≤
        (((residueClassesSample N Q s).filter squareFreePairOutsideTwoThree).card : ℝ) :=
      (le_div_iff₀ hcpos).mp hgood'
    have hsub : ((residueClassesSample N Q s).filter squareFreePairOutsideTwoThree) ⊆
        ((Ioc ⌊N⌋₊ ⌊2*N⌋₊).filter (phaseEvent tauFactors 1 0 (tauOddRatioSet a a'))) := by
      intro n hn
      obtain ⟨hnAP,hnGood⟩ := mem_filter.mp hn
      obtain ⟨hnIoc,hnClass⟩ := mem_filter.mp hnAP
      have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hnIoc).1)
      have hp := hpattern n hn0 hnClass
      obtain ⟨hu,hu'⟩ := tauPatternGivesMarks ha ha' hn0 hp hnGood
      refine mem_filter.mpr ⟨hnIoc,(tauPhaseEvent hn0 a a' 0).mpr ?_⟩
      rw [hu,hu']
      ring
    have hsubR : (((residueClassesSample N Q s).filter squareFreePairOutsideTwoThree).card : ℝ) ≤
        (((Ioc ⌊N⌋₊ ⌊2*N⌋₊).filter
          (phaseEvent tauFactors 1 0 (tauOddRatioSet a a'))).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    unfold dyadicEventMass
    apply (le_div_iff₀ hNp).mpr
    calc
      1/(8*(Q : ℝ))*N = (1/4 : ℝ)*(N/(2*(Q : ℝ))) := by ring
      _ ≤ (1/4 : ℝ)*((residueClassesSample N Q s).card : ℝ) :=
        mul_le_mul_of_nonneg_left (progressionCardLower hQ hN s) (by norm_num)
      _ ≤ _ := hcount.trans hsubR
  have hκ : 1/(8*(Q : ℝ)) ≤ tauRatioConstant a a' := ge_of_tendsto hphase hbound
  exact (by positivity : (0 : ℝ) < 1/(8*(Q : ℝ))).trans_le hκ

/-- Paper: cor:single-gap (Corollary 4.7), cτ=cτ,1 is strictly positive. -/
theorem tauEqualityConstantPositive : 0 < tauRatioConstant 1 1 :=
  tauRatioConstantPositive (by decide) (by decide)

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.tauRatioConstantPositive
#print axioms LambertDigits.Pairs.FixedGap.tauEqualityConstantPositive
