import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Patterns

/-!
# Transfer from raw exact-pattern counts

The input inequality is stated for each individual exact pattern.  This file
derives joint hit probabilities by expanding their disjoint pattern unions.
The rejected model mass is displayed explicitly; it is not confused with an
arithmetic event probability.  In the arithmetic application `Good` means
pairwise disjoint cores and is forced by primes larger than the shift span.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

def coreHit {κ : Type*} (F : Finset κ) (c : Option κ) : Prop :=
  ∃ d ∈ F, c = some d

theorem coreHit_indicator {κ : Type*} (F : Finset κ) (c : Option κ) :
    (if coreHit F c then (1 : ℝ) else 0) =
      ∑ d ∈ F, if c = some d then (1 : ℝ) else 0 := by
  classical
  cases c with
  | none => simp [coreHit]
  | some a => simp [coreHit, sum_ite_eq]

theorem jointHit_indicator {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → Finset κ) (c : ι → Option κ) :
    (if ∀ i, coreHit (F i) (c i) then (1 : ℝ) else 0) =
      ∑ d ∈ Fintype.piFinset F, if ∀ i, c i = some (d i) then (1 : ℝ) else 0 := by
  classical
  calc
    _ = ∏ i, if coreHit (F i) (c i) then (1 : ℝ) else 0 := by
      simp only [prod_boole, mem_univ, forall_true_left]
    _ = ∏ i, ∑ d ∈ F i, if c i = some d then (1 : ℝ) else 0 := by
      apply prod_congr rfl
      intro i hi
      exact coreHit_indicator (F i) (c i)
    _ = ∑ d ∈ Fintype.piFinset F, ∏ i, if c i = some (d i) then (1 : ℝ) else 0 :=
      prod_univ_sum F _
    _ = _ := by simp only [prod_boole, mem_univ, forall_true_left]

noncomputable def patternMass {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset Ω) (w : Ω → ℝ) (c : Ω → ι → Option κ) (d : ι → κ) : ℝ :=
  ∑ n ∈ s, w n * (if ∀ i, c n i = some (d i) then 1 else 0)

noncomputable def jointHitMass {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset Ω) (w : Ω → ℝ) (c : Ω → ι → Option κ) (F : ι → Finset κ) : ℝ :=
  ∑ n ∈ s, w n * (if ∀ i, coreHit (F i) (c n i) then 1 else 0)

theorem jointHitMass_eq_sum_patterns {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset Ω) (w : Ω → ℝ) (c : Ω → ι → Option κ) (F : ι → Finset κ) :
    jointHitMass s w c F = ∑ d ∈ Fintype.piFinset F, patternMass s w c d := by
  classical
  unfold jointHitMass patternMass
  simp_rw [jointHit_indicator, mul_sum]
  exact sum_comm

theorem patternMass_eq_zero_of_unsupported {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset Ω) (w : Ω → ℝ) (c : Ω → ι → Option κ)
    (Good : (ι → κ) → Prop) (d : ι → κ)
    (hsupport : ∀ n ∈ s, (∀ i, c n i = some (d i)) → Good d)
    (hnot : ¬Good d) : patternMass s w c d = 0 := by
  classical
  unfold patternMass
  apply sum_eq_zero
  intro n hn
  have h : ¬∀ i, c n i = some (d i) := fun he => hnot (hsupport n hn he)
  simp [h]

theorem jointHitMass_eq_supported {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset Ω) (w : Ω → ℝ) (c : Ω → ι → Option κ) (F : ι → Finset κ)
    (Good : (ι → κ) → Prop)
    (hsupport : ∀ d ∈ Fintype.piFinset F, ∀ n ∈ s,
      (∀ i, c n i = some (d i)) → Good d) :
    jointHitMass s w c F =
      ∑ d ∈ (Fintype.piFinset F).filter Good, patternMass s w c d := by
  classical
  rw [jointHitMass_eq_sum_patterns, sum_filter]
  apply sum_congr rfl
  intro d hd
  by_cases hg : Good d
  · simp [hg]
  · rw [if_neg hg]
    exact patternMass_eq_zero_of_unsupported s w c Good d (hsupport d hd) hg

theorem raw_pattern_sum_bounds {α : Type*} (s : Finset α)
    (actual model : α → ℝ) (ε R : ℝ)
    (hraw : ∀ d ∈ s, |actual d - model d| ≤ ε * model d + R) :
    (1 - ε) * (∑ d ∈ s, model d) - s.card * R ≤ ∑ d ∈ s, actual d ∧
      (∑ d ∈ s, actual d) ≤ (1 + ε) * (∑ d ∈ s, model d) + s.card * R := by
  have hlo : ∀ d ∈ s, (1 - ε) * model d - R ≤ actual d := by
    intro d hd
    have h := (abs_le.mp (hraw d hd)).1
    linarith
  have hhi : ∀ d ∈ s, actual d ≤ (1 + ε) * model d + R := by
    intro d hd
    have h := (abs_le.mp (hraw d hd)).2
    linarith
  constructor
  · have h := sum_le_sum hlo
    simpa only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] using h
  · have h := sum_le_sum hhi
    simpa only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] using h

theorem model_pattern_product {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → Finset κ) (kappa : ι → κ → ℝ) :
    (∑ d ∈ Fintype.piFinset F, ∏ i, kappa i (d i)) =
      ∏ i, ∑ d ∈ F i, kappa i d := by
  classical
  exact (prod_univ_sum F kappa).symm

theorem jointHitMass_bounds_from_raw {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset Ω) (w : Ω → ℝ) (c : Ω → ι → Option κ) (F : ι → Finset κ)
    (Good : (ι → κ) → Prop) (kappa : ι → κ → ℝ) (ε R : ℝ)
    (hsupport : ∀ d ∈ Fintype.piFinset F, ∀ n ∈ s,
      (∀ i, c n i = some (d i)) → Good d)
    (hraw : ∀ d ∈ Fintype.piFinset F, Good d →
      |patternMass s w c d - ∏ i, kappa i (d i)| ≤
        ε * (∏ i, kappa i (d i)) + R) :
    let admissible := (Fintype.piFinset F).filter Good
    let collision := ∑ d ∈ (Fintype.piFinset F).filter (fun d => ¬Good d),
      ∏ i, kappa i (d i)
    (1 - ε) * ((∏ i, ∑ d ∈ F i, kappa i d) - collision) - admissible.card * R ≤
      jointHitMass s w c F ∧
    jointHitMass s w c F ≤
      (1 + ε) * ((∏ i, ∑ d ∈ F i, kappa i d) - collision) + admissible.card * R := by
  classical
  dsimp only
  have hsplit := sum_filter_add_sum_filter_not (Fintype.piFinset F) Good
    (fun d => ∏ i, kappa i (d i))
  rw [model_pattern_product] at hsplit
  have hmodel : (∑ d ∈ (Fintype.piFinset F).filter Good, ∏ i, kappa i (d i)) =
      (∏ i, ∑ d ∈ F i, kappa i d) -
        ∑ d ∈ (Fintype.piFinset F).filter (fun d => ¬Good d), ∏ i, kappa i (d i) := by
    linarith
  have h := raw_pattern_sum_bounds ((Fintype.piFinset F).filter Good)
    (patternMass s w c) (fun d => ∏ i, kappa i (d i)) ε R (by
      intro d hd
      exact hraw d (mem_filter.mp hd).1 (mem_filter.mp hd).2)
  rw [hmodel, ← jointHitMass_eq_supported s w c F Good hsupport] at h
  exact h

end LambertDigits.Digits.Foundation.Resonant
