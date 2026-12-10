import LambertDigits.MultiValue.Model.Class
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Moving finitely many actual prime factors into the exceptional set

finite index or discriminant exceptions may be
absorbed into the exceptional set. The actual original local factor becomes
the new exceptional factor; the coefficient sequence is preserved exactly.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.MultiValue.Model

/-- Removing a finite prime set loses at most its literal reciprocal mass. -/
theorem activePrimeSum_diff_finset_lower (P : Set ℕ) (F : Finset ℕ) (x : ℝ) :
    LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x - ∑ p ∈ F, (p : ℝ)⁻¹ ≤
      LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum (P \ (F : Set ℕ)) x := by
  classical
  letI : DecidablePred (fun p : ℕ => p ∈ P \ (F : Set ℕ)) :=
    fun _ => Classical.propDecidable _
  let T := (⌊x⌋₊).primesLE.filter (fun p => p ∈ P)
  have hnew : (⌊x⌋₊).primesLE.filter (fun p => p ∈ P \ (F : Set ℕ)) = T \ F := by
    ext p
    simp [T, and_assoc]
  have hsplit := Finset.sum_inter_add_sum_sdiff T F (fun p : ℕ => (p : ℝ)⁻¹)
  have hsmall : (∑ p ∈ T ∩ F, (p : ℝ)⁻¹) ≤ ∑ p ∈ F, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  unfold LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum
  rw [hnew]
  change (∑ p ∈ T, (p : ℝ)⁻¹) - _ ≤ _
  linarith

theorem activePrimeSum_diff_finset_le (P : Set ℕ) (F : Finset ℕ) (x : ℝ) :
    LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum (P \ (F : Set ℕ)) x ≤
      LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x := by
  classical
  letI : DecidablePred (fun p : ℕ => p ∈ P \ (F : Set ℕ)) :=
    fun _ => Classical.propDecidable _
  unfold LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp, hP, hF⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, hP⟩
  · intro p _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg p)

/-- Divergence survives removal of any finite set, without a density hypothesis. -/
theorem activePrimeDivergence_diff_finset {P : Set ℕ}
    (hP : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) (F : Finset ℕ) :
    LambertDigits.Normality.Divergence.ActivePrimeDivergence (P \ (F : Set ℕ)) := by
  have hlim : Tendsto (fun x : ℝ => LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x -
      ∑ p ∈ F, (p : ℝ)⁻¹) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-(∑ p ∈ F, (p : ℝ)⁻¹)) hP
  exact tendsto_atTop_mono' atTop
    (Eventually.of_forall (activePrimeSum_diff_finset_lower P F)) hlim

theorem activePrimes_diff_finset {r : ℕ} (P : Fin r → Set ℕ) (F : Finset ℕ) :
    activePrimes (fun b => P b \ (F : Set ℕ)) = activePrimes P \ (F : Set ℕ) := by
  ext p
  simp only [activePrimes, Set.mem_setOf_eq, Set.mem_diff, mem_coe, exists_and_right]

namespace MultiValueData

variable {r : ℕ} {a : Fin r → ℕ} (d : MultiValueData a)

/-- Add finitely many prime exceptions, retaining each actual original local factor. -/
def addExceptions (F : Finset ℕ) (hF : ∀ p ∈ F, Nat.Prime p) : MultiValueData a where
  rank_pos := d.rank_pos
  two_le_value := d.two_le_value
  S₀ := d.S₀ ∪ F
  S₀_prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact d.S₀_prime p hp
    · exact hF p hp
  P := fun b => d.P b \ (F : Set ℕ)
  P_prime := fun b p hp => d.P_prime b p hp.1
  P_disjoint := by
    intro b p hp hmem
    rcases Finset.mem_union.mp hmem with hs | hf
    · exact d.P_disjoint b p hp.1 hs
    · exact hp.2 hf
  P_pairwise := by
    intro b c hbc
    apply Set.disjoint_left.mpr
    intro p hb hc
    exact Set.disjoint_left.mp (d.P_pairwise hbc) hb.1 hc.1
  G := d.G
  H := d.localFactor
  G_zero := by
    intro p hp hnot
    exact d.G_zero p hp (fun h => hnot (Finset.mem_union_left F h))
  G_one_active := fun b p hp => d.G_one_active b p hp.1
  G_one_inactive := by
    intro p hp hnot hactive
    apply d.G_one_inactive p hp
    · exact fun h => hnot (Finset.mem_union_left F h)
    · intro hmem
      apply hactive
      rw [activePrimes_diff_finset]
      exact ⟨hmem, fun h => hnot (Finset.mem_union_right d.S₀ h)⟩
  H_zero := by
    intro p hp
    by_cases hs : p ∈ d.S₀
    · simpa only [localFactor, if_pos hs] using d.H_zero p hs
    · have hfp : p ∈ F := (Finset.mem_union.mp hp).resolve_left hs
      simp only [localFactor, if_neg hs, d.G_zero p (hF p hfp) hs, Nat.cast_one,
        ne_eq, one_ne_zero, not_false_eq_true]
  K := d.K
  two_le_K := d.two_le_K
  value_le_K := d.value_le_K
  C := fun p => if p ∈ d.S₀ then d.C p else 1
  one_le_C := by
    intro p _
    split_ifs with hs
    · exact d.one_le_C p hs
    · rfl
  G_growth := by
    intro p hp hnot v
    exact d.G_growth p hp (fun h => hnot (Finset.mem_union_left F h)) v
  H_growth := by
    intro p hp v
    by_cases hs : p ∈ d.S₀
    · simpa only [localFactor, if_pos hs] using d.H_growth p hs v
    · have hfp : p ∈ F := (Finset.mem_union.mp hp).resolve_left hs
      simpa only [localFactor, if_neg hs, Int.cast_natCast, one_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (d.G p v))] using
          d.G_growth p (hF p hfp) hs v
  active_divergence := by
    rw [activePrimes_diff_finset]
    exact activePrimeDivergence_diff_finset d.active_divergence F

@[simp] theorem addExceptions_localFactor (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p) (p v : ℕ) :
    (d.addExceptions F hF).localFactor p v = d.localFactor p v := by
  by_cases hp : p ∈ d.S₀ <;>
    simp [localFactor, addExceptions, hp, Finset.mem_union]

theorem addExceptions_activePrimes (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p) :
    (d.addExceptions F hF).P₀ = d.P₀ \ (F : Set ℕ) :=
  activePrimes_diff_finset d.P F

/-- A finite product form which includes precisely the exceptional and nonzero valuations. -/
theorem coeff_eq_prod_union_localFactor (n : ℕ) :
    d.coeff n = ∏ p ∈ d.S₀ ∪ n.factorization.support,
      d.localFactor p (n.factorization p) := by
  have hdis : Disjoint d.S₀ (n.factorization.support \ d.S₀) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hq).2 hp
  have hunion : d.S₀ ∪ (n.factorization.support \ d.S₀) =
      d.S₀ ∪ n.factorization.support := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [← hunion, Finset.prod_union hdis]
  unfold coeff
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro p hp
    simp only [localFactor, if_pos hp]
  · apply Finset.prod_congr rfl
    intro p hp
    simp only [localFactor, if_neg (Finset.mem_sdiff.mp hp).2]

/-- Every coefficient is preserved, including all exceptional valuation-zero factors. -/
@[simp] theorem addExceptions_coeff (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p) (n : ℕ) :
    (d.addExceptions F hF).coeff n = d.coeff n := by
  rw [(d.addExceptions F hF).coeff_eq_prod_union_localFactor,
    d.coeff_eq_prod_union_localFactor]
  simp_rw [d.addExceptions_localFactor F hF]
  change (∏ p ∈ (d.S₀ ∪ F) ∪ n.factorization.support,
    d.localFactor p (n.factorization p)) = _
  symm
  apply Finset.prod_subset
  · intro p hp
    simp only [Finset.mem_union] at hp ⊢
    tauto
  · intro p hp hnot
    have hs : p ∉ d.S₀ := fun h => hnot (Finset.mem_union_left _ h)
    have hn : p ∉ n.factorization.support :=
      fun h => hnot (Finset.mem_union_right _ h)
    have hf : p ∈ F := by
      simp only [Finset.mem_union] at hp
      tauto
    have hv : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hn
    simp only [hv, localFactor, if_neg hs, d.G_zero p (hF p hf) hs, Nat.cast_one]

end MultiValueData
end LambertDigits.MultiValue.Model
