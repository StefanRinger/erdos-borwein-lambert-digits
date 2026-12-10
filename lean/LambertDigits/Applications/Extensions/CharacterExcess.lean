
import LambertDigits.Applications.Extensions.CharacterFourierTest

noncomputable section
open Finset Filter LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology NNReal
namespace LambertDigits.Applications.Extensions
/-- Paper: rem:res-partial-scope (Remark G.5), the actual original
Ex₁ cannot tend to zero on any nontrivial countably generated scale filter.
The prime Abel adapter is supplied by the closed Gaussian Mertens theorem.
-/
theorem modFourExcessNotTendstoZero (hAbel : ModFourPrimeAbelBound)
    {l : Filter ℝ} [l.IsCountablyGenerated] [NeBot l] (hl : l ≤ atTop) :
    ¬ Tendsto ((modFourPureData hAbel).paperExcess 1 1) l (𝓝 0) := by
  intro hex
  let ψ : Fin (LambertDigits.Binary.phasePeriod 1 2) :=
    ⟨0, LambertDigits.Binary.phasePeriod_pos (r := 1) (by norm_num : 1 ≤ 2)⟩
  have hchar (S : Finset (Fin 4)) :
      Tendsto (fun Y => LambertDigits.Pairs.Arithmetic.centeredMarkedPhaseMean (modFourPureData hAbel)
        1 1 4 ψ.val (modFourSubsetDirection S) Y) l
        (𝓝 ((Complex.exp (-2)) ^ S.card)) := by
    have h := LambertDigits.Pairs.Arithmetic.centeredPhaseCharacteristic (modFourPureData hAbel)
      1 1 4 (by norm_num) (by norm_num) (by norm_num) hl hex ψ (modFourSubsetDirection S)
    simpa only [modFourSubsetPoisson] using h
  have hsum := tendsto_finset_sum (univ : Finset (Fin 4)).powerset
    (fun S _ => (hchar S).const_mul ((-1 : ℂ) ^ S.card))
  rw [modFourTargetExpansion] at hsum
  have hz : Tendsto (fun _ : ℝ => (0 : ℂ)) l
      (𝓝 (((1 : ℂ) - Complex.exp (-2)) ^ 4)) := by
    apply hsum.congr
    intro Y
    exact modFourPhasePolynomialZero hAbel ψ.val Y
  have heq : (0 : ℂ) = ((1 : ℂ) - Complex.exp (-2)) ^ 4 :=
    tendsto_nhds_unique tendsto_const_nhds hz
  exact modFourTargetNonzero heq.symm

/-- Paper: rem:res-partial-scope (Remark G.5), the original excess
is bounded below by some fixed positive constant at all sufficiently large
real scales. No limit of the excess is asserted.
-/
theorem modFourExcessEventuallyPositive (hAbel : ModFourPrimeAbelBound) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ Y : ℝ in atTop,
      ε ≤ (modFourPureData hAbel).paperExcess 1 1 Y := by
  by_contra hnone
  have hfail (ε : ℝ) (hε : 0 < ε) :
      ¬ ∀ᶠ Y : ℝ in atTop, ε ≤ (modFourPureData hAbel).paperExcess 1 1 Y := by
    intro he
    exact hnone ⟨ε, hε, he⟩
  have hchoose (n : ℕ) : ∃ Y : ℝ, (n : ℝ) ≤ Y ∧
      (modFourPureData hAbel).paperExcess 1 1 Y < 1 / ((n : ℝ) + 1) := by
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hf : ∃ᶠ Y : ℝ in atTop,
        (modFourPureData hAbel).paperExcess 1 1 Y < 1 / ((n : ℝ) + 1) := by
      change ¬ ∀ᶠ Y : ℝ in atTop,
        ¬ (modFourPureData hAbel).paperExcess 1 1 Y < 1 / ((n : ℝ) + 1)
      simpa only [not_lt] using hfail (1 / ((n : ℝ) + 1)) hε
    obtain ⟨Y, hY⟩ := (hf.and_eventually (eventually_ge_atTop (n : ℝ))).exists
    exact ⟨Y, hY.2, hY.1⟩
  choose Y hYlower hYsmall using hchoose
  have hY : Tendsto Y atTop atTop :=
    tendsto_atTop_mono hYlower (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hzero : Tendsto (fun n : ℕ => (modFourPureData hAbel).paperExcess 1 1 (Y n))
      atTop (𝓝 0) :=
    squeeze_zero (fun n => (modFourPureData hAbel).paperExcess_nonneg 1 1 (Y n))
      (fun n => (hYsmall n).le) hinv
  apply modFourExcessNotTendstoZero hAbel (l := Filter.map Y atTop) hY
  rw [Filter.tendsto_map'_iff]
  exact hzero

/-- Paper: rem:res-partial-scope (Remark G.5), the literal strict
positive liminf of the actual original Ex₁ across all real scales.
The prime Abel/Mertens adapter remains explicit until separately discharged.
-/
theorem modFourExcessLiminfPositive (hAbel : ModFourPrimeAbelBound) :
    (0 : EReal) < Filter.liminf
      (fun Y : ℝ => ((modFourPureData hAbel).paperExcess 1 1 Y : EReal)) atTop := by
  obtain ⟨ε, hε, he⟩ := modFourExcessEventuallyPositive hAbel
  have hlim := LambertDigits.Pairs.Arithmetic.realLiminfLowerOfEpsilon atTop
    ((modFourPureData hAbel).paperExcess 1 1) ε (fun δ hδ =>
      he.mono (fun Y hY => by linarith))
  exact (show (0 : EReal) < (ε : EReal) by exact_mod_cast hε).trans_le hlim

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.modFourExcessNotTendstoZero
#print axioms LambertDigits.Applications.Extensions.modFourExcessEventuallyPositive
#print axioms LambertDigits.Applications.Extensions.modFourExcessLiminfPositive
