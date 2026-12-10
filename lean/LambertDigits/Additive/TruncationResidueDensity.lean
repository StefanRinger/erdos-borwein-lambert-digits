import LambertDigits.Additive.PrimePreservingActive
import LambertDigits.Additive.ResidueMassOne

/-! # The actual residue densities under prime-preserving truncation -/
noncomputable section
open Filter Finset LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), unchanged
prime values preserve the entire exceptional-prime reciprocal weight. -/
theorem primePreservingResidueError {f w : ℕ → ℕ}
    (hprime : ∀ p : ℕ, p.Prime → f p = w p) (g : ℕ) :
    primeResidueErrorWeight f g = primeResidueErrorWeight w g := by
  funext p
  by_cases hp : p.Prime
  · simp only [primeResidueErrorWeight, hp, hprime p hp]
  · simp only [primeResidueErrorWeight, hp, false_and, ite_false]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
original and truncated source-image phase frequencies differ only on
the original wild sources, uniformly in the positive-prefix length. -/
theorem truncationResidueProportionError {w : ℕ → ℕ} (hw : additive w)
    (P k g b N : ℕ) :
    |LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => (n+w n)%g=b) N -
      LambertDigits.Resonance.ZeroBlocks.predicateProportion
        (fun n => (n+primePreservingTruncation w P k n)%g=b) N| ≤
      LambertDigits.Binary.badTypeError P k := by
  have hc := LambertDigits.Resonance.ZeroBlocks.abs_filter_card_sub_le (Ioc 0 N)
    (fun n => (n+w n)%g=b)
    (fun n => (n+primePreservingTruncation w P k n)%g=b)
    (LambertDigits.Binary.badType P k) (fun n hn hgood => by
      rw [primePreservingTruncationAgrees hw P k
        (Nat.ne_of_gt (mem_Ioc.mp hn).1) hgood])
  unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [←sub_div,abs_div,hNabs]
  have hdiv := div_le_div_of_nonneg_right hc (Nat.cast_nonneg N)
  exact hdiv.trans (LambertDigits.Binary.badType_prefix_mean_le P k N)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
two literal natural residue densities differ by at most the fixed
wild-source error. Their existence is proved before this limit passage. -/
theorem truncationResidueDensityError {w : ℕ → ℕ} (hw : additive w)
    (P k : ℕ) (hk : 1 ≤ k) {g : ℕ} (hg : 0 < g)
    (hs : Summable (primeResidueErrorWeight w g)) (b : ℕ) :
    |shiftResidueDensity w g b -
      shiftResidueDensity (primePreservingTruncation w P k) g b| ≤
      LambertDigits.Binary.badTypeError P k := by
  have hprime : ∀ p : ℕ, p.Prime → primePreservingTruncation w P k p = w p :=
    fun _ hp => primePreservingTruncationPrime w P hk hp
  have hsf : Summable (primeResidueErrorWeight (primePreservingTruncation w P k) g) := by
    rw [primePreservingResidueError hprime g]
    exact hs
  have ht := ((shiftResidueProportionTendsto hw hg hs b).sub
    (shiftResidueProportionTendsto (primePreservingTruncationAdditive w P k) hg hsf b)).abs
  exact le_of_tendsto ht (Eventually.of_forall
    (fun N => truncationResidueProportionError hw P k g b N))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), removing
the fixed prime-power cuts recovers the original phase rate. -/
theorem truncationResidueDensityTendsto {w : ℕ → ℕ} (hw : additive w)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g)) (b : ℕ) :
    Tendsto (fun P : ℕ => shiftResidueDensity (primePreservingTruncation w P (2*P)) g b)
      atTop (𝓝 (shiftResidueDensity w g b)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    ?_ LambertDigits.Binary.badTypeError_diagonal_tendsto_zero
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with P hP
  simpa only [Real.norm_eq_abs,abs_sub_comm] using
    truncationResidueDensityError hw P (2*P) (by omega) hg hs b

end LambertDigits.Additive
#print axioms LambertDigits.Additive.truncationResidueDensityError
#print axioms LambertDigits.Additive.truncationResidueDensityTendsto
