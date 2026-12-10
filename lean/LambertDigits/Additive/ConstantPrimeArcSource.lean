import LambertDigits.Additive.ConstantPrimeFinitePhase
import LambertDigits.Additive.FinitePhaseModel
import LambertDigits.Additive.ScaledProfiles
import LambertDigits.Additive.ArcFourierPairs

/-! # Exact residue-sensitive source defects before any model averaging -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Additive.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- The actual source-dependent remainder: the already capped outer
prime-count difference plus the genuine bounded periodic correction. -/
def constantPrimeArcRest (weight : ℕ → ℕ) (c P k : ℕ) (X u : ℝ) (n b : ℕ) : ℝ :=
  restDelta X u n b +
    ((constantPrimeRemainder weight c P k (n + b) : ℝ) -
      constantPrimeRemainder weight c P k n) / c

/-- Its actual radius, with the fixed periodic correction chosen before
letting the real outer scale vary. -/
def constantPrimeArcRadius (weight : ℕ → ℕ) (c P k : ℕ) (X : ℝ) : ℝ :=
  (LambertDigits.Collision.w X : ℝ) + 2 * (constantPrimeRemainderBound weight c P k : ℝ) / c

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine source-dependent rest is bounded without any independence
assumption and without a separate exceptional set. -/
theorem constantPrimeArcRestAbsLe (weight : ℕ → ℕ) {c : ℕ} (hc : 0 < c)
    (P k : ℕ) (X u : ℝ) (n b : ℕ) :
    |constantPrimeArcRest weight c P k X u n b| ≤
      constantPrimeArcRadius weight c P k X := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hsub : |(constantPrimeRemainder weight c P k (n + b) : ℝ) -
      constantPrimeRemainder weight c P k n| ≤
      2 * (constantPrimeRemainderBound weight c P k : ℝ) := by
    calc
      _ ≤ |(constantPrimeRemainder weight c P k (n + b) : ℝ)| +
          |(constantPrimeRemainder weight c P k n : ℝ)| := abs_sub _ _
      _ ≤ (constantPrimeRemainderBound weight c P k : ℝ) +
          (constantPrimeRemainderBound weight c P k : ℝ) :=
        add_le_add (constantPrimeRemainderRealAbsLe weight hc P k (n + b))
          (constantPrimeRemainderRealAbsLe weight hc P k n)
      _ = _ := by ring
  unfold constantPrimeArcRest constantPrimeArcRadius
  calc
    _ ≤ |restDelta X u n b| + |((constantPrimeRemainder weight c P k (n + b) : ℝ) -
        constantPrimeRemainder weight c P k n) / c| := abs_add_le _ _
    _ ≤ (LambertDigits.Collision.w X : ℝ) +
        2 * (constantPrimeRemainderBound weight c P k : ℝ) / c := by
      apply add_le_add (restDelta_abs_le X u n b)
      rw [abs_div, abs_of_pos hcR]
      exact div_le_div_of_nonneg_right hsub hcR.le

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
On the one genuine outer-prime good event, the actual divided defect is
the middle-prime difference plus the fractional gap and the actual rest. -/
theorem constantPrimeDefectOnGood {weight : ℕ → ℕ} {c : ℕ} (hc : 0 < c)
    (P k : ℕ) (hprime : ∀ p : ℕ, p.Prime → weight p = c)
    {X u : ℝ} {n b : ℕ} (hn : 0 < n) (hg : globalGood X u n) (hb : b ≤ H X) :
    (plusDefectF (primePreservingTruncation weight P k) n b : ℝ) / c =
      (middlePrimeDifference X u n b : ℝ) + (b : ℝ) / c +
        constantPrimeArcRest weight c P k X u n b := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hω : (omega (n + b) : ℝ) - (omega n : ℝ) =
      (middlePrimeDifference X u n b : ℝ) + restDelta X u n b := by
    have h := omega_difference_on_global_good hg hb
    simp only [middlePrimeDifference, Int.cast_sub, Int.cast_natCast]
    linarith
  rw [constantPrimeDefectEq c P k hprime hn]
  push_cast
  rw [hω]
  unfold constantPrimeArcRest
  field_simp
  <;> ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The exact residue gate in the arc kernel is the literal periodic phase
equality test on every positive original source. -/
theorem constantPrimeArcKernelEq {weight : ℕ → ℕ} {c : ℕ} (hc : 0 < c)
    (P k : ℕ) (hprime : ∀ p : ℕ, p.Prime → weight p = c)
    (L : ℝ) {n : ℕ} (hn : 0 < n) (b : ℕ) :
    arcResidueKernel c L (plusDefectF (primePreservingTruncation weight P k) n b) =
      finiteColorPairTest (constantPrimeFinitePhase weight hc P k) b n *
        kernel L ((plusDefectF (primePreservingTruncation weight P k) n b : ℝ) / c) := by
  have he : constantPrimeFinitePhase weight hc P k (n : ZMod (LambertDigits.Binary.typeModulus c P k)) =
      constantPrimeFinitePhase weight hc P k ((n + b : ℕ) : ZMod (LambertDigits.Binary.typeModulus c P k)) ↔
      (c : ℤ) ∣ plusDefectF (primePreservingTruncation weight P k) n b := by
    rw [← Fin.val_inj, constantPrimeFinitePhaseNatVal, constantPrimeFinitePhaseNatVal,
      constantPrimeDefectDivisibleIff c P k hprime hn b]
    exact eq_comm
  unfold arcResidueKernel finiteColorPairTest
  simp only [he]
  split_ifs <;> simp

end LambertDigits.Additive
