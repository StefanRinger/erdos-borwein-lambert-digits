import LambertDigits.Profiles.Adaptive.CounterEvents
import LambertDigits.Profiles.Adaptive.RemainderEvents

/-! # The complete common window event of Lemma
-/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Averages LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu lambda_tendsto)
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:window (Lemma F.31(c)), the literal common counter and
remainder event, without a choice of coupling in its definition.
-/
def commonEvent (B : ℕ) (f : ℕ → ℕ) (ε Y : ℝ) (n : ℕ) : Prop :=
  (∀ j : Offset (offsets B Y),
    |(count (offsets B Y) (primeWindow Y) n j : ℝ) - mu Y| ≤ concentrationRadius ε Y) ∧
  (∀ j : Offset (offsets B Y), (remainder f B Y n j : ℝ) ≤ concentrationRadius ε Y)

def commonMass (B : ℕ) (f : ℕ → ℕ) (ε Y : ℝ) : ℝ :=
  (((source Y).filter (commonEvent B f ε Y)).card : ℝ) / (source Y).card

def bandMass (B : ℕ) (f : ℕ → ℕ) (Y : ℝ) : ℝ :=
  (((source Y).filter (fun n => ∀ j : Offset (offsets B Y),
    |(f (n + j.val) : ℝ) - lambda Y| ≤ lambda Y ^ (2 / 3 : ℝ) / 4)).card : ℝ) /
      (source Y).card

def commonLossBound (B : ℕ) (ε Y : ℝ) : ℝ :=
  4 / lambda Y ^ 4 + 2 * lengthConstant B *
    (lambda Y * exp (-(ε ^ 2 / 36) * nu Y ^ 2)) +
  20 * exp 9 * lengthConstant B *
    (lambda Y * exp ((21 / 2 : ℝ) * nu Y -
      (log (3 / 2 : ℝ) * ε / 9) * sqrt (lambda Y) * nu Y))

theorem commonLossTendsto (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (commonLossBound B ε) atTop (𝓝 0) := by
  have hfirst : Tendsto (fun Y => 4 / lambda Y ^ 4) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp lambda_tendsto).const_div_atTop 4
  have hsecond := (poissonUnionRateTendsto (by positivity : 0 < ε ^ 2 / 36)).const_mul
    (2 * lengthConstant B)
  have hthird := (remainderUnionRateTendsto (21 / 2 : ℝ)
    (show 0 < log (3 / 2 : ℝ) * ε / 9 by
      have hlog : 0 < log (3 / 2 : ℝ) := log_pos (by norm_num)
      positivity)).const_mul (20 * exp 9 * lengthConstant B)
  unfold commonLossBound
  simpa only [zero_mul, mul_zero, add_zero] using
    (hfirst.add hsecond).add hthird

/-- Paper: lem:window (Lemma F.31(c)), the complete probability bound
for the literal common event on the original integer source.
-/
theorem commonMassBounds {B : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      1 - commonLossBound B ε Y ≤ commonMass B f ε Y ∧ commonMass B f ε Y ≤ 1 := by
  filter_upwards [commonCounterBound hB hε, commonRemainderBound hB hf hε]
    with Y hcounter hrest
  obtain ⟨hY, hcounter⟩ := hcounter
  obtain ⟨_, hrest⟩ := hrest
  have heq : commonMass B f ε Y = sampleEvent (sourceSample Y hY) (commonEvent B f ε Y) :=
    (sampleEventUniform _ (sourceNonempty hY) _).symm
  rw [heq]
  refine ⟨?_, sampleEventLeOne _ _⟩
  have hbad : sampleEvent (sourceSample Y hY) (fun n => ¬commonEvent B f ε Y n) ≤
      commonLossBound B ε Y := by
    have hevent : (fun n => ¬commonEvent B f ε Y n) =
        (fun n => (∃ j : Offset (offsets B Y), concentrationRadius ε Y <
          |(count (offsets B Y) (primeWindow Y) n j : ℝ) - mu Y|) ∨
          (∃ j : Offset (offsets B Y), concentrationRadius ε Y < (remainder f B Y n j : ℝ))) := by
      funext n
      simp only [commonEvent, not_and_or, not_forall, not_le]
    rw [hevent]
    exact (sampleEventOr _ _ _).trans (add_le_add hcounter hrest)
  rw [sampleEventComplement] at hbad
  linarith

/-- Paper: lem:window (Lemma F.31(c)), probability of the literal common
counter-and-remainder event tends to one through every real scale.
-/
theorem commonMassTendsto {B : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (commonMass B f ε) atTop (𝓝 1) := by
  have hlower : Tendsto (fun Y => 1 - commonLossBound B ε Y) atTop (𝓝 1) := by
    simpa only [sub_zero] using (commonLossTendsto B hε).const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
    ((commonMassBounds hB hf hε).mono (fun _ h => h.1))
    ((commonMassBounds hB hf hε).mono (fun _ h => h.2))

/-- Paper: lem:window (Lemma F.31(c)), the common event lies in the
stated tighter band for the actual factor count.
-/
theorem commonEventSubsetTight {B : ℕ} {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ε Y : ℝ} (hmu : |mu Y - lambda Y| ≤ concentrationRadius ε Y)
    (n : ℕ) (hn : commonEvent B f ε Y n) (j : Offset (offsets B Y)) :
    |(f (n + j.val) : ℝ) - lambda Y| ≤ ε * sqrt (lambda Y) * nu Y := by
  have hread : (f (n + j.val) : ℝ) =
      (count (offsets B Y) (primeWindow Y) n j : ℝ) + (remainder f B Y n j : ℝ) := by
    exact_mod_cast (counterAddRemainder hf B Y n j).symm
  have hU := abs_le.mp (hn.1 j)
  have hμ := abs_le.mp hmu
  have hR := hn.2 j
  have hR0 : (0 : ℝ) ≤ remainder f B Y n j := Nat.cast_nonneg _
  rw [hread]
  unfold concentrationRadius at *
  apply abs_le.mpr
  constructor <;> linarith

theorem tightRadiusLeBandEventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      ε * sqrt (lambda Y) * nu Y ≤ lambda Y ^ (2 / 3 : ℝ) / 4 := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).tendsto_div_nhds_zero
  have hsmall := (hlog.comp lambda_tendsto).eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * ε)))
  filter_upwards [hsmall, lambda_tendsto.eventually_gt_atTop 0] with Y hsmall hlam
  change nu Y / lambda Y ^ (1 / 6 : ℝ) ≤ 1 / (4 * ε) at hsmall
  have hroot : 0 ≤ sqrt (lambda Y) := sqrt_nonneg _
  have hpow : 0 < lambda Y ^ (1 / 6 : ℝ) := rpow_pos_of_pos hlam _
  have hbound := (div_le_div_iff₀ hpow (by positivity : 0 < 4 * ε)).mp hsmall
  have hmul := mul_le_mul_of_nonneg_right hbound hroot
  have heq : lambda Y ^ (1 / 6 : ℝ) * sqrt (lambda Y) = lambda Y ^ (2 / 3 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_add hlam]
    norm_num
  rw [one_mul, heq] at hmul
  nlinarith

/-- Paper: lem:window (Lemma F.31(c)), both inclusions of the literal
common event, uniformly in its point and every coordinate.
-/
theorem commonEventInclusions {B : ℕ} {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ n : ℕ, commonEvent B f ε Y n →
      (∀ j : Offset (offsets B Y),
        |(f (n + j.val) : ℝ) - lambda Y| ≤ ε * sqrt (lambda Y) * nu Y) ∧
      (∀ j : Offset (offsets B Y),
        |(f (n + j.val) : ℝ) - lambda Y| ≤ lambda Y ^ (2 / 3 : ℝ) / 4) := by
  filter_upwards [concentrationRadiusData hε, tightRadiusLeBandEventually hε]
    with Y hrad hband n hn
  have ht := fun j => commonEventSubsetTight hf hrad.2.2.2.1 n hn j
  exact ⟨ht, fun j => (ht j).trans hband⟩

/-- Paper: lem:window (Lemma F.31(c)), the wider common arithmetic band
also has probability tending to one through every real scale.
-/
theorem bandMassTendsto {B : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f) :
    Tendsto (bandMass B f) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (commonMassTendsto hB hf (by norm_num : (0 : ℝ) < 1)) tendsto_const_nhds
  · filter_upwards [commonEventInclusions hf (by norm_num : (0 : ℝ) < 1)] with Y hinc
    unfold commonMass bandMass
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (hinc n (mem_filter.mp hn).2).2⟩
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y hY
    unfold bandMass
    apply (div_le_one (by exact_mod_cast (sourceNonempty hY).card_pos :
      (0 : ℝ) < (source Y).card)).mpr
    exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

end LambertDigits.Profiles.Adaptive.Window
#print axioms LambertDigits.Profiles.Adaptive.Window.commonMassBounds
#print axioms LambertDigits.Profiles.Adaptive.Window.commonMassTendsto
#print axioms LambertDigits.Profiles.Adaptive.Window.commonEventInclusions
#print axioms LambertDigits.Profiles.Adaptive.Window.bandMassTendsto
