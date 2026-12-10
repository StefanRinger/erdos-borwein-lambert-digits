import LambertDigits.Profiles.Adaptive.SharpnessStages
import LambertDigits.Profiles.Adaptive.Definitions
import Mathlib.Data.Nat.Pairing

/-! # Repeating every base and factor-count pair with divergent integer masses -/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34), the base in
the explicit countable schedule.
-/
def sharpnessStageBase (k : ℕ) : ℕ := (Nat.unpair k).1/2+2

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual
factor counter in the explicit countable schedule.
-/
def sharpnessStageCount (k : ℕ) : ℕ → ℕ :=
  if (Nat.unpair k).1%2=0 then ArithmeticFunction.cardDistinctFactors
  else ArithmeticFunction.cardFactors

/-- Paper: rem:profile-window-sharpness (Remark F.34), the prescribed
integer stage mass; the index starts at one to keep every bump radius positive.
-/
def sharpnessStageAmplitude (k : ℕ) : ℕ := sharpnessStageBase k^(k+1)

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessStageBaseLower (k : ℕ) : 2≤sharpnessStageBase k := by
  unfold sharpnessStageBase
  omega

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessStageCountValid (k : ℕ) : IsFactorCount (sharpnessStageCount k) := by
  unfold sharpnessStageCount IsFactorCount
  split_ifs <;> simp

/-- Paper: rem:profile-window-sharpness (Remark F.34), every fixed
omega/base pair recurs on an explicit unbounded sequence of stages.
-/
theorem sharpnessOmegaOccurrence {B : ℕ} (hB : 2≤B) (t : ℕ) :
    sharpnessStageBase (Nat.pair (2*(B-2)) t)=B ∧
      sharpnessStageCount (Nat.pair (2*(B-2)) t)=ArithmeticFunction.cardDistinctFactors := by
  simp only [sharpnessStageBase,sharpnessStageCount,Nat.unpair_pair]
  have hdiv : (2*(B-2))/2+2=B := by omega
  have hmod : (2*(B-2))%2=0 := by omega
  exact ⟨hdiv,by rw [if_pos hmod]⟩

/-- Paper: rem:profile-window-sharpness (Remark F.34), every fixed
Omega/base pair recurs on an explicit unbounded sequence of stages.
-/
theorem sharpnessBigOmegaOccurrence {B : ℕ} (hB : 2≤B) (t : ℕ) :
    sharpnessStageBase (Nat.pair (2*(B-2)+1) t)=B ∧
      sharpnessStageCount (Nat.pair (2*(B-2)+1) t)=ArithmeticFunction.cardFactors := by
  simp only [sharpnessStageBase,sharpnessStageCount,Nat.unpair_pair]
  have hdiv : (2*(B-2)+1)/2+2=B := by omega
  have hmod : ¬(2*(B-2)+1)%2=0 := by omega
  exact ⟨hdiv,by rw [if_neg hmod]⟩

/-- Paper: rem:profile-window-sharpness (Remark F.34), each prescribed
pair occurs arbitrarily far out in the actual single schedule.
-/
theorem sharpnessPairOccurrencesTendsto (code : ℕ) :
    Tendsto (fun t : ℕ => Nat.pair code t) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop k] with t ht
  exact ht.trans (Nat.right_le_pair _ _)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual
stage masses are positive integers with a uniform lower exponential envelope.
-/
theorem sharpnessStageAmplitudeLower (k : ℕ) :
    2^(k+1)≤sharpnessStageAmplitude k :=
  Nat.pow_le_pow_left (sharpnessStageBaseLower k) (k+1)

/-- Paper: rem:profile-window-sharpness (Remark F.34), stage masses
diverge even though the repeated base schedule is not monotone.
-/
theorem sharpnessStageAmplitudeTendsto :
    Tendsto (fun k : ℕ => (sharpnessStageAmplitude k : ℝ)) atTop atTop := by
  have hpow : ∀k : ℕ,k+1≤2^k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      have hk : 0≤k := Nat.zero_le _
      nlinarith
  have hnat : Tendsto sharpnessStageAmplitude atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hn.trans ((Nat.le_add_right n 2).trans
      ((hpow (n+1)).trans (sharpnessStageAmplitudeLower n)))
  exact tendsto_natCast_atTop_atTop.comp hnat

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sharpnessOmegaOccurrence
#print axioms LambertDigits.Profiles.Adaptive.sharpnessBigOmegaOccurrence
#print axioms LambertDigits.Profiles.Adaptive.sharpnessStageAmplitudeTendsto
