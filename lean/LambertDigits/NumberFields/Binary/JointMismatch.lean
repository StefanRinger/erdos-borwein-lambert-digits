import LambertDigits.NumberFields.Binary.JointCounts
import LambertDigits.NumberFields.Binary.GroupCharacters

/-! # A positive joint count class witnesses failure of parity to be a character -/
noncomputable section
open LambertDigits.NumberFields.Ideals Finset
open scoped Classical
namespace LambertDigits.NumberFields.Binary

variable (G X Y : Type*) [Group G] [Fintype G] [Fintype X] [Fintype Y]
  [MulAction G X] [MulAction G Y]

theorem jointCountIndex_fixedPointValue (σ : G) :
    jointCountIndex X Y (fixedPointValue G X σ) (fixedPointValue G Y σ) =
      fixedPointValue G (JointAction X Y) σ := by
  apply Fin.ext
  exact (jointAction_fixedPointCount G X Y σ).symm

/-- Equal joint counts retain both original counts exactly. -/
theorem joint_fixedPointValue_eq_iff (σ τ : G) :
    fixedPointValue G (JointAction X Y) σ = fixedPointValue G (JointAction X Y) τ ↔
      fixedPointValue G X σ = fixedPointValue G X τ ∧
        fixedPointValue G Y σ = fixedPointValue G Y τ := by
  rw [← jointCountIndex_fixedPointValue G X Y σ,
    ← jointCountIndex_fixedPointValue G X Y τ, jointCountIndex_eq_iff]

/-- One literal joint fixed-point class has positive
mass and consists entirely of mismatches with any actual sign character
whose value is determined by the second fixed-point count.
-/
theorem exists_positive_joint_mismatch_class (d : BinaryActionData G X)
    (hbad : ¬ d.IsParityCharacter) (ψ : G →* ℂ)
    (hψ : ∀ σ τ : G, fixedPointCount G Y σ = fixedPointCount G Y τ → ψ σ = ψ τ) :
    ∃ f : CountValue (Fintype.card (JointAction X Y)),
      0 < fixedPointDistribution G (JointAction X Y) f ∧
        ∀ σ : G, fixedPointValue G (JointAction X Y) σ = f →
          ψ σ ≠ (d.paritySign σ : ℂ) := by
  have hex : ∃ σ : G, ψ σ ≠ (d.paritySign σ : ℂ) := by
    by_contra hn
    push_neg at hn
    exact hbad ⟨ψ, hn⟩
  obtain ⟨τ, hτ⟩ := hex
  refine ⟨fixedPointValue G (JointAction X Y) τ,
    (fixedPointDistribution_pos_iff G (JointAction X Y) _).mpr ⟨τ, rfl⟩, ?_⟩
  intro σ hσ
  obtain ⟨hx, hy⟩ := (joint_fixedPointValue_eq_iff G X Y σ τ).mp hσ
  have hcount : fixedPointCount G X σ = fixedPointCount G X τ := congrArg Fin.val hx
  have he : d.exponent σ = d.exponent τ := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    change 2 ^ d.exponent σ = 2 ^ d.exponent τ
    rw [d.binary, d.binary, hcount]
  have hp : d.paritySign σ = d.paritySign τ := by
    change (-1 : ℝ) ^ d.exponent σ = (-1 : ℝ) ^ d.exponent τ
    rw [he]
  rw [hψ σ τ (congrArg Fin.val hy), hp]
  exact hτ

end LambertDigits.NumberFields.Binary
