import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.EntropyAlphabet
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ModelTransfer

/-!
# The true finite range of an arbitrary arithmetic remainder

A remainder may take values in an infinite type, such as a vector of
exponent multisets. Its image on the unchanged finite arithmetic sample
is finite. The packed observable below uses exactly that image, has the
same entropy, and represents every packed value by a real original sample
point. Values outside the original sample are only a harmless extension.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

namespace Sample

variable {Ω β α X : Type*} [DecidableEq β] (S : Sample Ω)

abbrev RemainderRange (W : Ω → β) := ↥(S.s.image W)

def packedRemainder (W : Ω → β) (ω : Ω) : S.RemainderRange W :=
  if hω : ω ∈ S.s then ⟨W ω,mem_image_of_mem W hω⟩ else
    ⟨W S.support_nonempty.choose,mem_image_of_mem W S.support_nonempty.choose_spec⟩

theorem packedRemainder_value (W : Ω → β) {ω : Ω} (hω : ω ∈ S.s) :
    (S.packedRemainder W ω).val = W ω := by
  simp only [packedRemainder,dif_pos hω]

/-- No artificial remainder value is inserted into the finite alphabet. -/
theorem packedRemainder_value_has_original (W : Ω → β) (w : S.RemainderRange W) :
    ∃ ω ∈ S.s, W ω = w.val := mem_image.mp w.property

theorem packedRemainder_law (W : Ω → β) (w : S.RemainderRange W) :
    S.law (S.packedRemainder W) w = S.law W w.val := by
  unfold law
  congr 1
  apply filter_congr
  intro ω hω
  rw [Subtype.ext_iff,S.packedRemainder_value W hω]

/-- Exact entropy preservation, including zero-weight original points. -/
theorem H_packedRemainder (W : Ω → β) : S.H (S.packedRemainder W) = S.H W := by
  apply le_antisymm
  · apply S.H_le_of_determined
    intro i hi j hj he
    apply Subtype.ext
    rw [S.packedRemainder_value W hi,S.packedRemainder_value W hj]
    exact he
  · apply S.H_le_of_determined
    intro i hi j hj he
    have h := congrArg (fun w : S.RemainderRange W => w.val) he
    rwa [S.packedRemainder_value W hi,S.packedRemainder_value W hj] at h

/-- Freezing the genuine finite image keeps every original code identical
on the exact original arithmetic support. -/
theorem code_packedRemainder (W : Ω → β) (F : Ω → X) (code : β → X → α)
    {ω : Ω} (hω : ω ∈ S.s) :
    code (S.packedRemainder W ω).val (F ω) = code (W ω) (F ω) := by
  rw [S.packedRemainder_value W hω]

theorem property_on_packedRemainder (W : Ω → β) (P : β → Prop)
    (hP : ∀ ω ∈ S.s, P (W ω)) : ∀ w : S.RemainderRange W, P w.val := by
  intro w
  obtain ⟨ω,hω,he⟩ := S.packedRemainder_value_has_original W w
  rw [← he]
  exact hP ω hω

end Sample
end
end LambertDigits.Digits.Foundation.EntropyTransfer
