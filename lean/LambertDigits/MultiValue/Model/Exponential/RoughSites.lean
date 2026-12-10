import LambertDigits.MultiValue.Model.Exponential.ConcreteData
import LambertDigits.MultiValue.Model.Exponential.PaperParameters
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.UnpartitionedPositions

/-! Data-specific rough read identities; class-free roughness and CRT
lemmas are reused directly from the original module. -/
noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical
namespace LambertDigits.MultiValue.Model.Exponential

namespace ModelData
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- Rough actual read sites belong to one dilation and position.
-/
theorem rough_site_unshared (Y s : ℕ) (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hx : RoughAt (C.D Y) (ceilIndex (r : ℕ) s+(j : ℕ)))
    (r' : C.Dilation Y) (j' : ↥(Ioc 0 (C.J Y)))
    (hsite : C.site Y s r' j' = C.site Y s r j) : r' = r ∧ j' = j := by
  have he := congrArg Fin.val hsite
  simp only [C.site_eq_ceilingSourceOffset] at he
  obtain ⟨hr, hj⟩ := rough_sourceOffset_unshared r.2 r'.2 hx he
  exact ⟨Subtype.ext hr, Subtype.ext hj⟩

/-- Rough actual read sites belong to one dilation and position.
-/
theorem rough_ap_read_of_paperParameters {B : ℕ}
    (h : C.PaperParameters B) (Y s n : ℕ)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hx : RoughAt (C.D Y) (ceilIndex (r : ℕ) s+(j : ℕ))) :
    RoughAt (C.D Y) (ceilIndex (r : ℕ) n+(j : ℕ)) := by
  have hr := mem_Ioc.mp r.2
  have hrpos : 0 < (r : ℕ) := by omega
  have he : C.Q Y = dilationCRTModulus (C.D Y) := by
    rw [h.Q_eq, h.D_eq]
    rfl
  exact rough_ap_read r.2 (he ▸ dvd_dilationCRTModulus hrpos hr.2)
    (fun p hp hpD => he ▸ dilation_mul_small_prime_dvd_modulus hrpos hr.2 hp hpD) hn hx

end ModelData
end LambertDigits.MultiValue.Model.Exponential
