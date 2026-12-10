import LambertDigits.Resonance.ProfileSites

/-! # Expanded records for the actual remainder code -/

noncomputable section
open Finset Real
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice

section Records

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a}

/-- Expand a decoded protocol value at an actual row position. -/
def records (C : ModelData d) (Y s : ℕ) (p : C.PaperProtocolValue Y s)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y))) : PaperRestRecord rank (C.D Y) :=
  (p ⟨C.site Y s r j, C.site_mem_paperReadMask Y s r j⟩).expand (C.Q Y) s (C.site Y s r j)

theorem records_decode (d : MultiValueData a) (B : ℕ) (θ : ℕ → ℝ)
    (pivot : PaperSelection d B θ) (Y s : ℕ)
    (w : (paperData d B θ pivot).Remainder Y s) :
    records (paperData d B θ pivot) Y s
      (((paperData d B θ pivot).paperProtocol Y s).decode w) =
    siteRecord d B θ pivot Y s w := by
  funext r j
  unfold siteRecord ModelData.paperDecodeSite records
  rw [dite_eq_left ((paperData d B θ pivot).site_mem_paperReadMask Y s r j)]

end Records

end LambertDigits.Resonance.Lattice
