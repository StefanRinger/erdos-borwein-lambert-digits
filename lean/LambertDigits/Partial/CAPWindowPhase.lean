

import LambertDigits.Partial.CAPWindowCharacter

/-! # Actual sample times and phases of the selected physical windows -/
noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois.CAPWindow

theorem center_eq_and_phase {r q : ℕ} (hr : 0 < r)
    (n0 start ψ J : ℕ)
    (h : Int.ModEq ((r * q : ℕ) : ℤ)
      ((r : ℤ) * n0 + start) ((r : ℤ) * ψ - J)) :
    let m := (r * n0 + start + J) / r
    r * n0 + start + J = r * m ∧ Nat.ModEq q m ψ := by
  let N := r * n0 + start + J
  have hmZ : Int.ModEq ((r * q : ℕ) : ℤ) (N : ℤ) ((r * ψ : ℕ) : ℤ) := by
    convert h.add_right (J : ℤ) using 1 <;>
      simp only [N, Nat.cast_add, Nat.cast_mul] <;> ring
  have hmN : Nat.ModEq (r * q) N (r * ψ) := Int.natCast_modEq_iff.mp hmZ
  have hd : r ∣ N := (hmN.dvd_iff (dvd_mul_right r q)).mpr (dvd_mul_right r ψ)
  have heq : N = r * (N / r) := (Nat.mul_div_cancel' hd).symm
  refine ⟨heq, ?_⟩
  apply Nat.ModEq.mul_left_cancel' hr.ne'
  rwa [← heq]

theorem phase_start_of_center {r q : ℕ} (n0 start ψ J m : ℕ)
    (hcenter : r * n0 + start + J = r * m) (hphase : Nat.ModEq q m ψ) :
    Int.ModEq ((r * q : ℕ) : ℤ)
      ((r : ℤ) * n0 + start) ((r : ℤ) * ψ - J) := by
  have hmul : Nat.ModEq (r * q) (r * m) (r * ψ) := hphase.mul_left' r
  have hz := (Int.natCast_modEq_iff.mpr hmul).sub_right (J : ℤ)
  rw [← hcenter] at hz
  convert hz using 1 <;> push_cast <;> ring

end LambertDigits.NumberFields.Galois.CAPWindow

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem cap_windowExp_tendsto (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k)
    {r : ℕ} (hr : 1 ≤ r) (L : ℕ) (hL : 0 < L)
    (hperiod : d.cutPeriod sites k ∣ L) (ψ : ℕ) (h : ℤ) :
    Tendsto (fun J : ℕ => CAPWindow.windowExp t r c L ψ
      (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h J) atTop
        (𝓝 (LambertDigits.Digits.Laws.circleFourier ((d.cut sites k hk).circleMeasure r ψ) h)) := by
  simpa only [CAPWindow.windowExp_eq_poisson_window] using
    d.capPhysicalWindow_fourier_tendsto sites hprime k hk hr L hL hperiod ψ h

end LambertDigits.NumberFields.Galois.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Galois.CAPWindow.center_eq_and_phase
#print axioms LambertDigits.NumberFields.Galois.CAPWindow.phase_start_of_center
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.cap_windowExp_tendsto
