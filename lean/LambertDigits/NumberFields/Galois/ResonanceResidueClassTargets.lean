import LambertDigits.NumberFields.Galois.ResonanceFirstMomentConstant
import LambertDigits.NumberFields.Galois.ResonanceLists

/-! # Target rates of the joint full residue-class marking -/
noncomputable section
open scoped Classical
namespace LambertDigits.NumberFields.Galois.ResidueClassTargets

/-- Every complete residue mark is retained in the same field. The target
is positive exactly on its physical phase lattice. -/
def target (r t L n₀ z : ℕ) (a : Fin L) : ℝ :=
  if Nat.ModEq t (r * a.val) (r * n₀ + z) then (t : ℝ) / (r * L) else 0

theorem target_bounds (r t L n₀ z : ℕ) (a : Fin L) :
    0 ≤ target r t L n₀ z a ∧ target r t L n₀ z a ≤ (t : ℝ) / (r * L) := by
  unfold target
  split_ifs
  · exact ⟨by positivity, le_rfl⟩
  · exact ⟨le_rfl, by positivity⟩

/-- Actual proxy landings, for every slope r, carry the same weight.
The small active exponent is a multiple of t; no distributional input
is required for this equality. -/
theorem target_landing {r t L n₀ z y κ j : ℕ} (a : Fin L)
    (htL : t ∣ L) (hκ : t ∣ κ) (hmark : a.val = (n₀ + j) % L)
    (hland : z + t * y + κ = r * j) :
    target r t L n₀ z a = (t : ℝ) / (r * L) := by
  have hm : Nat.ModEq t (r * a.val) (r * (n₀ + j)) := by
    rw [hmark]
    exact ((Nat.mod_modEq (n₀ + j) L).of_dvd htL).mul_left r
  have hk : Nat.ModEq t (t * y + κ) 0 :=
    (dvd_add (dvd_mul_right t y) hκ).modEq_zero_nat
  have hz : Nat.ModEq t (r * j) z := by
    rw [← hland]
    simpa only [Nat.add_assoc, Nat.add_zero] using hk.add_left z
  have hp : Nat.ModEq t (r * (n₀ + j)) (r * n₀ + z) := by
    simpa only [Nat.mul_add] using hz.add_left (r * n₀)
  exact if_pos (hm.trans hp)

/-- Uniform restoration of the quotient residue under the original class
modulus. This does not require a choice of a successful model sample. -/
theorem quotient_residue_eq {Q a L n s : ℕ}
    (h : Nat.ModEq Q n s) (haL : a * L ∣ Q) :
    (n / a) % L = (s / a) % L := by
  have hn : n % (a * L) = s % (a * L) := h.of_dvd haL
  have hd := congrArg (fun k : ℕ => k / a) hn
  simpa only [Nat.mod_mul_right_div_self] using hd

#print axioms target_landing
#print axioms quotient_residue_eq
end LambertDigits.NumberFields.Galois.ResidueClassTargets
