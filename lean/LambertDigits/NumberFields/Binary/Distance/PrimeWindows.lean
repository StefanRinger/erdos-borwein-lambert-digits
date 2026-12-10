import LambertDigits.NumberFields.Binary.Distance.Absorption
import LambertDigits.PrimeInputs.PrimeSmallHeight

/-! # Actual multivalue prime-window distances

these estimates concern the literal character,
archimedean twist, prime coefficients and finite pretentious distance.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.Distance
namespace ExponentPrimeData
variable {m : ℕ} (d : ExponentPrimeData m)

/-- The weighted Cauchy bound on a genuine prime window. -/
theorem prime_window_geometry {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, ‖g n‖ ≤ 1) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ a b Z : ℝ)
    (hbZ : b ≤ Z)
    (hprime : ∀ p : ℕ, p.Prime → a < (p : ℝ) → (p : ℝ) ≤ b →
      g p = LambertDigits.Collision.ePhase (θ * ((d.color p).val : ℝ))) :
    ‖∑ j : Fin (m + 1), (d.windowMass a b j : ℂ) *
        LambertDigits.Collision.ePhase (θ * (j.val : ℝ))‖ ^ 2 ≤
      4 * LambertDigits.Arithmetic.Model.primeWindow a b * LambertDigits.PrimeInputs.distanceSquare g χ t Z +
        2 * ‖LambertDigits.PrimeInputs.primeBlockSum χ t a b‖ ^ 2 := by
  let S := window a b
  have hS : S ⊆ (⌊Z⌋₊).primesLE :=
    fun p hp => Nat.primesLE_mono (Nat.floor_mono hbZ) (mem_filter.mp hp).1
  have hvalue (p : ℕ) (hp : p ∈ S) :
      g p = LambertDigits.Collision.ePhase (θ * ((d.color p).val : ℝ)) := by
    obtain ⟨hp', hlo⟩ := mem_filter.mp hp
    obtain ⟨hpb, hpp⟩ := Nat.mem_primesLE.mp hp'
    exact hprime p hpp hlo ((Nat.le_floor_iff' hpp.ne_zero).mp hpb)
  have hc := phase_sum_norm_sq_le_distance_add_twist S
    (fun p => (p : ℝ)⁻¹) g (fun p => χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p)
    (fun p _ => by positivity) (fun p _ => hg p)
    (fun p _ => by simpa only [norm_mul, LambertDigits.PrimeInputs.norm_archPhase, mul_one] using χ.norm_le_one (p : ZMod q))
  have hphase : (∑ p ∈ S, ((p : ℝ)⁻¹ : ℂ) * g p) =
      ∑ j : Fin (m + 1), (d.windowMass a b j : ℂ) *
        LambertDigits.Collision.ePhase (θ * (j.val : ℝ)) := by
    rw [← d.window_phase_sum]
    apply sum_congr rfl
    intro p hp
    rw [hvalue p hp]
  have htwist : (∑ p ∈ S, ((p : ℝ)⁻¹ : ℂ) *
      (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p)) = LambertDigits.PrimeInputs.primeBlockSum χ t a b := by
    apply sum_congr rfl
    intro p _
    push_cast
    ring
  have hd : finiteDistance S (fun p => (p : ℝ)⁻¹) g
      (fun p => χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p) =
        ∑ p ∈ S, LambertDigits.PrimeInputs.distanceSummand g χ t p := by
    unfold finiteDistance LambertDigits.PrimeInputs.distanceSummand
    apply sum_congr rfl
    intro p _
    ring
  have hfull := LambertDigits.PrimeInputs.sum_distance_summand_le_distance_square hg χ t Z S hS
  have hmass : 0 ≤ LambertDigits.Arithmetic.Model.primeWindow a b := by
    apply sum_nonneg
    intro p _
    positivity
  push_cast at hc hphase htwist
  rw [hphase, htwist, hd] at hc
  change _ ≤ 4 * LambertDigits.Arithmetic.Model.primeWindow a b * _ + _ at hc
  have hm := mul_le_mul_of_nonneg_left hfull (by positivity : 0 ≤ 4 * LambertDigits.Arithmetic.Model.primeWindow a b)
  linarith

/-- A large or medium twist with a bounded actual block sum. -/
theorem prime_window_distance_lower {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, ‖g n‖ ≤ 1) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t θ a b Z c δ L E C : ℝ)
    (hc : 0 < c) (hδ : 0 ≤ δ) (hL : 0 < L) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hbZ : b ≤ Z)
    (hprime : ∀ p : ℕ, p.Prime → a < (p : ℝ) → (p : ℝ) ≤ b →
      g p = LambertDigits.Collision.ePhase (θ * ((d.color p).val : ℝ)))
    (hmass : LambertDigits.Arithmetic.Model.primeWindow a b ≤ 2 * L)
    (hphase : c * δ ≤ ‖d.phasePolynomial θ‖)
    (herror : ‖(∑ j : Fin (m + 1), (d.windowMass a b j : ℂ) *
        LambertDigits.Collision.ePhase (θ * (j.val : ℝ))) - (L : ℂ) * d.phasePolynomial θ‖ ≤ E)
    (hEa : E ≤ c * δ * L / 2)
    (hCa : C ≤ c * δ * L / 4)
    (htwist : ‖LambertDigits.PrimeInputs.primeBlockSum χ t a b‖ ≤ C) :
    (c ^ 2 / 64) * δ ^ 2 * L ≤ LambertDigits.PrimeInputs.distanceSquare g χ t Z := by
  have hp := norm_lower_of_error hL.le hphase herror hEa
  have hgeom := d.prime_window_geometry hg χ t θ a b Z hbZ hprime
  have htw := pow_le_pow_left₀ (norm_nonneg _) htwist 2
  exact block_distance_absorption hc.le hδ hL
    (LambertDigits.PrimeInputs.distance_square_nonneg hg χ t Z) hC (norm_nonneg _) hmass hp hCa
    (by linarith)

/-- A fiberwise scalar sum on the literal prime window. -/
theorem window_sum_observable (a b : ℝ) (F : Fin (m + 1) → ℝ) :
    (∑ p ∈ window a b, (p : ℝ)⁻¹ * F (d.color p)) =
      ∑ j : Fin (m + 1), d.windowMass a b j * F j := by
  rw [← sum_fiberwise (window a b) d.color]
  apply sum_congr rfl
  intro j _
  rw [windowMass, sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

/-- The small principal twist is estimated after the relative class
masses, keeping all nonnegative class losses. -/
theorem principal_window_distance_lower {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, ‖g n‖ ≤ 1) {q : ℕ}
    (hq : 1 ≤ q) (t θ a b Z c δ L ε : ℝ)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hbZ : b ≤ Z) (hqa : (q : ℝ) ≤ a)
    (hprime : ∀ p : ℕ, p.Prime → a < (p : ℝ) → (p : ℝ) ≤ b →
      g p = LambertDigits.Collision.ePhase (θ * ((d.color p).val : ℝ)))
    (hheight : ∀ p : ℕ, p.Prime → a < (p : ℝ) → (p : ℝ) ≤ b →
      |(-t) * Real.log (p : ℝ)| ≤ ε)
    (hmass : LambertDigits.Arithmetic.Model.primeWindow a b ≤ 2 * L)
    (hclass : ∀ j, (d.density j / 2) * L ≤ d.windowMass a b j)
    (hloss : c * δ ^ 2 ≤ d.phaseLoss θ)
    (herror : ε ≤ c * δ ^ 2 / 8) :
    (c / 4) * δ ^ 2 * L ≤
      LambertDigits.PrimeInputs.distanceSquare g (1 : DirichletCharacter ℂ q) t Z := by
  let S := window a b
  have hS : S ⊆ (⌊Z⌋₊).primesLE :=
    fun p hp => Nat.primesLE_mono (Nat.floor_mono hbZ) (mem_filter.mp hp).1
  have hpoint (p : ℕ) (hp : p ∈ S) :
      (p : ℝ)⁻¹ * ((1 - Real.cos (2 * Real.pi * ((d.color p).val : ℝ) * θ)) - ε) ≤
        LambertDigits.PrimeInputs.distanceSummand g (1 : DirichletCharacter ℂ q) t p := by
    obtain ⟨hp', hlo⟩ := mem_filter.mp hp
    obtain ⟨hpb, hpp⟩ := Nat.mem_primesLE.mp hp'
    have hup : (p : ℝ) ≤ b := (Nat.le_floor_iff' hpp.ne_zero).mp hpb
    have hpq : q < p := by exact_mod_cast hqa.trans_lt hlo
    rw [LambertDigits.PrimeInputs.distanceSummand, hprime p hpp hlo hup,
      LambertDigits.PrimeInputs.principal_prime_eq_one hq hpp hpq, one_mul, LambertDigits.PrimeInputs.star_archPhase]
    change (p : ℝ)⁻¹ * _ ≤
      (1 - (LambertDigits.Collision.ePhase (θ * ((d.color p).val : ℝ)) *
        Complex.exp (((-t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)).re) / (p : ℝ)
    rw [LambertDigits.PrimeInputs.ePhase_mul_exp_re, div_eq_mul_inv, mul_comm ((p : ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ (p : ℝ)⁻¹)
    have hcos := Real.abs_cos_sub_cos_le
      (2 * Real.pi * (θ * ((d.color p).val : ℝ)) + (-t) * Real.log (p : ℝ))
      (2 * Real.pi * (θ * ((d.color p).val : ℝ)))
    rw [add_sub_cancel_left] at hcos
    have hc := (abs_le.mp hcos).2
    have hh := hheight p hpp hlo hup
    have heq : 2 * Real.pi * (θ * ((d.color p).val : ℝ)) =
        2 * Real.pi * ((d.color p).val : ℝ) * θ := by ring
    rw [heq] at hc ⊢
    linarith
  have hs := sum_le_sum hpoint
  have hsum : (∑ j : Fin (m + 1), d.windowMass a b j *
        (1 - Real.cos (2 * Real.pi * (j.val : ℝ) * θ))) -
      ε * LambertDigits.Arithmetic.Model.primeWindow a b ≤
        ∑ p ∈ S, LambertDigits.PrimeInputs.distanceSummand g (1 : DirichletCharacter ℂ q) t p := by
    simpa only [mul_sub, sum_sub_distrib, ← d.window_sum_observable,
      LambertDigits.Arithmetic.Model.primeWindow, S, window, mul_comm ε, ← sum_mul] using hs
  have hrelative := d.relative_window_loss hclass (θ := θ)
  have hphase := mul_le_mul_of_nonneg_left hloss (by positivity : 0 ≤ L / 2)
  have hmassε := mul_le_mul_of_nonneg_left hmass hε
  have herrorL := mul_le_mul_of_nonneg_right herror hL
  have hfull := LambertDigits.PrimeInputs.sum_distance_summand_le_distance_square hg
    (1 : DirichletCharacter ℂ q) t Z S hS
  nlinarith

end ExponentPrimeData
end LambertDigits.NumberFields.Binary.Distance
