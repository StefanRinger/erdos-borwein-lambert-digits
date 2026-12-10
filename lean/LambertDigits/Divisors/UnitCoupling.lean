import LambertDigits.Divisors.FiniteMean
import LambertDigits.Thin.Configuration
import LambertDigits.Thin.SparseMean
import Mathlib.Data.ZMod.Units

/-! # Finite unit coupling for coefficient isolation

A unit lift couples the two uniform marginal laws on every sufficiently
large finite residue ring. This realizes the valuation-lowering coupling
in `thm:pisot-large-divisors` without introducing a measure hypothesis.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: adjoining the twist modulus does not
change which supported coefficients divide the comparison modulus. -/
theorem supported_dvd_lcm_iff {a d M : ℕ} (had : Nat.Coprime a d) :
    a ∣ Nat.lcm d M ↔ a ∣ M := by
  constructor
  · intro h
    exact had.dvd_of_dvd_mul_left (h.trans (Nat.lcm_dvd_mul d M))
  · intro h
    exact h.trans (Nat.dvd_lcm_right d M)

/-- `thm:pisot-large-divisors`: a uniform unit multiplier lowers the
centre from b to gcd(b,M) while retaining the residue class modulo M. -/
theorem exists_unit_coupling_multiplier {b M Q : ℕ}
    (hb : 0 < b) (_hM : 0 < M) (hQ : 0 < Q) (hMQ : M ∣ Q) :
    ∃ v : ℕ, Nat.Coprime v Q ∧ b ≡ (Nat.gcd b M) * v [MOD M] := by
  let l := Nat.gcd b M
  have hl : 0 < l := Nat.gcd_pos_of_pos_left M hb
  have hlb : l ∣ b := Nat.gcd_dvd_left b M
  have hlM : l ∣ M := Nat.gcd_dvd_right b M
  let n := M / l
  have hn : n ∣ Q := (show n ∣ M from ⟨l, (Nat.div_mul_cancel hlM).symm⟩).trans hMQ
  let : NeZero Q := ⟨hQ.ne'⟩
  have hu : IsUnit ((b / l : ℕ) : ZMod n) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_div_gcd_div_gcd hl)
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hn hu.unit
  have hval : (((u : ZMod Q).val : ℕ) : ZMod n) = ((b / l : ℕ) : ZMod n) := by
    rw [ZMod.natCast_val, ← ZMod.unitsMap_val hn, hu]
    exact IsUnit.unit_spec _
  have hmod : (u : ZMod Q).val ≡ b / l [MOD n] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hval
  have hmul := hmod.mul_left' l
  have hMl : l * n = M := by dsimp [n]; exact Nat.mul_div_cancel' hlM
  have hbl : l * (b / l) = b := Nat.mul_div_cancel' hlb
  rw [hMl, hbl] at hmul
  exact ⟨(u : ZMod Q).val, ZMod.val_coe_unit_coprime u, hmul.symm⟩

/-- `thm:pisot-large-divisors`: multiplying the unit sample by a fixed
unit preserves every finite mean, so the two coupled marginals are exact. -/
theorem finiteMean_units_mul {Q : ℕ} [NeZero Q]
    (v : (ZMod Q)ˣ) (f : (ZMod Q)ˣ → ℝ) :
    LambertDigits.Thin.finiteMean Finset.univ (fun u => f (v * u)) =
      LambertDigits.Thin.finiteMean Finset.univ f := by
  unfold LambertDigits.Thin.finiteMean
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft v) f

/-- The uniform unit law is compatible with every divisor reduction. -/
theorem finiteMean_units_reduce {M Q : ℕ} [NeZero M] [NeZero Q]
    (hMQ : M ∣ Q) (f : (ZMod M)ˣ → ℝ) :
    LambertDigits.Thin.finiteMean univ (fun u : (ZMod Q)ˣ => f (ZMod.unitsMap hMQ u)) =
      LambertDigits.Thin.finiteMean univ f := by
  obtain ⟨k, hk, hfib⟩ := LambertDigits.Thin.monoidHom_constant_fibers
    (ZMod.unitsMap hMQ) (ZMod.unitsMap_surjective hMQ)
  exact finiteMean_comp_of_constant_fibers univ univ (ZMod.unitsMap hMQ)
    hk (fun _ _ => mem_univ _) (fun y _ => hfib y) f

/-- A unit-type mean is exactly the conditional residue-ring mean. -/
theorem finiteMean_units_eq_filtered {Q : ℕ} [NeZero Q]
    (f : ZMod Q → ℝ) :
    LambertDigits.Thin.finiteMean univ (fun u : (ZMod Q)ˣ => f (u : ZMod Q)) =
      LambertDigits.Thin.finiteMean (univ.filter fun z : ZMod Q => IsUnit z) f := by
  have hsum : (∑ u : (ZMod Q)ˣ, f (u : ZMod Q)) =
      ∑ z ∈ univ.filter (fun z : ZMod Q => IsUnit z), f z := by
    apply sum_bij (fun (u : (ZMod Q)ˣ) (_ : u ∈ Finset.univ) => (u : ZMod Q))
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _, u.isUnit⟩
    · intro u hu v hv he
      exact Units.ext he
    · intro z hz
      exact ⟨(mem_filter.mp hz).2.unit, mem_univ _, IsUnit.unit_spec _⟩
    · intro u hu
      rfl
  rw [LambertDigits.Thin.finiteMean, LambertDigits.Thin.finiteMean, hsum, LambertDigits.Thin.card_filter_isUnit, card_univ]

/-- `thm:pisot-large-divisors`: multiplication by a unit preserves
all divisor decisions whose modulus divides the ambient residue ring. -/
theorem unit_center_divisibility {a Q : ℕ} [NeZero Q]
    (haQ : a ∣ Q) (b : ℕ) (u : (ZMod Q)ˣ) :
    a ∣ ((b : ZMod Q) * (u : ZMod Q)).val ↔ a ∣ b := by
  rw [dvd_val_iff_castHom_eq_zero haQ, map_mul, map_natCast,
    ← ZMod.natCast_eq_zero_iff b a]
  change (b : ZMod a) * (ZMod.unitsMap haQ u : ZMod a) = 0 ↔ (b : ZMod a) = 0
  constructor
  · intro h
    have hh := congrArg (fun z : ZMod a => z * ((ZMod.unitsMap haQ u)⁻¹ : (ZMod a)ˣ)) h
    simpa only [mul_assoc, Units.inv_mul, Units.mul_inv, mul_one, zero_mul] using hh
  · intro h
    rw [h, zero_mul]

/-- `thm:pisot-large-divisors`: the finite coupled residues agree
modulo M, with the second marginal carried by a permutation of the units. -/
theorem exists_finite_unit_coupling {b M Q : ℕ}
    (hb : 0 < b) (hM : 0 < M) [NeZero Q] (hMQ : M ∣ Q) :
    ∃ v : (ZMod Q)ˣ, ∀ u : (ZMod Q)ˣ,
      ZMod.castHom hMQ (ZMod M) ((b : ZMod Q) * (u : ZMod Q)) =
        ZMod.castHom hMQ (ZMod M)
          ((Nat.gcd b M : ZMod Q) * ((v * u : (ZMod Q)ˣ) : ZMod Q)) := by
  obtain ⟨n, hnQ, hmod⟩ := exists_unit_coupling_multiplier hb hM (NeZero.pos Q) hMQ
  let v : (ZMod Q)ˣ := ZMod.unitOfCoprime n hnQ
  refine ⟨v, ?_⟩
  intro u
  have hn : (b : ZMod M) = (Nat.gcd b M : ZMod M) * (n : ZMod M) := by
    simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  change ZMod.castHom hMQ (ZMod M) ((b : ZMod Q) * (u : ZMod Q)) =
    ZMod.castHom hMQ (ZMod M) ((Nat.gcd b M : ZMod Q) * ((n : ZMod Q) * (u : ZMod Q)))
  simp only [map_mul, map_natCast, hn, mul_assoc]

/-- `thm:pisot-large-divisors`: at a residual minimum, lowering the
centre to its gcd with the original modulus removes exactly one coefficient. -/
theorem residual_gcd_center_difference {c : ℕ → ℤ}
    (hinf : (Function.support c).Infinite) (H : ℕ) :
    LambertDigits.Pisot.Geometry.fullDivisorSum c (LambertDigits.Thin.residualMinimum c H) -
      LambertDigits.Pisot.Geometry.fullDivisorSum c
        (Nat.gcd (LambertDigits.Thin.residualMinimum c H) (LambertDigits.Thin.supportLcm c H)) =
      c (LambertDigits.Thin.residualMinimum c H) := by
  let b := LambertDigits.Thin.residualMinimum c H
  let M := LambertDigits.Thin.supportLcm c H
  have hb : 0 < b := LambertDigits.Thin.residualMinimum_pos hinf H
  have hbM : ¬ b ∣ M := (LambertDigits.Thin.residualMinimum_mem hinf H).2.2
  have hl : 0 < Nat.gcd b M := Nat.gcd_pos_of_pos_left M hb
  apply LambertDigits.Thin.fullDivisorSum_sub_eq_single c hb hl hb (dvd_refl _)
  · intro hd
    exact hbM (hd.trans (Nat.gcd_dvd_right b M))
  · intro a ha hab hca
    constructor
    · intro had
      apply Nat.dvd_gcd had
      by_contra haM
      exact LambertDigits.Thin.residual_not_dvd_minimum hinf ⟨ha, hca, haM⟩ hab had
    · intro had
      exact had.trans (Nat.gcd_dvd_left b M)

#print axioms supported_dvd_lcm_iff
#print axioms exists_unit_coupling_multiplier
#print axioms finiteMean_units_mul
#print axioms finiteMean_units_reduce
#print axioms finiteMean_units_eq_filtered
#print axioms unit_center_divisibility
#print axioms exists_finite_unit_coupling
#print axioms residual_gcd_center_difference

end LambertDigits.Divisors
