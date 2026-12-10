import LambertDigits.Divisors.FiniteMean
import LambertDigits.Divisors.PrimePowerResidues
import LambertDigits.Divisors.PrimePowerWindow

/-! # Compatible finite comparison residues

The rational local patterns in the first comparison of
`thm:pisot-large-divisors` in are represented only by finite residue rings.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- A family of finite residues; only its positive moduli are used. -/
abbrev PositiveResidues := ∀ Q : ℕ, ZMod Q

/-- Compatibility under all reductions between positive moduli. -/
def CompatiblePositiveResidues (r : PositiveResidues) : Prop :=
  ∀ M Q : ℕ, 0 < M → 0 < Q → ∀ hMQ : M ∣ Q,
    ZMod.castHom hMQ (ZMod M) (r Q) = r M

/-- Positive divisibility in a compatible residue pattern at an integer shift. -/
def patternDivides (r : PositiveResidues) (a : ℕ) (h : ℤ) : Prop :=
  0 < a ∧ r a + (h : ZMod a) = 0

/-- Pattern divisibility is exactly ordinary divisibility of a finite residue. -/
theorem patternDivides_iff_dvd_val
    (r : PositiveResidues) (hr : CompatiblePositiveResidues r)
    {a Q : ℕ} [NeZero Q] (ha : 0 < a) (haQ : a ∣ Q) (h : ℤ) :
    patternDivides r a h ↔ a ∣ (r Q + (h : ZMod Q)).val := by
  rw [patternDivides, and_iff_right ha, dvd_val_iff_castHom_eq_zero haQ,
    map_add, map_intCast, hr a Q ha (NeZero.pos Q) haQ]

/-- A common divisor bound for a pattern controls every conditioning gcd. -/
theorem gcd_val_dvd_of_pattern_divisors
    (r : PositiveResidues) (hr : CompatiblePositiveResidues r)
    (h : ℤ) (D : ℕ) (hD : ∀ a : ℕ, patternDivides r a h → a ∣ D)
    (Q : ℕ) [NeZero Q] : Nat.gcd (r Q + (h : ZMod Q)).val Q ∣ D := by
  let a := Nat.gcd (r Q + (h : ZMod Q)).val Q
  have ha : 0 < a := Nat.gcd_pos_of_pos_right _ (NeZero.pos Q)
  exact hD a ((patternDivides_iff_dvd_val r hr ha (Nat.gcd_dvd_right _ _) h).mpr
    (Nat.gcd_dvd_left _ _))

/-- A unit denominator at each prime for the first rational comparison point. -/
def localDenominator (m p : ℕ) : ℕ :=
  if p ∣ m + 1 then 2 * m + 1 else m + 1

/-- The selected denominator is coprime to every power of the local prime. -/
theorem localDenominator_coprime_pow (m : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Nat.Coprime (localDenominator m p) (p ^ e) := by
  apply hp.coprime_pow_of_not_dvd
  unfold localDenominator
  split_ifs with hD
  · intro hE
    have h2 : p ∣ 2 * (m + 1) := dvd_mul_of_dvd_right hD 2
    have h1 : p ∣ 1 := by
      convert Nat.dvd_sub h2 hE using 1 <;> omega
    have hle := Nat.le_of_dvd (by decide : 0 < 1) h1
    have := hp.two_le
    omega
  · exact hD

/-- The finite rational local pattern with denominator m+1, or 2m+1
where the former is not a unit. -/
def baseResidues (m : ℕ) : PositiveResidues := fun Q =>
  if hQ : Q = 0 then 0 else
    (ZMod.equivPi Q hQ).symm (fun p : Q.primeFactors =>
      (m : ZMod ((p : ℕ) ^ Q.factorization p)) *
        (localDenominator m p : ZMod ((p : ℕ) ^ Q.factorization p))⁻¹)

/-- A change at one prime coordinate, represented in every finite residue ring. -/
def primeCoordinateShift (p v : ℕ) : PositiveResidues := fun Q =>
  if hQ : Q = 0 then 0 else
    (ZMod.equivPi Q hQ).symm (fun ℓ : Q.primeFactors =>
      if (ℓ : ℕ) = p then (centerShift p v : ZMod ((ℓ : ℕ) ^ Q.factorization ℓ))
      else 0)

/-- The second comparison pattern changes only the distinguished prime coordinate. -/
def changedResidues (m p v : ℕ) : PositiveResidues := fun Q =>
  baseResidues m Q + primeCoordinateShift p v Q

/-- The defining local equation on a full prime-power component. -/
theorem baseResidues_full_component
    (m Q : ℕ) [NeZero Q] (p : Q.primeFactors) :
    (localDenominator m p : ZMod ((p : ℕ) ^ Q.factorization p)) *
      ZMod.castHom (Nat.ordProj_dvd Q (p : ℕ))
        (ZMod ((p : ℕ) ^ Q.factorization p)) (baseResidues m Q) = m := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hc : ZMod.castHom (Nat.ordProj_dvd Q (p : ℕ))
      (ZMod ((p : ℕ) ^ Q.factorization p)) (baseResidues m Q) =
      (m : ZMod ((p : ℕ) ^ Q.factorization p)) *
        (localDenominator m p : ZMod ((p : ℕ) ^ Q.factorization p))⁻¹ := by
    rw [← equivPi_apply_eq_castHom, baseResidues, dif_neg (NeZero.ne Q)]
    exact congrFun ((ZMod.equivPi Q (NeZero.ne Q)).apply_symm_apply _) p
  rw [hc, mul_left_comm, ZMod.coe_mul_inv_eq_one _
    (localDenominator_coprime_pow m hp (Q.factorization p)), mul_one]

/-- The shift has exactly the prescribed full prime-power component. -/
theorem primeCoordinateShift_full_component
    (p v Q : ℕ) [NeZero Q] (ℓ : Q.primeFactors) :
    ZMod.castHom (Nat.ordProj_dvd Q (ℓ : ℕ))
      (ZMod ((ℓ : ℕ) ^ Q.factorization ℓ)) (primeCoordinateShift p v Q) =
      if (ℓ : ℕ) = p then (centerShift p v : ZMod ((ℓ : ℕ) ^ Q.factorization ℓ))
      else 0 := by
  rw [← equivPi_apply_eq_castHom, primeCoordinateShift, dif_neg (NeZero.ne Q)]
  exact congrFun ((ZMod.equivPi Q (NeZero.ne Q)).apply_symm_apply _) ℓ

/-- The defining rational equation holds at every prime-power divisor. -/
theorem baseResidues_local_equation
    (m : ℕ) {Q ℓ e : ℕ} [NeZero Q] (hℓ : ℓ.Prime) (heQ : ℓ ^ e ∣ Q) :
    (localDenominator m ℓ : ZMod (ℓ ^ e)) *
      ZMod.castHom heQ (ZMod (ℓ ^ e)) (baseResidues m Q) = m := by
  by_cases he : e = 0
  · subst e
    letI : Subsingleton (ZMod (ℓ ^ 0)) := by
      simpa only [pow_zero] using (inferInstance : Subsingleton (ZMod 1))
    exact Subsingleton.elim _ _
  have hℓQ : ℓ ∣ Q := (dvd_pow_self ℓ he).trans heQ
  let ℓQ : Q.primeFactors := ⟨ℓ, Nat.mem_primeFactors.mpr ⟨hℓ, hℓQ, NeZero.ne Q⟩⟩
  have hefac : e ≤ Q.factorization ℓ :=
    (hℓ.pow_dvd_iff_le_factorization (NeZero.ne Q)).mp heQ
  have hh := congrArg (ZMod.castHom (pow_dvd_pow ℓ hefac) (ZMod (ℓ ^ e)))
    (baseResidues_full_component m Q ℓQ)
  simpa only [ℓQ, map_mul, map_natCast, LambertDigits.Thin.zmod_castHom_trans] using hh

/-- The coordinate change reduces coherently to every smaller prime power. -/
theorem primeCoordinateShift_local
    (p v : ℕ) {Q ℓ e : ℕ} [NeZero Q] (hℓ : ℓ.Prime) (heQ : ℓ ^ e ∣ Q) :
    ZMod.castHom heQ (ZMod (ℓ ^ e)) (primeCoordinateShift p v Q) =
      if ℓ = p then (centerShift p v : ZMod (ℓ ^ e)) else 0 := by
  by_cases he : e = 0
  · subst e
    letI : Subsingleton (ZMod (ℓ ^ 0)) := by
      simpa only [pow_zero] using (inferInstance : Subsingleton (ZMod 1))
    exact Subsingleton.elim _ _
  have hℓQ : ℓ ∣ Q := (dvd_pow_self ℓ he).trans heQ
  let ℓQ : Q.primeFactors := ⟨ℓ, Nat.mem_primeFactors.mpr ⟨hℓ, hℓQ, NeZero.ne Q⟩⟩
  have hefac : e ≤ Q.factorization ℓ :=
    (hℓ.pow_dvd_iff_le_factorization (NeZero.ne Q)).mp heQ
  have hh := congrArg (ZMod.castHom (pow_dvd_pow ℓ hefac) (ZMod (ℓ ^ e)))
    (primeCoordinateShift_full_component p v Q ℓQ)
  simpa only [ℓQ, LambertDigits.Thin.zmod_castHom_trans, apply_ite, map_natCast, map_zero] using hh

/-- The rational comparison residues are compatible under every positive reduction. -/
theorem baseResidues_compatible (m : ℕ) : CompatiblePositiveResidues (baseResidues m) := by
  intro M Q hM hQ hMQ
  letI : NeZero M := ⟨hM.ne'⟩
  letI : NeZero Q := ⟨hQ.ne'⟩
  apply eq_of_primePower_castHom_eq
  intro p
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hu : IsUnit (localDenominator m p : ZMod ((p : ℕ) ^ M.factorization p)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (localDenominator_coprime_pow m hp _)
  apply hu.mul_left_cancel
  rw [LambertDigits.Thin.zmod_castHom_trans,
    baseResidues_local_equation m hp ((Nat.ordProj_dvd M p).trans hMQ),
    baseResidues_full_component]

/-- The distinguished coordinate change is compatible under reduction. -/
theorem primeCoordinateShift_compatible (p v : ℕ) :
    CompatiblePositiveResidues (primeCoordinateShift p v) := by
  intro M Q hM hQ hMQ
  letI : NeZero M := ⟨hM.ne'⟩
  letI : NeZero Q := ⟨hQ.ne'⟩
  apply eq_of_primePower_castHom_eq
  intro ℓ
  have hℓ := Nat.prime_of_mem_primeFactors ℓ.property
  rw [LambertDigits.Thin.zmod_castHom_trans,
    primeCoordinateShift_local p v hℓ ((Nat.ordProj_dvd M ℓ).trans hMQ),
    primeCoordinateShift_full_component]

/-- Both finite comparison families have the same compatibility law. -/
theorem changedResidues_compatible (m p v : ℕ) :
    CompatiblePositiveResidues (changedResidues m p v) := by
  intro M Q hM hQ hMQ
  simp only [changedResidues, map_add,
    baseResidues_compatible m M Q hM hQ hMQ,
    primeCoordinateShift_compatible p v M Q hM hQ hMQ]

#print axioms patternDivides_iff_dvd_val
#print axioms gcd_val_dvd_of_pattern_divisors
#print axioms localDenominator_coprime_pow
#print axioms baseResidues_full_component
#print axioms primeCoordinateShift_full_component
#print axioms baseResidues_local_equation
#print axioms primeCoordinateShift_local
#print axioms baseResidues_compatible
#print axioms primeCoordinateShift_compatible
#print axioms changedResidues_compatible

end LambertDigits.Divisors
