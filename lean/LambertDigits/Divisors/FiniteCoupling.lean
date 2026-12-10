import LambertDigits.Divisors.FiniteMean
import LambertDigits.Divisors.PrimePowerResidues

/-! # Simultaneous finite divisor domination

The affine coupling supporting the conditional moment estimate in
`thm:pisot-large-divisors` in dominates all divisor indicators at once.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- Replacing an integer multiplier by one with at least its full p-part
preserves divisibility by every power of p. -/
theorem primePower_mul_dvd_of_full_part_dvd
    {p M D w e : ℕ} (hp : p.Prime) (hM : M ≠ 0)
    (hD : p ^ M.factorization p ∣ D)
    (hdiv : p ^ e ∣ M * w) : p ^ e ∣ D * w := by
  let k := M.factorization p
  let u := M / p ^ k
  have hMu : p ^ k * u = M := Nat.ordProj_mul_ordCompl_eq_self M p
  have hcop : Nat.Coprime (p ^ e) u :=
    (Nat.coprime_ordCompl hp hM).pow_left e
  have hbase : p ^ e ∣ p ^ k * w := by
    apply hcop.dvd_of_dvd_mul_left
    simpa only [← hMu, mul_assoc, mul_comm, mul_left_comm] using hdiv
  obtain ⟨d, hd⟩ := hD
  rw [hd]
  simpa only [k, mul_assoc, mul_comm, mul_left_comm] using hbase.mul_right d

/-- The finite affine coupling for the large-divisor moment condition.
One common residue C simultaneously dominates every divisor indicator.
-/
theorem simultaneous_divisor_coupling
    {M Q D : ℕ} [NeZero M] [NeZero Q]
    (hMQ : M ∣ Q) (hD : 0 < D) (r : ZMod M)
    (hgD : Nat.gcd r.val M ∣ D) :
    ∃ C : ZMod Q,
      ZMod.castHom hMQ (ZMod M) C = r ∧
      ∀ a : ℕ, a ∣ Q → ∀ w : ZMod Q,
        a ∣ (C + (M : ZMod Q) * w).val →
          a ∣ ((D : ZMod Q) * w).val := by
  let f : ∀ p : Q.primeFactors, ZMod ((p : ℕ) ^ Q.factorization p) :=
    fun p => if (p : ℕ) ^ M.factorization p ∣ r.val then 0 else (r.val : ℕ)
  obtain ⟨C, hC⟩ := exists_residue_with_primePower_components Q f
  have hlocal (p : ℕ) (hp : p.Prime) (hpQ : p ∣ Q)
      (e : ℕ) (he : e ≤ Q.factorization p) :
      ZMod.castHom ((pow_dvd_pow p he).trans (Nat.ordProj_dvd Q p))
          (ZMod (p ^ e)) C =
        if p ^ M.factorization p ∣ r.val then 0 else (r.val : ℕ) := by
    let pQ : Q.primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpQ, NeZero.ne Q⟩⟩
    have hc := hC pQ
    have hh := congrArg
      (ZMod.castHom (pow_dvd_pow p he) (ZMod (p ^ e))) hc
    rw [LambertDigits.Thin.zmod_castHom_trans] at hh
    change _ = ZMod.castHom (pow_dvd_pow p he) (ZMod (p ^ e))
      (if p ^ M.factorization p ∣ r.val then 0 else (r.val : ℕ)) at hh
    simpa only [apply_ite, map_zero, map_natCast, Nat.cast_zero] using hh
  have hCM : ZMod.castHom hMQ (ZMod M) C = r := by
    apply eq_of_primePower_castHom_eq
    intro pM
    have hp : (pM : ℕ).Prime := Nat.prime_of_mem_primeFactors pM.property
    have hpM : (pM : ℕ) ∣ M := Nat.dvd_of_mem_primeFactors pM.property
    have he : M.factorization pM ≤ Q.factorization pM :=
      (Nat.factorization_le_iff_dvd (NeZero.ne M) (NeZero.ne Q)).mpr hMQ pM
    rw [LambertDigits.Thin.zmod_castHom_trans]
    rw [hlocal pM hp (hpM.trans hMQ) (M.factorization pM) he]
    by_cases hgood : (pM : ℕ) ^ M.factorization pM ∣ r.val
    · rw [if_pos hgood]
      simpa only [Nat.cast_zero] using
        ((dvd_val_iff_castHom_eq_zero (Nat.ordProj_dvd M pM) r).mp hgood).symm
    · rw [if_neg hgood]
      exact ZMod.natCast_val r
  refine ⟨C, hCM, ?_⟩
  intro a haQ w ha
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ a).mpr
  intro p e hp hpa
  by_cases he0 : e = 0
  · simp only [he0, pow_zero, one_dvd]
  have hpeQ : p ^ e ∣ Q := hpa.trans haQ
  have hpQ : p ∣ Q := (dvd_pow_self p he0).trans hpeQ
  have he : e ≤ Q.factorization p :=
    (hp.pow_dvd_iff_le_factorization (NeZero.ne Q)).mp hpeQ
  have hz : ZMod.castHom hpeQ (ZMod (p ^ e))
      (C + (M : ZMod Q) * w) = 0 :=
    (dvd_val_iff_castHom_eq_zero hpeQ _).mp (hpa.trans ha)
  rw [map_add, map_mul, map_natCast, hlocal p hp hpQ e he] at hz
  have hw : ZMod.castHom hpeQ (ZMod (p ^ e)) w = (w.val : ℕ) := by
    exact (ZMod.natCast_val w).symm
  rw [hw] at hz
  have hDw : p ^ e ∣ D * w.val := by
    by_cases hgood : p ^ M.factorization p ∣ r.val
    · simp only [if_pos hgood, Nat.cast_zero, zero_add] at hz
      have hMw : p ^ e ∣ M * w.val := by
        apply (ZMod.natCast_eq_zero_iff (M * w.val) (p ^ e)).mp
        simpa only [Nat.cast_mul] using hz
      exact primePower_mul_dvd_of_full_part_dvd hp (NeZero.ne M)
        ((Nat.dvd_gcd hgood (Nat.ordProj_dvd M p)).trans hgD) hMw
    · rw [if_neg hgood] at hz
      have hsum : p ^ e ∣ r.val + M * w.val := by
        apply (ZMod.natCast_eq_zero_iff (r.val + M * w.val) (p ^ e)).mp
        simpa only [Nat.cast_add, Nat.cast_mul] using hz
      by_cases hek : e ≤ M.factorization p
      · have heM : p ^ e ∣ M := (pow_dvd_pow p hek).trans (Nat.ordProj_dvd M p)
        have her : p ^ e ∣ r.val :=
          (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left heM w.val)).mpr hsum
        exact dvd_mul_of_dvd_left ((Nat.dvd_gcd her heM).trans hgD) w.val
      · have hke : M.factorization p ≤ e := by omega
        have hsmall : p ^ M.factorization p ∣ r.val + M * w.val :=
          (pow_dvd_pow p hke).trans hsum
        exact (hgood ((Nat.dvd_add_iff_left
          (dvd_mul_of_dvd_left (Nat.ordProj_dvd M p) w.val)).mpr hsmall)).elim
  have hcast : ((D : ZMod Q) * w) = ((D * w.val : ℕ) : ZMod Q) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hcast]
  exact (dvd_natCast_val_iff hpeQ (D * w.val)).mpr hDw

#print axioms primePower_mul_dvd_of_full_part_dvd
#print axioms simultaneous_divisor_coupling

end LambertDigits.Divisors
