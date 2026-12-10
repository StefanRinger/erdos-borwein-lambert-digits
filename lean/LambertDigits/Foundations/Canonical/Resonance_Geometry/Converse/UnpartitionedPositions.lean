import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PaperData

/-!
# The actual rough-site condition and disjoint read positions

This is the deterministic content of Lemma `unshared`: an (R) site
belongs to exactly one dilation and one index. No injectivity of all
read positions is asserted; outer positions may be shared.
-/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

def RoughAt (D x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ D → ¬p ∣ x

theorem RoughAt.coprime {D x r : ℕ} (h : RoughAt D x)
    (hr : 0 < r) (hrD : r ≤ D) : r.Coprime x := by
  by_contra hn
  obtain ⟨p, hp, hpr, hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact h p hp ((Nat.le_of_dvd hr hpr).trans hrD) hpx

theorem rough_unique_dilation {D r r' x : ℕ}
    (hr : r ∈ Ioc (D / 2) D) (hr' : r' ∈ Ioc (D / 2) D)
    (hx : RoughAt D x) (hdiv : r' ∣ r * x) : r' = r := by
  obtain ⟨hrlo, hrhi⟩ := mem_Ioc.mp hr
  obtain ⟨hrlo', hrhi'⟩ := mem_Ioc.mp hr'
  have hrpos : 0 < r := by omega
  have hrpos' : 0 < r' := by omega
  have hd : r' ∣ r := (hx.coprime hrpos' hrhi').dvd_mul_right.mp hdiv
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by nlinarith
  have hkone : k = 1 := by
    have hD : D < 2*r' := by omega
    nlinarith
  simpa only [hkone, Nat.mul_one] using hk.symm

theorem ceilingSourceOffset_self_numerator {r : ℕ} (hr : 0 < r) (s j : ℕ) :
    r * (ceilIndex r s + j) = s + ceilingSourceOffset r s j := by
  have h := mul_ceilIndex_eq_residueOffset hr (Nat.ModEq.refl s)
  unfold ceilingSourceOffset
  rw [Nat.mul_add, h]
  omega

theorem rough_sourceOffset_unshared {D r r' s j j' : ℕ}
    (hr : r ∈ Ioc (D/2) D) (hr' : r' ∈ Ioc (D/2) D)
    (hx : RoughAt D (ceilIndex r s + j))
    (hsite : ceilingSourceOffset r' s j' = ceilingSourceOffset r s j) :
    r' = r ∧ j' = j := by
  have hrpos : 0 < r := by have := (mem_Ioc.mp hr).1; omega
  have hrpos' : 0 < r' := by have := (mem_Ioc.mp hr').1; omega
  have he : r' * (ceilIndex r' s + j') = r * (ceilIndex r s + j) := by
    rw [ceilingSourceOffset_self_numerator hrpos',
      ceilingSourceOffset_self_numerator hrpos, hsite]
  have hdiv : r' ∣ r * (ceilIndex r s+j) := by rw [← he]; exact Nat.dvd_mul_right _ _
  have hrr := rough_unique_dilation hr hr' hx hdiv
  refine ⟨hrr, ?_⟩
  subst r'
  have hh := Nat.eq_of_mul_eq_mul_left hrpos he
  omega

theorem rough_ap_read {D r N Q s n j : ℕ}
    (hr : r ∈ Ioc (D/2) D) (hrQ : r ∣ Q)
    (hmod : ∀ p : ℕ, p.Prime → p ≤ D → r*p ∣ Q)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass N Q s)
    (hx : RoughAt D (ceilIndex r s+j)) :
    RoughAt D (ceilIndex r n+j) := by
  intro p hp hpD hpn
  have hrpos : 0 < r := by have := (mem_Ioc.mp hr).1; omega
  have hns : Nat.ModEq Q n s := (mem_filter.mp hn).2
  have hshift := (hns.of_dvd (hmod p hp hpD)).add_right (ceilingSourceOffset r s j)
  rw [← ap_ceil_read_numerator hrpos hrQ hn j,
    ← ceilingSourceOffset_self_numerator hrpos s j] at hshift
  have hm : Nat.ModEq p (ceilIndex r n+j) (ceilIndex r s+j) :=
    Nat.ModEq.mul_left_cancel' hrpos.ne' hshift
  exact hx p hp hpD ((hm.dvd_iff (dvd_refl p)).mp hpn)

theorem dilation_mul_small_prime_dvd_modulus {D r p : ℕ}
    (hr : 0 < r) (hrD : r ≤ D) (hp : p.Prime) (hpD : p ≤ D) :
    r*p ∣ dilationCRTModulus D := by
  exact Nat.mul_dvd_mul (dvd_dilationLcm hr hrD)
    (Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hpD, hp⟩))

namespace ExponentialData
variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

theorem rough_site_unshared (Y s : ℕ) (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hx : RoughAt (C.D Y) (ceilIndex (r : ℕ) s+(j : ℕ)))
    (r' : C.Dilation Y) (j' : ↥(Ioc 0 (C.J Y)))
    (hsite : C.site Y s r' j' = C.site Y s r j) : r' = r ∧ j' = j := by
  have he := congrArg Fin.val hsite
  simp only [C.site_eq_ceilingSourceOffset] at he
  obtain ⟨hr, hj⟩ := rough_sourceOffset_unshared r.2 r'.2 hx he
  exact ⟨Subtype.ext hr, Subtype.ext hj⟩

theorem rough_ap_read_of_paperParameters {eta : ℝ} {B : ℕ}
    (h : C.PaperParameter eta B) (Y s n : ℕ)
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

end ExponentialData

#print axioms rough_unique_dilation
#print axioms rough_sourceOffset_unshared
#print axioms rough_ap_read
#print axioms ExponentialData.rough_site_unshared
#print axioms ExponentialData.rough_ap_read_of_paperParameters

end LambertDigits.Resonance.Geometry.Converse
