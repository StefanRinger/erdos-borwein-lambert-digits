import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Members
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.IndependentSymmetric

/-!
# Exact finite CRT law of the (R) sites

All means here are finite sums over the complete actual primorial
period. The single and pair factors include the prime two exactly.
-/

noncomputable section
open Finset LambertDigits.Averages
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

abbrev SmallPrime (D : ℕ) := ↥D.primesLE

def roughPeriod (D : ℕ) : ℕ := ∏ p : SmallPrime D, (p : ℕ)
def roughDensity (D : ℕ) : ℝ := ∏ p : SmallPrime D, (1-(p.val : ℝ)⁻¹)

theorem roughPeriod_eq (D : ℕ) : roughPeriod D = ∏ p ∈ D.primesLE, p := by
  exact prod_coe_sort D.primesLE (fun p : ℕ => p)

theorem roughDensity_eq (D : ℕ) :
    roughDensity D = ∏ p ∈ D.primesLE, (1-(p : ℝ)⁻¹) := by
  exact prod_coe_sort D.primesLE (fun p : ℕ => 1-(p : ℝ)⁻¹)

theorem SmallPrime.prime {D : ℕ} (p : SmallPrime D) : p.val.Prime :=
  (Nat.mem_primesLE.mp p.2).2

instance smallPrime_neZero (D : ℕ) (p : SmallPrime D) : NeZero p.val := ⟨p.prime.ne_zero⟩
theorem roughPeriod_pos (D : ℕ) : 0 < roughPeriod D :=
  prod_pos (fun p _ => p.prime.pos)
instance roughPeriod_neZero (D : ℕ) : NeZero (roughPeriod D) := ⟨(roughPeriod_pos D).ne'⟩

theorem smallPrime_pairwise (D : ℕ) :
    Pairwise (fun p q : SmallPrime D => p.val.Coprime q.val) := by
  intro p q hpq
  exact (Nat.coprime_primes p.prime q.prime).mpr
    (fun he => hpq (Subtype.ext he))

def roughCRT (D : ℕ) : ZMod (roughPeriod D) ≃+* (∀ p : SmallPrime D, ZMod p.val) :=
  ZMod.prodEquivPi (fun p : SmallPrime D => p.val) (smallPrime_pairwise D)

theorem roughCRT_apply (D : ℕ) (x : ZMod (roughPeriod D)) (p : SmallPrime D) :
    roughCRT D x p = (x.val : ZMod p.val) := by
  have h := congrFun (map_natCast (roughCRT D) x.val) p
  simpa only [ZMod.natCast_zmod_val, Pi.natCast_apply] using h

theorem zmod_natCast_zero (n p : ℕ) : (n : ZMod p)=0 ↔ p ∣ n :=
  CharP.cast_eq_zero_iff (ZMod p) p n

def nonzeroResidue {p : ℕ} (x : ZMod p) : ℝ := if x=0 then 0 else 1

theorem nonzeroResidue_mean {p : ℕ} (hp : 0 < p) :
    letI : NeZero p := ⟨hp.ne'⟩
    uniformMean (fun x : ZMod p => nonzeroResidue x) = 1-(p : ℝ)⁻¹ := by
  letI : NeZero p := ⟨hp.ne'⟩
  have hform (x : ZMod p) : nonzeroResidue x = 1-(if x=0 then 1 else 0 : ℝ) := by
    unfold nonzeroResidue
    split_ifs <;> norm_num
  simp only [hform, uniformMean, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, if_true, ZMod.card]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

theorem nonzeroResidue_shift_mean {p : ℕ} (hp : 0 < p) (h : ZMod p) :
    letI : NeZero p := ⟨hp.ne'⟩
    uniformMean (fun x : ZMod p => nonzeroResidue (x+h)) = 1-(p : ℝ)⁻¹ := by
  letI : NeZero p := ⟨hp.ne'⟩
  exact (uniformMean_equiv (Equiv.addRight h) nonzeroResidue).trans
    (nonzeroResidue_mean hp)

theorem nonzeroResidue_pair_mean {p : ℕ} (hp : 0 < p) (h : ℕ) :
    letI : NeZero p := ⟨hp.ne'⟩
    uniformMean (fun x : ZMod p => nonzeroResidue x * nonzeroResidue (x+(h : ZMod p))) =
      1-2/(p : ℝ)+(if p ∣ h then (p : ℝ)⁻¹ else 0) := by
  letI : NeZero p := ⟨hp.ne'⟩
  have hform (x : ZMod p) : nonzeroResidue x * nonzeroResidue (x+(h : ZMod p)) =
      1-(if x=0 then 1 else 0 : ℝ)-(if x=-(h : ZMod p) then 1 else 0 : ℝ)+
        (if (h : ZMod p)=0 then (if x=0 then 1 else 0 : ℝ) else 0) := by
    by_cases hx : x=0 <;> by_cases hh : (h : ZMod p)=0 <;>
      by_cases hxh : x=-(h : ZMod p) <;>
      simp_all [nonzeroResidue, add_eq_zero_iff_eq_neg]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [hform, uniformMean, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, if_true,
    ZMod.card, ← Finset.sum_ite_irrel, zmod_natCast_zero]
  split_ifs <;> simp <;> field_simp <;> ring

theorem rough_indicator_product (D n : ℕ) :
    (if RoughAt D n then (1 : ℝ) else 0) =
      ∏ p : SmallPrime D, nonzeroResidue (n : ZMod p.val) := by
  by_cases h : RoughAt D n
  · rw [if_pos h]
    symm
    apply prod_eq_one
    intro p _
    have hn := h p.val p.prime (Nat.mem_primesLE.mp p.2).1
    simp only [nonzeroResidue, zmod_natCast_zero, if_neg hn]
  · rw [if_neg h]
    symm
    apply prod_eq_zero_iff.mpr
    simp only [RoughAt, not_forall, not_not] at h
    obtain ⟨p, hp, hpD, hpn⟩ := h
    refine ⟨⟨p, Nat.mem_primesLE.mpr ⟨hpD, hp⟩⟩, mem_univ _, ?_⟩
    simp only [nonzeroResidue, zmod_natCast_zero, if_pos hpn]

theorem rough_single_mean (D : ℕ) :
    uniformMean (fun x : ZMod (roughPeriod D) =>
      if RoughAt D x.val then (1 : ℝ) else 0) = roughDensity D := by
  simp_rw [rough_indicator_product]
  letI : NeZero (∏ p : SmallPrime D, p.val) := roughPeriod_neZero D
  have he := uniformMean_crt_prod (fun p : SmallPrime D => p.val)
    (smallPrime_pairwise D) (fun _ x => nonzeroResidue x)
  change uniformMean (fun x : ZMod (roughPeriod D) =>
    ∏ p : SmallPrime D, nonzeroResidue (roughCRT D x p)) = _ at he
  have hpmean (p : SmallPrime D) := nonzeroResidue_mean p.prime.pos
  simpa only [roughCRT_apply, hpmean, roughDensity] using he

theorem rough_pair_mean (D h : ℕ) :
    uniformMean (fun x : ZMod (roughPeriod D) =>
      (if RoughAt D x.val then (1 : ℝ) else 0)*
        (if RoughAt D (x.val+h) then (1 : ℝ) else 0)) =
      ∏ p : SmallPrime D, (1-2/(p.val : ℝ)+(if p.val ∣ h then (p.val : ℝ)⁻¹ else 0)) := by
  simp_rw [rough_indicator_product, ← prod_mul_distrib, Nat.cast_add]
  letI : NeZero (∏ p : SmallPrime D, p.val) := roughPeriod_neZero D
  have he := uniformMean_crt_prod (fun p : SmallPrime D => p.val)
    (smallPrime_pairwise D) (fun p x => nonzeroResidue x * nonzeroResidue (x+(h : ZMod p.val)))
  change uniformMean (fun x : ZMod (roughPeriod D) =>
    ∏ p : SmallPrime D, nonzeroResidue (roughCRT D x p) *
      nonzeroResidue (roughCRT D x p+(h : ZMod p.val))) = _ at he
  have hpmean (p : SmallPrime D) := nonzeroResidue_pair_mean p.prime.pos h
  simpa only [roughCRT_apply, hpmean] using he

#print axioms rough_single_mean
#print axioms rough_pair_mean

end LambertDigits.Resonance.Geometry.Converse
