import LambertDigits.Certificates.NaturalAggregation
import LambertDigits.Certificates.PureExcessGeneral

/-! Identification of the r=1 aggregated input with the literal paper excess. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding LambertDigits.Binary.ProxyPairDistance

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The physical phase is the negative of the source residue for r=1. -/
def rOnePhysicalPhase {t : ℕ} (ht : 0 < t) (ξ : Fin t) : Fin t := by
  letI : NeZero t := ⟨ht.ne'⟩
  exact ⟨(-(ξ.val : ZMod t)).val, ZMod.val_lt _⟩

theorem rOnePhysicalPhase_cast {t : ℕ} (ht : 0 < t) (ξ : Fin t) :
    pureSourcePhase 1 t ξ.val = (rOnePhysicalPhase ht ξ).val := by
  letI : NeZero t := ⟨ht.ne'⟩
  change pureSourcePhase 1 t ξ.val = ((-(ξ.val : ZMod t)).val : ℤ)
  simpa only [pureSourcePhase, Nat.cast_one, neg_one_mul, Int.cast_neg, Int.cast_natCast]
    using (ZMod.val_intCast (n := t) (-(ξ.val : ℤ))).symm

theorem rOnePhysicalPhase_injective {t : ℕ} (ht : 0 < t) :
    Function.Injective (rOnePhysicalPhase ht) := by
  intro ξ η h
  have hp : pureSourcePhase 1 t ξ.val = pureSourcePhase 1 t η.val :=
    (rOnePhysicalPhase_cast ht ξ).trans
      ((congrArg (fun z : Fin t => (z.val : ℤ)) h).trans (rOnePhysicalPhase_cast ht η).symm)
  have hm := (pureSourcePhase_eq_iff (r := 1) ht ξ.val η.val).mp hp
  simp only [phasePeriod, Nat.gcd_one_left, Nat.div_one,
    Nat.mod_eq_of_lt ξ.isLt, Nat.mod_eq_of_lt η.isLt] at hm
  exact Fin.ext hm

def rOnePhysicalPhaseEquiv {t : ℕ} (ht : 0 < t) : Fin t ≃ Fin t :=
  Equiv.ofBijective (rOnePhysicalPhase ht)
    ⟨rOnePhysicalPhase_injective ht, Finite.surjective_of_injective (rOnePhysicalPhase_injective ht)⟩

theorem pureSourcePhase_rOne_iff {t : ℕ} (ht : 0 < t) (n : ℕ) (ξ : Fin t) :
    pureSourcePhase 1 t n = (rOnePhysicalPhaseEquiv ht ξ).val ↔ n % t = ξ.val := by
  change pureSourcePhase 1 t n = (rOnePhysicalPhase ht ξ).val ↔ _
  rw [← rOnePhysicalPhase_cast ht ξ]
  simpa only [phasePeriod, Nat.gcd_one_left, Nat.div_one, Nat.mod_eq_of_lt ξ.isLt]
    using pureSourcePhase_eq_iff (r := 1) ht n ξ.val

variable {a c t : ℕ} [NeZero c] (d : GeneralLocalData a)
  (sites : Finset ℕ) (k : ℕ)
  (tags : PrimeTags (ValuationActiveTag sites d.S₀ k) c)
  (hc : 2 ≤ c) (ht : 0 < t) (R : ℕ) (hR : tags.bound ≤ R)

include hc ht hR

theorem purePaperCodeDensity_rOne (x : FiniteValuationConfig sites d.S₀ k) (ξ : Fin t) :
    purePaperCodeDensity tags 1 t R (configurationUnit tags (1 * R) x)
      (rOnePhysicalPhaseEquiv ht ξ) = finiteProxyDensity d sites k t (x, ξ) := by
  unfold purePaperCodeDensity finiteProxyDensity positiveLabelFrequency
  congr 3
  ext n
  simp only [mem_filter, pureCodePhaseLabel, finiteValuationLabel, Prod.mk.injEq]
  rw [configurationUnit_general_iff tags hc (by decide : 1 ≤ 1) hR]
  simp only [pureSourcePhase_rOne_iff ht n ξ]
  have hz : valuationCode tags n ≠ 0 := (valuationCode_pos tags n).ne'
  tauto

theorem purePaperCodeCollision_rOne (x : FiniteValuationConfig sites d.S₀ k) (u : ℝ) :
    purePaperCodeCollision tags 1 t R (configurationUnit tags (1 * R) x) u =
      aggregatedUnitCollision d sites k t x u := by
  unfold purePaperCodeCollision aggregatedUnitCollision classCollisionMean
  rw [pureUnitPairs_encoded_eq tags hc (by decide : 1 ≤ 1) hR]
  congr 3
  ext p
  simp only [pureClassPairs, classPairs, mem_filter,
    pureSourceCollision_iff_cell (by decide : 1 ≤ 1), purePhysicalCell,
    Prod.mk.injEq, Fin.ext_iff, proxySubcell, Nat.mod_one, and_true]

theorem purePaperCodeCenter_rOne (x : FiniteValuationConfig sites d.S₀ k) :
    purePaperCodeCenter tags 1 t R (configurationUnit tags (1 * R) x) =
      aggregatedUnitCenter d sites k t x := by
  unfold purePaperCodeCenter aggregatedUnitCenter
  simp only [Nat.cast_one, mul_one]
  congr 1
  exact (Fintype.sum_equiv (rOnePhysicalPhaseEquiv ht) _ _
    (fun ξ => by rw [purePaperCodeDensity_rOne d sites k tags hc ht R hR])).symm

theorem configurationUnit_rOne_injective :
    Function.Injective (configurationUnit tags (1 * R)) := by
  intro x y h
  have hh := congrArg (fun z : (ZMod (c ^ (1 * R)))ˣ => (z : ZMod (c ^ (1 * R)))) h
  simp only [configurationUnit, ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (configurationCode_lt_general_modulus tags hc (by decide : 1 ≤ 1) hR _)] at hh
  exact configurationCode_injective tags hh

/-- The image of the finite code contributes exactly the intrinsic excess;
the remaining unit classes have nonnegative contributions. -/
theorem aggregatedExcessSum_le_paper_rOne (u : ℝ) :
    aggregatedExcessSum d sites k t u ≤
      ∑ γ : (ZMod (c ^ (1 * R)))ˣ,
        max 0 (purePaperCodeCollision tags 1 t R γ u - purePaperCodeCenter tags 1 t R γ) := by
  let f : (ZMod (c ^ (1 * R)))ˣ → ℝ := fun γ =>
    max 0 (purePaperCodeCollision tags 1 t R γ u - purePaperCodeCenter tags 1 t R γ)
  have hid : aggregatedExcessSum d sites k t u =
      ∑ x : FiniteValuationConfig sites d.S₀ k, f (configurationUnit tags (1 * R) x) := by
    unfold aggregatedExcessSum
    apply sum_congr rfl
    intro x hx
    dsimp [f]
    rw [purePaperCodeCollision_rOne d sites k tags hc ht R hR,
      purePaperCodeCenter_rOne d sites k tags hc ht R hR]
  rw [hid]
  calc
    _ = ∑ γ ∈ (univ : Finset (FiniteValuationConfig sites d.S₀ k)).image
        (configurationUnit tags (1 * R)), f γ :=
      (sum_image (fun x hx y hy h => configurationUnit_rOne_injective d sites k tags hc ht R hR h)).symm
    _ ≤ ∑ γ : (ZMod (c ^ (1 * R)))ˣ, f γ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_left _ _)

theorem aggregatedExcessMean_le_paper_rOne (Y : ℝ) :
    aggregatedExcessMean d sites k t Y ≤ purePaperCodeExcess tags 1 t R Y := by
  unfold aggregatedExcessMean purePaperCodeExcess LambertDigits.Collision.dilationMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum (fun _ _ => aggregatedExcessSum_le_paper_rOne d sites k tags hc ht R hR _)

omit hR

/-- The paper's exact all-scale hypothesis supplies the proved r=1 pair input. -/
theorem aggregatedExcessMean_tendsto_of_paper_rOne
    (hex : PureEncodedExcessAllScales tags 1 t) :
    Tendsto (aggregatedExcessMean d sites k t) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (aggregatedExcessMean_nonneg d sites k t))
    (Eventually.of_forall (aggregatedExcessMean_le_paper_rOne d sites k tags hc ht tags.bound le_rfl))
    (hex tags.bound tags.bound_pos)

#print axioms aggregatedExcessMean_le_paper_rOne
#print axioms aggregatedExcessMean_tendsto_of_paper_rOne

end LambertDigits.Certificates
