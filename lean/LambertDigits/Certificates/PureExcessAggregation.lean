import LambertDigits.Certificates.PureExcessPhases

/-!
# Literal positive excess for the original slope, grouped by finite valuation data

All source phases are summed inside one class before taking its positive
part. The comparison uses the exact unit codes and their proved natural
densities; there is no hypothesis about finer positive parts.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding LambertDigits.Collision

variable {a : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k r t : ℕ)

def pureAggregatedCollision (x : FiniteValuationConfig sites d.S₀ k) (u : ℝ) : ℝ :=
  ((pureClassPairs r t (fun n => finiteValuationConfig sites d.S₀ k n = x)
    (LambertDigits.Arithmetic.Model.sample u)).card : ℝ)/u

def pureAggregatedCenter (x : FiniteValuationConfig sites d.S₀ k) : ℝ :=
  (t : ℝ)/(2*r) * ∑ ξ : Fin (phasePeriod r t),
    (finiteProxyDensity d sites k (phasePeriod r t) (x,ξ))^2

def pureAggregatedExcessSum (u : ℝ) : ℝ :=
  ∑ x : FiniteValuationConfig sites d.S₀ k,
    max 0 (pureAggregatedCollision d sites k r t x u-pureAggregatedCenter d sites k r t x)

def pureAggregatedExcessMean (Y : ℝ) : ℝ :=
  dilationMean (pureAggregatedExcessSum d sites k r t) Y

theorem pureAggregatedExcessMean_nonneg (Y : ℝ) :
    0 ≤ pureAggregatedExcessMean d sites k r t Y :=
  dilation_mean_nonneg (fun _ => sum_nonneg (fun _ _ => le_max_left _ _)) Y

variable {c : ℕ} [NeZero c]
  (tags : PrimeTags (ValuationActiveTag sites d.S₀ k) c)
  (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 0 < t) (R : ℕ) (hR : tags.bound ≤ R)
  (hprime : ∀ p ∈ sites, Nat.Prime p)

include hc hr hR

theorem purePaperCodeCollision_encoded (x : FiniteValuationConfig sites d.S₀ k) (u : ℝ) :
    purePaperCodeCollision tags r t R (configurationUnit tags (r*R) x) u =
      pureAggregatedCollision d sites k r t x u := by
  unfold purePaperCodeCollision pureAggregatedCollision
  rw [pureUnitPairs_encoded_eq tags hc hr hR]

theorem configurationUnit_general_injective :
    Function.Injective (configurationUnit tags (r*R)) := by
  intro x y h
  have hh := congrArg (fun z : (ZMod (c^(r*R)))ˣ => (z : ZMod (c^(r*R)))) h
  simp only [configurationUnit,ZMod.coe_unitOfCoprime,ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (configurationCode_lt_general_modulus tags hc hr hR _)] at hh
  exact configurationCode_injective tags hh

include ht hprime

theorem pureAggregatedExcessSum_le_paper (u : ℝ) :
    pureAggregatedExcessSum d sites k r t u ≤
      ∑ γ : (ZMod (c^(r*R)))ˣ,
        max 0 (purePaperCodeCollision tags r t R γ u-purePaperCodeCenter tags r t R γ) := by
  let f : (ZMod (c^(r*R)))ˣ → ℝ := fun γ =>
    max 0 (purePaperCodeCollision tags r t R γ u-purePaperCodeCenter tags r t R γ)
  have hid : pureAggregatedExcessSum d sites k r t u =
      ∑ x : FiniteValuationConfig sites d.S₀ k, f (configurationUnit tags (r*R) x) := by
    unfold pureAggregatedExcessSum
    apply sum_congr rfl
    intro x hx
    dsimp [f]
    rw [purePaperCodeCollision_encoded d sites k r t tags hc hr R hR,
      purePaperCodeCenter_encoded d k tags hc hr ht hR hprime]
    rfl
  rw [hid]
  calc
    _ = ∑ γ ∈ (univ : Finset (FiniteValuationConfig sites d.S₀ k)).image
        (configurationUnit tags (r*R)), f γ := by
      rw [sum_image]
      intro x hx y hy h
      exact configurationUnit_general_injective d sites k r tags hc hr R hR h
    _ ≤ ∑ γ : (ZMod (c^(r*R)))ˣ, f γ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_left _ _)

theorem pureAggregatedExcessMean_le_paper (Y : ℝ) :
    pureAggregatedExcessMean d sites k r t Y ≤ purePaperCodeExcess tags r t R Y := by
  unfold pureAggregatedExcessMean purePaperCodeExcess dilationMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum (fun _ _ => pureAggregatedExcessSum_le_paper
    d sites k r t tags hc hr ht R hR hprime _)

omit hR in
theorem pureAggregatedExcessMean_tendsto_of_paper
    (hex : PureEncodedExcessAllScales tags r t) :
    Tendsto (pureAggregatedExcessMean d sites k r t) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (pureAggregatedExcessMean_nonneg d sites k r t))
    (Eventually.of_forall (pureAggregatedExcessMean_le_paper
      d sites k r t tags hc hr ht tags.bound le_rfl hprime))
    (hex tags.bound tags.bound_pos)

end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.pureAggregatedExcessMean_le_paper
#print axioms LambertDigits.Certificates.pureAggregatedExcessMean_tendsto_of_paper
