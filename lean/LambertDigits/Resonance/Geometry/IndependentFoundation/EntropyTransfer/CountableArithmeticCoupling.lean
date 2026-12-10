import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableObservables
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonProduct

/-!
# A genuine countable coupling preserving the original arithmetic sample

The original sample space and reference count-vector space may both be
infinite. Given the original weight p, its literal count map F, and a
normalized reference law q, the common mass min(F_*p,q) is lifted back to
the original sample fibers. The residuals are coupled by their product.
Thus the original sample marginal is preserved exactly, as is the full
reference marginal. A remainder W remains the unchanged function of the
original sample. The mismatch is at most the actual total variation of
the two count-vector laws; no entropy or normality estimate is an input.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

variable {Ω X Y : Type*}

def countableOverlap (r q : X → ℝ) (x : X) : ℝ := min (r x) (q x)

def countableCouplingDefect (r q : X → ℝ) : ℝ :=
  1 - ∑' x, countableOverlap r q x

/-- Literal half-L1 total variation on the full count-vector space. -/
def countableTV (r q : X → ℝ) : ℝ := (∑' x, |r x - q x|) / 2

theorem countableOverlap_nonneg {r q : X → ℝ}
    (hr : ∀ x, 0 ≤ r x) (hq : ∀ x, 0 ≤ q x) (x : X) :
    0 ≤ countableOverlap r q x := le_min (hr x) (hq x)

theorem countableOverlap_summable {r q : X → ℝ}
    (hr : ∀ x, 0 ≤ r x) (hq : ∀ x, 0 ≤ q x) (hsr : Summable r) :
    Summable (countableOverlap r q) :=
  Summable.of_nonneg_of_le (countableOverlap_nonneg hr hq)
    (fun x => min_le_left _ _) hsr

theorem countableCouplingDefect_nonneg {r q : X → ℝ}
    (hr : ∀ x, 0 ≤ r x) (hq : ∀ x, 0 ≤ q x) (hsr : HasSum r 1) :
    0 ≤ countableCouplingDefect r q := by
  have hh := Summable.tsum_le_tsum (fun x => min_le_left (r x) (q x))
    (countableOverlap_summable hr hq hsr.summable) hsr.summable
  unfold countableCouplingDefect
  exact sub_nonneg.mpr (hh.trans_eq hsr.tsum_eq)

theorem countableCouplingDefect_le_one {r q : X → ℝ}
    (hr : ∀ x, 0 ≤ r x) (hq : ∀ x, 0 ≤ q x) :
    countableCouplingDefect r q ≤ 1 := by
  unfold countableCouplingDefect
  exact sub_le_self _ (tsum_nonneg (countableOverlap_nonneg hr hq))

theorem countableCouplingDefect_eq_TV {r q : X → ℝ}
    (hr : ∀ x, 0 ≤ r x) (hq : ∀ x, 0 ≤ q x)
    (hsr : HasSum r 1) (hsq : HasSum q 1) :
    countableCouplingDefect r q = countableTV r q := by
  have hscalar (x : X) : |r x - q x| = r x + q x - 2 * countableOverlap r q x := by
    unfold countableOverlap
    by_cases h : r x ≤ q x
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have h' := (lt_of_not_ge h).le
      rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]
      ring
  have hm := countableOverlap_summable hr hq hsr.summable
  have hh := (hsr.add hsq).sub (hm.hasSum.mul_left 2)
  have habs : HasSum (fun x => |r x - q x|)
      (1 + 1 - 2 * ∑' x, countableOverlap r q x) := by
    simpa only [hscalar] using hh
  unfold countableCouplingDefect countableTV
  rw [habs.tsum_eq]
  ring

/-- A single original point is bounded by its entire count-map fiber. -/
theorem weight_le_pushforward {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hs : Summable p) (F : Ω → X) (ω : Ω) :
    p ω ≤ weightedPushforward p F (F ω) := by
  have h := hs.indicator {v | F v = F ω}
  have hh := le_hasSum h.hasSum ω (fun v _ => by
    by_cases hv : F v = F ω <;> simp [Set.indicator, hv, hp v])
  change p ω ≤ ∑' v, {v | F v = F ω}.indicator p v
  simpa only [Set.indicator_of_mem (show ω ∈ {v | F v = F ω} from rfl)] using hh

/-- The common reference mass assigned to an original arithmetic point.
Division by a zero count-law atom is harmless: that fiber has p-mass zero. -/
def arithmeticAccepted (p : Ω → ℝ) (F : Ω → X) (q : X → ℝ) (ω : Ω) : ℝ :=
  p ω * (countableOverlap (weightedPushforward p F) q (F ω) /
    weightedPushforward p F (F ω))

def arithmeticResidual (p : Ω → ℝ) (F : Ω → X) (q : X → ℝ) (ω : Ω) : ℝ :=
  p ω - arithmeticAccepted p F q ω

def arithmeticReferenceResidual (p : Ω → ℝ) (F : Ω → X) (q : X → ℝ) (x : X) : ℝ :=
  q x - countableOverlap (weightedPushforward p F) q x

theorem arithmeticAccepted_nonneg {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x) (F : Ω → X) (ω : Ω) :
    0 ≤ arithmeticAccepted p F q ω :=
  mul_nonneg (hp ω) (div_nonneg
    (countableOverlap_nonneg (fun x => weightedEventMass_nonneg hp _) hq (F ω))
    (weightedEventMass_nonneg hp _))

theorem arithmeticAccepted_le_weight {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (F : Ω → X) (ω : Ω) :
    arithmeticAccepted p F q ω ≤ p ω := by
  have hr0 : 0 ≤ weightedPushforward p F (F ω) := weightedEventMass_nonneg hp _
  unfold arithmeticAccepted
  by_cases hz : weightedPushforward p F (F ω) = 0
  · simp only [hz, div_zero, mul_zero]
    exact hp ω
  · have hr : 0 < weightedPushforward p F (F ω) := lt_of_le_of_ne hr0 (Ne.symm hz)
    exact (mul_le_mul_of_nonneg_left ((div_le_one hr).mpr (min_le_left _ _)) (hp ω)).trans_eq
      (mul_one _)

theorem arithmeticResidual_nonneg {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (F : Ω → X) (ω : Ω) :
    0 ≤ arithmeticResidual p F q ω := sub_nonneg.mpr (arithmeticAccepted_le_weight hp F ω)

theorem arithmeticReferenceResidual_nonneg (p : Ω → ℝ) (F : Ω → X) (q : X → ℝ) (x : X) :
    0 ≤ arithmeticReferenceResidual p F q x := sub_nonneg.mpr (min_le_right _ _)

/-- The lifted common part has exactly the required common count-law atom. -/
theorem arithmeticAccepted_pushforward {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x) (F : Ω → X) (x : X) :
    weightedPushforward (arithmeticAccepted p F q) F x =
      countableOverlap (weightedPushforward p F) q x := by
  have he : {ω | F ω = x}.indicator (arithmeticAccepted p F q) =
      fun ω => ({ω | F ω = x}.indicator p ω) *
        (countableOverlap (weightedPushforward p F) q x / weightedPushforward p F x) := by
    funext ω
    by_cases hω : F ω = x <;> simp [Set.indicator, arithmeticAccepted, hω]
  unfold weightedPushforward at *
  unfold weightedEventMass at he ⊢
  rw [he, tsum_mul_right]
  change weightedPushforward p F x *
      (countableOverlap (weightedPushforward p F) q x / weightedPushforward p F x) =
        countableOverlap (weightedPushforward p F) q x
  by_cases hz : weightedPushforward p F x = 0
  · have hm : countableOverlap (weightedPushforward p F) q x = 0 := by
      unfold countableOverlap
      rw [hz, min_eq_left (hq x)]
    rw [hz, hm]
    simp
  · exact mul_div_cancel₀ _ hz

theorem arithmeticAccepted_hasSum {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x) (hsp : Summable p) (F : Ω → X) :
    HasSum (arithmeticAccepted p F q)
      (1 - countableCouplingDefect (weightedPushforward p F) q) := by
  have hd : Summable (arithmeticAccepted p F q) :=
    Summable.of_nonneg_of_le (arithmeticAccepted_nonneg hp hq F)
      (arithmeticAccepted_le_weight hp F) hsp
  have hf := hasSum_weightedPushforward hd.hasSum F
  have he : weightedPushforward (arithmeticAccepted p F q) F =
      countableOverlap (weightedPushforward p F) q :=
    funext (arithmeticAccepted_pushforward hp hq F)
  rw [he] at hf
  convert hd.hasSum using 1
  rw [← hf.tsum_eq]
  unfold countableCouplingDefect
  ring

theorem arithmeticResidual_hasSum {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x) (hsp : HasSum p 1) (F : Ω → X) :
    HasSum (arithmeticResidual p F q) (countableCouplingDefect (weightedPushforward p F) q) := by
  have hh := hsp.sub (arithmeticAccepted_hasSum hp hq hsp.summable F)
  change HasSum (fun ω => p ω - arithmeticAccepted p F q ω)
    (countableCouplingDefect (weightedPushforward p F) q)
  simpa only [sub_sub_cancel] using hh

theorem arithmeticReferenceResidual_hasSum {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x)
    (hsp : HasSum p 1) (hsq : HasSum q 1) (F : Ω → X) :
    HasSum (arithmeticReferenceResidual p F q)
      (countableCouplingDefect (weightedPushforward p F) q) := by
  have hm := countableOverlap_summable (fun x => weightedEventMass_nonneg hp _) hq
    (hasSum_weightedPushforward hsp F).summable
  exact hsq.sub hm.hasSum

/-- The accepted part keeps the original count vector unchanged. -/
def arithmeticCouplingDiagonal (p : Ω → ℝ) (F : Ω → X) (q : X → ℝ)
    (z : Ω × X) : ℝ :=
  if F z.1 = z.2 then arithmeticAccepted p F q z.1 else 0

/-- The two residual masses are coupled independently, only after their
common diagonal part has been removed. -/
def arithmeticCouplingRemainder (p : Ω → ℝ) (F : Ω → X) (q : X → ℝ)
    (z : Ω × X) : ℝ :=
  arithmeticResidual p F q z.1 * arithmeticReferenceResidual p F q z.2 /
    countableCouplingDefect (weightedPushforward p F) q

def arithmeticCoupling (p : Ω → ℝ) (F : Ω → X) (q : X → ℝ) (z : Ω × X) : ℝ :=
  arithmeticCouplingDiagonal p F q z + arithmeticCouplingRemainder p F q z

theorem arithmeticCouplingDiagonal_hasSum {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x) (hsp : Summable p) (F : Ω → X) :
    HasSum (arithmeticCouplingDiagonal p F q)
      (1 - countableCouplingDefect (weightedPushforward p F) q) := by
  let g : Ω → Ω × X := fun ω => (ω, F ω)
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  have hz : ∀ z, z ∉ Set.range g → arithmeticCouplingDiagonal p F q z = 0 := by
    intro z hz
    have hne : F z.1 ≠ z.2 := by
      intro he
      apply hz
      exact ⟨z.1, Prod.ext rfl he⟩
    simp only [arithmeticCouplingDiagonal, if_neg hne]
  apply (hg.hasSum_iff hz).mp
  simpa only [Function.comp_def, g, arithmeticCouplingDiagonal, ↓reduceIte] using
    arithmeticAccepted_hasSum hp hq hsp F

theorem arithmeticCouplingRemainder_nonneg {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x) (hsp : HasSum p 1)
    (F : Ω → X) (z : Ω × X) : 0 ≤ arithmeticCouplingRemainder p F q z :=
  div_nonneg (mul_nonneg (arithmeticResidual_nonneg hp F z.1)
    (arithmeticReferenceResidual_nonneg p F q z.2))
    (countableCouplingDefect_nonneg (fun x => weightedEventMass_nonneg hp _) hq
      (hasSum_weightedPushforward hsp F))

theorem arithmeticCouplingRemainder_hasSum {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x)
    (hsp : HasSum p 1) (hsq : HasSum q 1) (F : Ω → X) :
    HasSum (arithmeticCouplingRemainder p F q)
      (countableCouplingDefect (weightedPushforward p F) q) := by
  let delta := countableCouplingDefect (weightedPushforward p F) q
  have ha := arithmeticResidual_hasSum hp hq hsp F
  have hb := arithmeticReferenceResidual_hasSum hp hq hsp hsq F
  have hh := (ha.mul hb (ha.summable.mul_of_nonneg hb.summable
    (arithmeticResidual_nonneg hp F) (arithmeticReferenceResidual_nonneg p F q))).div_const delta
  have he : delta * delta / delta = delta := by
    by_cases hd : delta = 0
    · simp [hd]
    · exact mul_div_cancel_right₀ _ hd
  change HasSum (arithmeticCouplingRemainder p F q) (delta * delta / delta) at hh
  rwa [he] at hh

theorem arithmeticCoupling_nonneg {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x) (hsp : HasSum p 1)
    (F : Ω → X) (z : Ω × X) : 0 ≤ arithmeticCoupling p F q z := by
  apply add_nonneg _ (arithmeticCouplingRemainder_nonneg hp hq hsp F z)
  unfold arithmeticCouplingDiagonal
  split_ifs
  · exact arithmeticAccepted_nonneg hp hq F z.1
  · exact le_refl _

theorem arithmeticCoupling_hasSum {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x)
    (hsp : HasSum p 1) (hsq : HasSum q 1) (F : Ω → X) :
    HasSum (arithmeticCoupling p F q) 1 := by
  have hh := (arithmeticCouplingDiagonal_hasSum hp hq hsp.summable F).add
    (arithmeticCouplingRemainder_hasSum hp hq hsp hsq F)
  change HasSum (fun z => arithmeticCouplingDiagonal p F q z +
    arithmeticCouplingRemainder p F q z) 1
  simpa only [sub_add_cancel] using hh

/-- Exact original-sample marginal, including zero-mass fibers. -/
theorem arithmeticCoupling_left_sum {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x)
    (hsp : HasSum p 1) (hsq : HasSum q 1) (F : Ω → X) (ω : Ω) :
    (∑' x, arithmeticCoupling p F q (ω, x)) = p ω := by
  have hd := (arithmeticCouplingDiagonal_hasSum hp hq hsp.summable F).summable.prod_factor ω
  have hr := (arithmeticCouplingRemainder_hasSum hp hq hsp hsq F).summable.prod_factor ω
  have hb := arithmeticReferenceResidual_hasSum hp hq hsp hsq F
  unfold arithmeticCoupling
  rw [hd.tsum_add hr]
  unfold arithmeticCouplingDiagonal arithmeticCouplingRemainder
  dsimp only
  rw [tsum_ite_eq', tsum_div_const, tsum_mul_left, hb.tsum_eq]
  by_cases hdelta : countableCouplingDefect (weightedPushforward p F) q = 0
  · have ha := arithmeticResidual_hasSum hp hq hsp F
    have hle := le_hasSum ha ω (fun v _ => arithmeticResidual_nonneg hp F v)
    have hz : arithmeticResidual p F q ω = 0 :=
      le_antisymm (hle.trans_eq hdelta) (arithmeticResidual_nonneg hp F ω)
    rw [hdelta, mul_zero, div_zero, add_zero]
    exact (sub_eq_zero.mp hz).symm
  · rw [mul_div_cancel_right₀ _ hdelta]
    unfold arithmeticResidual
    ring

/-- Exact full reference marginal. No finite truncation of X is used. -/
theorem arithmeticCoupling_right_sum {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x)
    (hsp : HasSum p 1) (hsq : HasSum q 1) (F : Ω → X) (x : X) :
    (∑' ω, arithmeticCoupling p F q (ω, x)) = q x := by
  have hd := (arithmeticCouplingDiagonal_hasSum hp hq hsp.summable F).summable.prod_symm.prod_factor x
  have hr := (arithmeticCouplingRemainder_hasSum hp hq hsp hsq F).summable.prod_symm.prod_factor x
  change Summable (fun ω => arithmeticCouplingDiagonal p F q (ω, x)) at hd
  change Summable (fun ω => arithmeticCouplingRemainder p F q (ω, x)) at hr
  have ha := arithmeticResidual_hasSum hp hq hsp F
  have hdiag : (∑' ω, arithmeticCouplingDiagonal p F q (ω, x)) =
      countableOverlap (weightedPushforward p F) q x := by
    change weightedPushforward (arithmeticAccepted p F q) F x = _
    exact arithmeticAccepted_pushforward hp hq F x
  unfold arithmeticCoupling
  rw [hd.tsum_add hr, hdiag]
  unfold arithmeticCouplingRemainder
  dsimp only
  rw [tsum_div_const, tsum_mul_right, ha.tsum_eq]
  by_cases hdelta : countableCouplingDefect (weightedPushforward p F) q = 0
  · have hb := arithmeticReferenceResidual_hasSum hp hq hsp hsq F
    have hle := le_hasSum hb x (fun y _ => arithmeticReferenceResidual_nonneg p F q y)
    have hz : arithmeticReferenceResidual p F q x = 0 :=
      le_antisymm (hle.trans_eq hdelta) (arithmeticReferenceResidual_nonneg p F q x)
    rw [hdelta, zero_mul, zero_div, add_zero]
    exact (sub_eq_zero.mp hz).symm
  · rw [mul_div_cancel_left₀ _ hdelta]
    unfold arithmeticReferenceResidual
    ring

/-- Marginals of a genuine summable product-space weight, expressed in
the same pushforward interface used by the concrete entropy theorem. -/
theorem weightedPushforward_fst_eq_tsum {J : Ω × X → ℝ} (hJ : Summable J) (ω : Ω) :
    weightedPushforward J Prod.fst ω = ∑' x, J (ω, x) := by
  unfold weightedPushforward weightedEventMass
  rw [(hJ.indicator {z | z.1 = ω}).tsum_prod]
  rw [tsum_eq_single ω]
  · simp only [Set.indicator_apply, Set.mem_setOf_eq, ite_true]
  · intro v hv
    simp [Set.indicator, hv]

theorem weightedPushforward_snd_eq_tsum {J : Ω × X → ℝ} (hJ : Summable J) (x : X) :
    weightedPushforward J Prod.snd x = ∑' ω, J (ω, x) := by
  unfold weightedPushforward weightedEventMass
  rw [(hJ.indicator {z | z.2 = x}).tsum_prod]
  apply tsum_congr
  intro ω
  simp only [Set.indicator_apply, Set.mem_setOf_eq, tsum_ite_eq]

theorem arithmeticCoupling_left {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x)
    (hsp : HasSum p 1) (hsq : HasSum q 1) (F : Ω → X) (ω : Ω) :
    weightedPushforward (arithmeticCoupling p F q) Prod.fst ω = p ω := by
  rw [weightedPushforward_fst_eq_tsum (arithmeticCoupling_hasSum hp hq hsp hsq F).summable]
  exact arithmeticCoupling_left_sum hp hq hsp hsq F ω

theorem arithmeticCoupling_right {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x)
    (hsp : HasSum p 1) (hsq : HasSum q 1) (F : Ω → X) (x : X) :
    weightedPushforward (arithmeticCoupling p F q) Prod.snd x = q x := by
  rw [weightedPushforward_snd_eq_tsum (arithmeticCoupling_hasSum hp hq hsp hsq F).summable]
  exact arithmeticCoupling_right_sum hp hq hsp hsq F x

/-- Every original observable, in particular the frozen remainder W,
retains its exact original marginal under the explicit coupling. -/
theorem arithmeticCoupling_preserves_observable {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x)
    (hsp : HasSum p 1) (hsq : HasSum q 1) (F : Ω → X) (W : Ω → Y) (w : Y) :
    weightedPushforward (arithmeticCoupling p F q) (fun z => W z.1) w =
      weightedPushforward p W w := by
  have hh := weightedEventMass_pushforward (arithmeticCoupling_hasSum hp hq hsp hsq F).summable
    Prod.fst {ω | W ω = w}
  rw [funext (arithmeticCoupling_left hp hq hsp hsq F)] at hh
  exact hh.symm

/-- The actual count-vector mismatch costs at most literal total variation.
The reference source can have its entire infinite Poisson support. -/
theorem arithmeticCoupling_mismatch_le_TV {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x)
    (hsp : HasSum p 1) (hsq : HasSum q 1) (F : Ω → X) :
    weightedEventMass (arithmeticCoupling p F q) {z | F z.1 ≠ z.2} ≤
      countableTV (weightedPushforward p F) q := by
  rw [← countableCouplingDefect_eq_TV (r := weightedPushforward p F)
    (fun x => weightedEventMass_nonneg hp _) hq (hasSum_weightedPushforward hsp F) hsq]
  have hJ := arithmeticCoupling_hasSum hp hq hsp hsq F
  have hR := arithmeticCouplingRemainder_hasSum hp hq hsp hsq F
  apply (Summable.tsum_le_tsum _ (hJ.summable.indicator {z | F z.1 ≠ z.2}) hR.summable).trans_eq hR.tsum_eq
  intro z
  by_cases he : F z.1 = z.2
  · simp only [Set.indicator_of_notMem (show z ∉ {z | F z.1 ≠ z.2} from fun h => h he)]
    exact arithmeticCouplingRemainder_nonneg hp hq hsp F z
  · simp only [Set.indicator_of_mem (show z ∈ {z | F z.1 ≠ z.2} from he),
      arithmeticCoupling, arithmeticCouplingDiagonal,
      if_neg he, zero_add, le_refl]

/-- A fully explicit coupling theorem, with neither sample space assumed
finite and with the original arithmetic point as its first coordinate. -/
theorem exists_countable_arithmetic_coupling {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x)
    (hsp : HasSum p 1) (hsq : HasSum q 1) (F : Ω → X) :
    ∃ J : Ω × X → ℝ, (∀ z, 0 ≤ J z) ∧ HasSum J 1 ∧
      (∀ ω, weightedPushforward J Prod.fst ω = p ω) ∧
      (∀ x, weightedPushforward J Prod.snd x = q x) ∧
      weightedEventMass J {z | F z.1 ≠ z.2} ≤ countableTV (weightedPushforward p F) q :=
  ⟨arithmeticCoupling p F q, arithmeticCoupling_nonneg hp hq hsp F,
    arithmeticCoupling_hasSum hp hq hsp hsq F, arithmeticCoupling_left hp hq hsp hsq F,
    arithmeticCoupling_right hp hq hsp hsq F, arithmeticCoupling_mismatch_le_TV hp hq hsp hsq F⟩

end
end LambertDigits.Digits.Foundation.EntropyTransfer
