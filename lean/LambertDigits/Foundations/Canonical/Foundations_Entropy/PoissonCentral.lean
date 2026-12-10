import LambertDigits.Foundations.Canonical.Foundations_Entropy.TowerFinite
import LambertDigits.Arithmetic.Model.PoissonAtom
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# The centrally conditioned Poisson counts in the example

The distribution is the actual Poisson mass restricted to
`|z-μ| ≤ ν√μ` and divided by its total mass there.
Normalization, loss probability and atom cap are derived from the
unchanged Poisson moments and the established Stirling bound.
The arithmetic remainder does not occur in these statements.
-/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy

open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer

/-- The two existing Poisson masses are literally the same function. -/
theorem poisson_weight_eq_poisson_mass (μ : ℝ) (n : ℕ) :
    poissonWeight μ n = LambertDigits.Arithmetic.Model.PaperParameter.poissonMass μ n := rfl

/-- The constant three used in Appendix, already for mean at least one.
-/
theorem poisson_atom_le_three_div_sqrt {μ : ℝ} (hμ : 1 ≤ μ) (n : ℕ) :
    poissonWeight μ n ≤ 3 / sqrt μ := by
  have hμpos : 0 < μ := by linarith
  by_cases hμtwo : 2 ≤ μ
  · have h := LambertDigits.Arithmetic.Model.poisson_mass_le_two_div_sqrt hμtwo n
    rw [← poisson_weight_eq_poisson_mass] at h
    exact h.trans (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 3)
      (sqrt_nonneg μ))
  · have hp : poissonWeight μ n ≤ 1 := by
      have h := (hasSum_poissonWeight hμpos.le).summable.le_tsum n
        (fun k _ => poissonWeight_nonneg hμpos.le k)
      simpa only [(hasSum_poissonWeight hμpos.le).tsum_eq] using h
    have hs : sqrt μ ≤ 3 := (sqrt_le_iff).mpr ⟨by norm_num, by nlinarith⟩
    exact hp.trans ((le_div_iff₀ (sqrt_pos.mpr hμpos)).mpr (by simpa using hs))

/-- The finite central region of the actual natural-number count. -/
def poissonCentral (μ ν : ℝ) : Finset ℕ :=
  (range (⌊μ + ν * sqrt μ⌋₊ + 1)).filter (fun n => |(n : ℝ) - μ| ≤ ν * sqrt μ)

theorem mem_poisson_central (μ ν : ℝ) (n : ℕ) :
    n ∈ poissonCentral μ ν ↔ |(n : ℝ) - μ| ≤ ν * sqrt μ := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro hn
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hn⟩
    exact Nat.lt_succ_of_le (Nat.le_floor (by linarith [(abs_le.mp hn).2]))

def poissonCentralMass (μ ν : ℝ) : ℝ :=
  ∑ n ∈ poissonCentral μ ν, poissonWeight μ n

theorem poisson_central_mass_eq_event (μ ν : ℝ) :
    poissonCentralMass μ ν =
      poissonEventMass μ {n | |(n : ℝ) - μ| ≤ ν * sqrt μ} := by
  unfold poissonCentralMass poissonEventMass
  rw [tsum_eq_sum (s := poissonCentral μ ν) (fun n hn => by
    have hout : n ∉ {n : ℕ | |(n : ℝ) - μ| ≤ ν * sqrt μ} :=
      mt (mem_poisson_central μ ν n).mpr hn
    simp only [Set.indicator_of_notMem hout])]
  apply sum_congr rfl
  intro n hn
  exact (Set.indicator_of_mem
    (show n ∈ {n : ℕ | |(n : ℝ) - μ| ≤ ν * sqrt μ} from
      (mem_poisson_central μ ν n).mp hn) (poissonWeight μ)).symm

/-- The central loss is at most `ν⁻²`; this is Chebyshev's inequality
for the actual summed Poisson distribution, whose variance μ is established. -/
theorem poisson_central_loss {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    1 - poissonCentralMass μ ν ≤ 1 / ν ^ 2 := by
  let E : Set ℕ := {n | |(n : ℝ) - μ| ≤ ν * sqrt μ}
  have htail := poisson_event_variance_bound hμ.le Eᶜ
    (mul_pos hν (sqrt_pos.mpr hμ)) (by
      intro n hn
      change ¬ |(n : ℝ) - μ| ≤ ν * sqrt μ at hn
      exact (lt_of_not_ge hn).le)
  have hcomp : poissonEventMass μ Eᶜ = 1 - poissonCentralMass μ ν := by
    rw [poisson_central_mass_eq_event]
    exact weightedEventMass_compl (hasSum_poissonWeight hμ.le) E
  rw [hcomp] at htail
  have hcancel : μ / (ν * sqrt μ) ^ 2 = 1 / ν ^ 2 := by
    rw [mul_pow, sq_sqrt hμ.le]
    field_simp
  simpa only [hcancel] using htail

theorem poisson_central_mass_ge_half {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν) :
    (1 / 2 : ℝ) ≤ poissonCentralMass μ ν := by
  have hνpos : 0 < ν := by linarith
  have hinv : (1 : ℝ) / ν ^ 2 ≤ 1 / 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hνpos)).mpr
    nlinarith
  linarith [poisson_central_loss hμ hνpos]

theorem poisson_central_mass_pos {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν) :
    0 < poissonCentralMass μ ν :=
  lt_of_lt_of_le (by norm_num) (poisson_central_mass_ge_half hμ hν)

/-- The actual conditioned mass, also defined outside the central region
and equal to zero there. -/
def poissonCentralWeight (μ ν : ℝ) (n : ℕ) : ℝ :=
  if n ∈ poissonCentral μ ν then poissonWeight μ n / poissonCentralMass μ ν else 0

theorem poisson_central_weight_nonneg {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν) (n : ℕ) :
    0 ≤ poissonCentralWeight μ ν n := by
  unfold poissonCentralWeight
  split_ifs
  · exact div_nonneg (poissonWeight_nonneg hμ.le n) (poisson_central_mass_pos hμ hν).le
  · exact le_rfl

theorem poisson_central_weight_sum {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν) :
    (∑ n ∈ poissonCentral μ ν, poissonCentralWeight μ ν n) = 1 := by
  calc
    (∑ n ∈ poissonCentral μ ν, poissonCentralWeight μ ν n) =
        (∑ n ∈ poissonCentral μ ν, poissonWeight μ n) /
          poissonCentralMass μ ν := by
      rw [sum_div]
      apply sum_congr rfl
      intro n hn
      simp only [poissonCentralWeight, if_pos hn]
    _ = 1 := div_self (poisson_central_mass_pos hμ hν).ne'

theorem poisson_central_weight_has_sum {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν) :
    HasSum (poissonCentralWeight μ ν) 1 := by
  have hs : Function.HasFiniteSupport (poissonCentralWeight μ ν) := by
    apply Set.Finite.subset (poissonCentral μ ν).finite_toSet
    intro n hn
    by_contra hout
    have hout' : n ∉ poissonCentral μ ν := hout
    exact hn (by simp only [poissonCentralWeight, if_neg hout'])
  have ht : (∑' n, poissonCentralWeight μ ν n) = 1 := by
    rw [tsum_eq_sum (s := poissonCentral μ ν) (fun n hn => by
      simp only [poissonCentralWeight, if_neg hn])]
    exact poisson_central_weight_sum hμ hν
  have hs' : Summable (poissonCentralWeight μ ν) := summable_of_hasFiniteSupport hs
  exact ht ▸ hs'.hasSum

/-- The central distribution is normalized; its mass function is the actual
conditional Poisson mass, not an abstract replacement law. -/
def poissonCentralLaw {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν) :
    LambertDigits.Arithmetic.Model.DiscreteDistribution ℕ where
  mass := poissonCentralWeight μ ν
  nonneg := poisson_central_weight_nonneg hμ hν
  sum := poisson_central_weight_has_sum hμ hν

/-- The atom cap `6/√μ` from Section after central conditioning.
-/
theorem poisson_central_atom {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (n : ℕ) :
    poissonCentralWeight μ ν n ≤ 6 / sqrt μ := by
  have hμpos : 0 < μ := by linarith
  have hMpos := poisson_central_mass_pos hμpos hν
  unfold poissonCentralWeight
  split_ifs
  · have hcap := poisson_atom_le_three_div_sqrt hμ n
    have hM := poisson_central_mass_ge_half hμpos hν
    calc
      _ ≤ (3 / sqrt μ) / poissonCentralMass μ ν :=
        div_le_div_of_nonneg_right hcap hMpos.le
      _ ≤ (3 / sqrt μ) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hM
      _ = 6 / sqrt μ := by ring
  · positivity

/-- Finite-sample formulation of the same central Poisson mass. -/
def poissonCentralSample {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν) : Sample ℕ where
  s := poissonCentral μ ν
  w := poissonCentralWeight μ ν
  w_nonneg := fun n _ => poisson_central_weight_nonneg hμ hν n
  sum_w := poisson_central_weight_sum hμ hν

theorem poisson_central_sample_law_id {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν) (n : ℕ) :
    (poissonCentralSample hμ hν).law id n = poissonCentralWeight μ ν n := by
  unfold Sample.law poissonCentralSample
  by_cases hn : n ∈ poissonCentral μ ν
  · have hfilter : (poissonCentral μ ν).filter (fun k => id k = n) = {n} := by
      ext k
      simp only [mem_filter, id_eq, mem_singleton]
      constructor
      · exact And.right
      · intro h; exact ⟨h.symm ▸ hn, h⟩
    rw [hfilter, sum_singleton]
  · have hfilter : (poissonCentral μ ν).filter (fun k => id k = n) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro k hk hkn
      exact hn (hkn ▸ hk)
    simp only [hfilter, sum_empty, poissonCentralWeight, if_neg hn]

theorem poisson_central_sample_atom {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (n : ℕ) :
    (poissonCentralSample (by linarith : 0 < μ) hν).law id n ≤ 6 / sqrt μ := by
  rw [poisson_central_sample_law_id]
  exact poisson_central_atom hμ hν n

/-- Injectively renaming a finite count preserves every individual atom
mass; the statement is used for the actual weighted values. -/
theorem sample_law_of_injective {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : Sample ι) (f : ι → α) (hf : Function.Injective f) {i : ι} (hi : i ∈ S.s) :
    S.law f (f i) = S.w i := by
  unfold Sample.law
  have hfilter : S.s.filter (fun j => f j = f i) = {i} := by
    ext j
    simp only [mem_filter, mem_singleton]
    constructor
    · exact fun h => hf h.2
    · intro h; exact ⟨h.symm ▸ hi, congrArg f h⟩
  rw [hfilter, sum_singleton]

/-- A scaled finite subset of the natural numbers has at most
`(b-a)/s+1` values in a real interval. -/
theorem scaledNat_interval_card (S : Finset ℕ) {s : ℝ} (hs : 0 < s)
    (a b : ℝ) (hab : a ≤ b) :
    (((S.image (fun n : ℕ => s * (n : ℝ))).filter (fun x => a ≤ x ∧ x ≤ b)).card : ℝ) ≤
      (b - a) / s + 1 := by
  let f : ℕ → ℝ := fun n => s * (n : ℝ)
  let T := S.filter (fun n => a ≤ f n ∧ f n ≤ b)
  have hinj : Function.Injective f := by
    intro i j hij
    exact_mod_cast (mul_left_cancel₀ hs.ne' hij)
  have himage : (S.image f).filter (fun x => a ≤ x ∧ x ≤ b) = T.image f := by
    ext x
    simp only [T, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨n, hn, rfl⟩, hi⟩
      exact ⟨n, ⟨hn, hi⟩, rfl⟩
    · rintro ⟨n, ⟨hn, hi⟩, rfl⟩
      exact ⟨⟨n, hn, rfl⟩, hi⟩
  change (((S.image f).filter (fun x => a ≤ x ∧ x ≤ b)).card : ℝ) ≤ _
  rw [himage, card_image_of_injective T hinj]
  by_cases hT : T.Nonempty
  · let lo := T.min' hT
    let hi := T.max' hT
    have hlo : lo ∈ T := min'_mem T hT
    have hhi : hi ∈ T := max'_mem T hT
    have hle : lo ≤ hi := min'_le T hi hhi
    have hsub : T ⊆ Icc lo hi := by
      intro n hn
      exact mem_Icc.mpr ⟨min'_le T n hn, le_max' T n hn⟩
    have hcard : T.card ≤ hi + 1 - lo := by
      simpa only [Nat.card_Icc] using card_le_card hsub
    have hcardR : (T.card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) + 1 := by
      have hh : (T.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hh
      linarith
    have hloB := (mem_filter.mp hlo).2
    have hhiB := (mem_filter.mp hhi).2
    have hspan : (hi : ℝ) - (lo : ℝ) ≤ (b - a) / s := by
      apply (le_div_iff₀ hs).mpr
      dsimp [f] at hloB hhiB
      nlinarith
    linarith
  · have he : T = ∅ := not_nonempty_iff_eq_empty.mp hT
    rw [he, card_empty, Nat.cast_zero]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hab) hs.le) zero_le_one

/-- The actual scaled central Poisson count as a finite summand.
Interval-atom theorems about already encoded words are not assumed. -/
def poissonCentralSummand {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (s : ℝ) (hs : 0 < s) : LambertDigits.Digits.Foundation.Pivot.FiniteSummand where
  support := (poissonCentral μ ν).image (fun n : ℕ => s * (n : ℝ))
  mass := (poissonCentralSample (by linarith : 0 < μ) hν).law (fun n : ℕ => s * (n : ℝ))
  mass_nonneg := fun x _ => Sample.law_nonneg _ _ x
  mass_sum := Sample.sum_law _ _
  lower := s * (μ - ν * sqrt μ)
  upper := s * (μ + ν * sqrt μ)
  lower_le_upper := by
    apply mul_le_mul_of_nonneg_left _ hs.le
    have hprod : 0 ≤ ν * sqrt μ := mul_nonneg (by linarith) (sqrt_nonneg μ)
    linarith
  support_bounds := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    have hb := abs_le.mp ((mem_poisson_central μ ν n).mp hn)
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) hs.le,
      mul_le_mul_of_nonneg_left (by linarith) hs.le⟩
  cap := 6 / sqrt μ
  cap_nonneg := by positivity
  mass_le_cap := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    have hinj : Function.Injective (fun n : ℕ => s * (n : ℝ)) := by
      intro i j hij
      exact_mod_cast (mul_left_cancel₀ hs.ne' hij)
    rw [sample_law_of_injective _ _ hinj hn]
    exact poisson_central_atom hμ hν n
  separation := s
  separation_pos := hs
  interval_count := scaledNat_interval_card (poissonCentral μ ν) hs

theorem poisson_central_summand_width {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (s : ℝ) (hs : 0 < s) :
    (poissonCentralSummand hμ hν s hs).upper -
      (poissonCentralSummand hμ hν s hs).lower = 2 * ν * sqrt μ * s := by
  dsimp [poissonCentralSummand]
  ring

/-- The finite tower interface therefore applies directly to every list
of central Poisson pivots. The only unresolved inputs of this specialization
are the explicit size and separation conditions. -/
theorem poisson_central_tower {ι : Type*} {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (scales : List {s : ℝ // 0 < s}) (a b : ι → ℝ) {δ gap : ℝ}
    (hδ : 0 ≤ δ) (hgap : 0 < gap) (hlen : ∀ i, b i - a i ≤ δ)
    (hsep : ∀ i j, i ≠ j → b i + gap ≤ a j ∨ b j + gap ≤ a i)
    (hshort : ShortAtEveryPivot
      (scales.map (fun s : {s : ℝ // 0 < s} => poissonCentralSummand hμ hν s.1 s.2)) δ)
    (hwidth : LambertDigits.Digits.Foundation.Pivot.widthSum
      (scales.map (fun s : {s : ℝ // 0 < s} => poissonCentralSummand hμ hν s.1 s.2)) < gap)
    (σ : ℝ) :
    finiteSumEventMass
      (scales.map (fun s : {s : ℝ // 0 < s} => poissonCentralSummand hμ hν s.1 s.2))
      (fun x => if σ + x ∈ ⋃ i, Set.Icc (a i) (b i) then 1 else 0) ≤
        (6 / sqrt μ) ^ scales.length := by
  have h := finite_tower_periodic
    (scales.map (fun s : {s : ℝ // 0 < s} => poissonCentralSummand hμ hν s.1 s.2))
    a b hδ hgap hlen hsep hshort hwidth σ
  have hprod : pivotCapProduct
      (scales.map (fun s : {s : ℝ // 0 < s} => poissonCentralSummand hμ hν s.1 s.2)) =
        (6 / sqrt μ) ^ scales.length := by
    clear h hshort hwidth
    induction scales with
    | nil => simp [pivotCapProduct]
    | cons s scales ih =>
      change (6 / sqrt μ) * pivotCapProduct
        (scales.map (fun s : {s : ℝ // 0 < s} => poissonCentralSummand hμ hν s.1 s.2)) =
          (6 / sqrt μ) ^ (scales.length + 1)
      rw [ih, pow_succ, mul_comm]
  rwa [hprod] at h

set_option pp.proofs false in
#print poisson_central_loss
#print axioms poisson_central_loss
set_option pp.proofs false in
#print poisson_central_weight_has_sum
#print axioms poisson_central_weight_has_sum
set_option pp.proofs false in
#print poisson_central_atom
#print axioms poisson_central_atom
set_option pp.proofs false in
#print poisson_central_tower
#print axioms poisson_central_tower

end LambertDigits.Foundations.Entropy
