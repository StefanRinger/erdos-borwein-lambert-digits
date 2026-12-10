import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupplementEndpoints

/-!
# The actual events in the resonance proof

All arithmetic functions below are attached to the supplied `MStarData`.
The small-prime exponent is `r * residueGamma`, and the signed unit includes
all exceptional factors, including valuation zero.  The core law is never
conditioned on the exclusion of collisions.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.Geometry
open LambertDigits.Resonance.ZeroBlocks

/-- Fixed block parameters and the scale parameters at one integer scale. -/
structure Window where
  L : ℕ
  L₀ : ℕ
  Δ : ℕ
  w : ℕ
  z : ℕ
  S : ℕ
  cut : ℝ

namespace Window

def width (f : Window) (t : ℕ) : ℕ := t * (f.L + f.L₀)

def threshold (f : Window) (c t : ℕ) : ℝ := (((c ^ t : ℕ) : ℝ) ^ f.L)⁻¹ / 4

def M₀ (f : Window) (c t : ℕ) : ℝ := (1 / 4 : ℝ) * ((c ^ t : ℕ) : ℝ) ^ f.L₀

/-- The total actual exponent of `c` at an integer `m`, on regular sites. -/
def exponent {a : ℕ} (f : Window) (d : MStarData a) (r m : ℕ) : ℕ :=
  r * d.residueGamma f.w m + r * d.activeCoreCount f.w f.z m +
    r * d.upperActiveCount f.z m

/-- The paper's unbuffered, supported hit at the actual shifted integer. -/
def hit {a : ℕ} (f : Window) (d : MStarData a) (c r t n j : ℕ) : Prop :=
  d.residueUnit f.w (n + j) ≠ 0 ∧
    LambertDigits.Digits.Foundation.Resonant.trueHit (t * j) (r * d.residueGamma f.w (n + j)) r
      (d.activeCoreCount f.w f.z (n + j)) (d.upperActiveCount f.z (n + j))
      (f.width t) (d.residueHeight c f.w (n + j))

/-- The paper's interval `I_j`, for a fixed small residue `b` and model count `κ`. -/
def coreHit {a : ℕ} (f : Window) (d : MStarData a) (c r t b j κ : ℕ) : Prop :=
  d.residueUnit f.w b ≠ 0 ∧
    LambertDigits.Digits.Foundation.Resonant.bufferedHit (t * j) (r * d.residueGamma f.w b) r κ
      (f.width t) (d.residueHeight c f.w b) f.Δ

/-- The strictly positive buffered gap, with the zero-support convention. -/
def phi {a : ℕ} (f : Window) (d : MStarData a) (c r t b j κ : ℕ) : ℝ :=
  if d.residueUnit f.w b ≠ 0 ∧
      r * d.residueGamma f.w b + r * κ + f.width t +
        d.residueHeight c f.w b + r * f.Δ < t * j then
    1 / (c : ℝ) ^ (t * j - (r * d.residueGamma f.w b + r * κ +
      f.width t + d.residueHeight c f.w b + r * f.Δ))
  else 0

/-- The same arithmetic hit used in the finite Bonferroni comparison. -/
def H {a : ℕ} (f : Window) (d : MStarData a) (c r t n j : ℕ) : Prop :=
  f.coreHit d c r t (n + j) j (d.activeCoreCount f.w f.z (n + j)) ∧
    (d.activeCore f.w f.z (n + j) : ℝ) ≤ f.cut

/-- The same retained arithmetic weight used in the marked tuple tests. -/
def V {a : ℕ} (f : Window) (d : MStarData a) (c r t n j : ℕ) : ℝ :=
  if (d.activeCore f.w f.z (n + j) : ℝ) ≤ f.cut then
    f.phi d c r t (n + j) j (d.activeCoreCount f.w f.z (n + j))
  else 0

def Z {a : ℕ} (f : Window) (d : MStarData a) (c r t n : ℕ) : ℕ :=
  ((Ioc 0 f.S).filter (f.H d c r t n)).card

def W {a : ℕ} (f : Window) (d : MStarData a) (c r t n : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 f.S, f.V d c r t n j

def small {a : ℕ} (f : Window) (d : MStarData a) (c r t n j : ℕ) : Prop :=
  f.exponent d r (n + j) + f.width t + d.residueHeight c f.w (n + j) < t * j

def retained {a : ℕ} (f : Window) (d : MStarData a) (n j : ℕ) : Prop :=
  d.upperActiveCount f.z (n + j) ≤ f.Δ ∧
    (d.activeCore f.w f.z (n + j) : ℝ) ≤ f.cut

/-- The absolute sum of the actual coefficient terms in exception (x4). -/
def smallBadSum {c r : ℕ} (f : Window) (d : MStarData (c ^ r)) (t n : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 f.S, if f.small d c r t n j ∧ ¬f.retained d n j then
    |siteTerm (c ^ t) d.coeff n j| else 0

def x1 {c r : ℕ} (f : Window) (d : MStarData (c ^ r)) (t n : ℕ) : Prop :=
  firstException f.w f.S (c ^ t) d.coeff (f.threshold c t) n

def x2 {a : ℕ} (f : Window) (d : MStarData a) (c r t n : ℕ) : Prop :=
  IsRegular f.w f.S n ∧ ∃ j ∈ Ioc 0 f.S,
    f.hit d c r t n j ∧ f.Δ < d.upperActiveCount f.z (n + j)

def x3 {a : ℕ} (f : Window) (d : MStarData a) (c r t n : ℕ) : Prop :=
  IsRegular f.w f.S n ∧ ∃ j ∈ Ioc 0 f.S,
    f.coreHit d c r t (n + j) j (d.activeCoreCount f.w f.z (n + j)) ∧
      f.cut < (d.activeCore f.w f.z (n + j) : ℝ)

def x4 {c r : ℕ} (f : Window) (d : MStarData (c ^ r)) (t n : ℕ) : Prop :=
  IsRegular f.w f.S n ∧ f.threshold c t ≤ f.smallBadSum d t n

def exceptional {c r : ℕ} (f : Window) (d : MStarData (c ^ r)) (t n : ℕ) : Prop :=
  f.x1 d t n ∨ f.x2 d c r t n ∨ f.x3 d c r t n ∨ f.x4 d t n

/-- The event obtained by the no-hit and weighted-tail argument, before deleting X. -/
def good {a : ℕ} (f : Window) (d : MStarData a) (c r t n : ℕ) : Prop :=
  f.Z d c r t n = 0 ∧ f.W d c r t n < f.M₀ c t

lemma phi_nonneg {a : ℕ} (f : Window) (d : MStarData a) (c r t b j κ : ℕ) :
    0 ≤ f.phi d c r t b j κ := by
  unfold phi
  split_ifs <;> positivity

lemma phi_le_one {a c : ℕ} (f : Window) (d : MStarData a) (hc : 1 ≤ c)
    (r t b j κ : ℕ) : f.phi d c r t b j κ ≤ 1 := by
  unfold phi
  split_ifs
  · simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (one_le_pow₀ (by exact_mod_cast hc : (1 : ℝ) ≤ c))
  · norm_num

lemma V_nonneg {a : ℕ} (f : Window) (d : MStarData a) (c r t n j : ℕ) :
    0 ≤ f.V d c r t n j := by
  unfold V
  split_ifs
  · exact f.phi_nonneg d c r t (n + j) j _
  · rfl

lemma V_le_one {a c : ℕ} (f : Window) (d : MStarData a) (hc : 1 ≤ c)
    (r t n j : ℕ) : f.V d c r t n j ≤ 1 := by
  unfold V
  split_ifs
  · exact f.phi_le_one d hc r t (n + j) j _
  · norm_num

lemma V_pos_not_H {a : ℕ} (f : Window) (d : MStarData a) (c r t n j : ℕ)
    (hV : 0 < f.V d c r t n j) : ¬f.H d c r t n j := by
  unfold V phi at hV
  split_ifs at hV with hcut hphi
  · rintro ⟨⟨hu, hb⟩, _⟩
    unfold LambertDigits.Digits.Foundation.Resonant.bufferedHit at hb
    omega
  all_goals simp at hV

lemma Z_eq_zero_iff {a : ℕ} (f : Window) (d : MStarData a) (c r t n : ℕ) :
    f.Z d c r t n = 0 ↔ ∀ j ∈ Ioc 0 f.S, ¬f.H d c r t n j := by
  simp only [Z, card_eq_zero, filter_eq_empty_iff]

lemma coreHit_of_hit {a : ℕ} (f : Window) (d : MStarData a) (c r t n j : ℕ)
    (h : f.hit d c r t n j) (hF : d.upperActiveCount f.z (n + j) ≤ f.Δ) :
    f.coreHit d c r t (n + j) j (d.activeCoreCount f.w f.z (n + j)) :=
  ⟨h.1, LambertDigits.Digits.Foundation.Resonant.bufferedHit_of_trueHit h.2 hF⟩

lemma no_hit {c r : ℕ} (f : Window) (d : MStarData (c ^ r)) (t n : ℕ)
    (hX : ¬f.exceptional d t n) (hZ : f.Z d c r t n = 0)
    (j : ℕ) (hj : j ∈ Ioc 0 f.S) : ¬f.hit d c r t n j := by
  have hreg : IsRegular f.w f.S n := by
    by_contra h
    exact hX (Or.inl (Or.inl h))
  intro hhit
  have hF : d.upperActiveCount f.z (n + j) ≤ f.Δ := by
    by_contra h
    exact hX (Or.inr (Or.inl ⟨hreg, j, hj, hhit, Nat.lt_of_not_ge h⟩))
  have hbuffer := f.coreHit_of_hit d c r t n j hhit hF
  have hcut : (d.activeCore f.w f.z (n + j) : ℝ) ≤ f.cut := by
    by_contra h
    exact hX (Or.inr (Or.inr (Or.inl ⟨hreg, j, hj, hbuffer, lt_of_not_ge h⟩)))
  exact (f.Z_eq_zero_iff d c r t n).mp hZ j hj ⟨hbuffer, hcut⟩

lemma coreHit_congr_modEq {a : ℕ} (f : Window) (d : MStarData a)
    (c r t b b' j κ : ℕ) (hS : ∀ p ∈ d.S₀, p ≤ f.w)
    (hmod : Nat.ModEq (supportModulus f.w) b b') :
    f.coreHit d c r t b j κ ↔ f.coreHit d c r t b' j κ := by
  unfold coreHit
  rw [d.residueUnit_eq_of_modEq hS hmod, d.residueGamma_eq_of_modEq hmod,
    d.residueHeight_eq_of_modEq hS hmod]

lemma phi_congr_modEq {a : ℕ} (f : Window) (d : MStarData a)
    (c r t b b' j κ : ℕ) (hS : ∀ p ∈ d.S₀, p ≤ f.w)
    (hmod : Nat.ModEq (supportModulus f.w) b b') :
    f.phi d c r t b j κ = f.phi d c r t b' j κ := by
  unfold phi
  rw [d.residueUnit_eq_of_modEq hS hmod, d.residueGamma_eq_of_modEq hmod,
    d.residueHeight_eq_of_modEq hS hmod]

lemma threshold_pos {c : ℕ} (f : Window) (hc : 0 < c) (t : ℕ) :
    0 < f.threshold c t := by
  unfold threshold
  positivity

lemma width_mul_threshold {c : ℕ} (f : Window) (hc : 0 < c) (t : ℕ) :
    (c : ℝ) ^ f.width t * f.threshold c t = f.M₀ c t := by
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold width threshold M₀
  push_cast
  rw [pow_mul, pow_add]
  field_simp
  <;> ring

/-- The supplied decomposition is used at the actual shifted coefficient. -/
lemma siteTerm_eq {c r : ℕ} (f : Window) (d : MStarData (c ^ r))
    (t n j : ℕ) (hj : 0 < j) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (hreg : regularSite f.w (n + j)) :
    siteTerm (c ^ t) d.coeff n j =
      (d.residueUnit f.w (n + j) : ℝ) * (c : ℝ) ^ f.exponent d r (n + j) /
        (c : ℝ) ^ (t * j) := by
  unfold siteTerm
  rw [d.coeff_resonant_real_regular (by omega) hwz hS hreg (Nat.ModEq.refl _)]
  simp only [exponent, Nat.mul_add, Nat.cast_pow, pow_mul]

lemma not_exceptional_regular {c r : ℕ} (f : Window) (d : MStarData (c ^ r))
    (t n : ℕ) (hX : ¬f.exceptional d t n) : IsRegular f.w f.S n := by
  by_contra h
  exact hX (Or.inl (Or.inl h))

lemma not_exceptional_tail {c r : ℕ} (f : Window) (d : MStarData (c ^ r))
    (t n : ℕ) (hX : ¬f.exceptional d t n) :
    absoluteFarTail (c ^ t) d.coeff n f.S < f.threshold c t := by
  by_contra h
  exact hX (Or.inl (Or.inr (le_of_not_gt h)))

lemma not_exceptional_smallBad {c r : ℕ} (f : Window) (d : MStarData (c ^ r))
    (t n : ℕ) (hX : ¬f.exceptional d t n) :
    f.smallBadSum d t n < f.threshold c t := by
  by_contra h
  exact hX (Or.inr (Or.inr (Or.inr
    ⟨f.not_exceptional_regular d t n hX, le_of_not_gt h⟩)))

/-- The integral branch includes zero units, including signed coefficients. -/
def integral {a : ℕ} (f : Window) (d : MStarData a) (r t n j : ℕ) : Prop :=
  d.residueUnit f.w (n + j) = 0 ∨ t * j ≤ f.exponent d r (n + j)

def carry {a : ℕ} (f : Window) (d : MStarData a) (c r t n j : ℕ) : ℤ :=
  d.residueUnit f.w (n + j) * (c : ℤ) ^ (f.exponent d r (n + j) - t * j)

lemma integral_siteTerm {c r : ℕ} (f : Window) (d : MStarData (c ^ r))
    (hc : 0 < c) (t n j : ℕ) (hj : 0 < j) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (hreg : regularSite f.w (n + j))
    (hi : f.integral d r t n j) :
    siteTerm (c ^ t) d.coeff n j = (f.carry d c r t n j : ℝ) := by
  rw [f.siteTerm_eq d t n j hj hwz hS hreg]
  rcases hi with hu | he
  · simp [carry, hu]
  · exact resonant_term_integral c (d.residueUnit f.w (n + j))
      (f.exponent d r (n + j)) (t * j) hc he

lemma small_of_not_integral {a : ℕ} (f : Window) (d : MStarData a)
    (c r t n j : ℕ) (hi : ¬f.integral d r t n j) (hh : ¬f.hit d c r t n j) :
    f.small d c r t n j := by
  have hu : d.residueUnit f.w (n + j) ≠ 0 := fun h => hi (Or.inl h)
  have he : f.exponent d r (n + j) < t * j :=
    Nat.lt_of_not_ge (fun h => hi (Or.inr h))
  have hhit : ¬LambertDigits.Digits.Foundation.Resonant.trueHit (t * j)
      (r * d.residueGamma f.w (n + j)) r (d.activeCoreCount f.w f.z (n + j))
      (d.upperActiveCount f.z (n + j)) (f.width t) (d.residueHeight c f.w (n + j)) :=
    fun h => hh ⟨hu, h⟩
  unfold small exponent at *
  unfold LambertDigits.Digits.Foundation.Resonant.trueHit at hhit
  omega

/-- The actual small coefficient is controlled by the very same retained weight V. -/
lemma small_retained_majorant {c r : ℕ} (f : Window) (d : MStarData (c ^ r))
    (hc : 2 ≤ c) (t n j : ℕ) (hj : 0 < j) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (hreg : regularSite f.w (n + j))
    (hsmall : f.small d c r t n j) (hret : f.retained d n j)
    (hnoH : ¬f.H d c r t n j) :
    (c : ℝ) ^ f.width t * |siteTerm (c ^ t) d.coeff n j| ≤ f.V d c r t n j := by
  rw [f.siteTerm_eq d t n j hj hwz hS hreg]
  by_cases hu : d.residueUnit f.w (n + j) = 0
  · simpa only [hu, Int.cast_zero, zero_mul, zero_div, abs_zero, mul_zero]
      using f.V_nonneg d c r t n j
  have hnobuffer : ¬LambertDigits.Digits.Foundation.Resonant.bufferedHit (t * j)
      (r * d.residueGamma f.w (n + j)) r (d.activeCoreCount f.w f.z (n + j))
      (f.width t) (d.residueHeight c f.w (n + j)) f.Δ :=
    fun hb => hnoH ⟨⟨hu, hb⟩, hret.2⟩
  have hgap : r * d.residueGamma f.w (n + j) +
      r * d.activeCoreCount f.w f.z (n + j) + f.width t +
      d.residueHeight c f.w (n + j) + r * f.Δ < t * j := by
    unfold small exponent at hsmall
    unfold LambertDigits.Digits.Foundation.Resonant.bufferedHit at hnobuffer
    omega
  unfold V phi
  rw [if_pos hret.2, if_pos ⟨hu, hgap⟩]
  have hbound := resonant_small_tail_majorant
    (c := (c : ℝ)) (u := (d.residueUnit f.w (n + j) : ℝ))
    (J := t * j) (E := r * d.residueGamma f.w (n + j)) (r := r)
    (K := d.activeCoreCount f.w f.z (n + j)) (F := d.upperActiveCount f.z (n + j))
    (width := f.width t) (h := d.residueHeight c f.w (n + j)) (Δ := f.Δ)
    (by exact_mod_cast (show 1 ≤ c by omega))
    (d.residueHeight_abs_bound hc f.w (n + j)) hsmall hret.1
  simpa only [exponent, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbound

/-- `lem:zero:det` for the actual signed MStar series and the actual Z/W/X.
No arithmetic probability or asymptotic estimate is assumed here. -/
theorem deterministic {c r : ℕ} (f : Window) (d : MStarData (c ^ r))
    (hc : 2 ≤ c) (t n : ℕ) (ht : 1 ≤ t) (hwz : f.w ≤ f.z)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (hX : ¬f.exceptional d t n)
    (hgood : f.good d c r t n) :
    zeroEvent (c ^ t) (seriesValue (c ^ t) d.coeff) f.L n ∧
      ((∀ m : ℕ, 0 < m → 0 ≤ d.coeff m) →
        oneSidedEvent (c ^ t) (seriesValue (c ^ t) d.coeff) f.L n) := by
  have hB : 2 ≤ c ^ t := hc.trans (Nat.le_pow (by omega))
  have hc0 : 0 < c := by omega
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  have hg : IsMStar (c ^ r) d.coeff := ⟨d, fun _ _ => rfl⟩
  have hs := summable_seriesTerms hB hg
  have hreg := f.not_exceptional_regular d t n hX
  let Ji : Finset ℕ := (range f.S).filter (fun q => f.integral d r t n (q + 1))
  let Jg : Finset ℕ := (range f.S).filter (fun q =>
    ¬f.integral d r t n (q + 1) ∧ f.retained d n (q + 1))
  let Jb : Finset ℕ := (range f.S).filter (fun q =>
    ¬f.integral d r t n (q + 1) ∧ ¬f.retained d n (q + 1))
  have hmem (q : ℕ) (hq : q ∈ range f.S) : q + 1 ∈ Ioc 0 f.S := by
    simp only [mem_range] at hq
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have hsmall (q : ℕ) (hq : q ∈ range f.S) (hi : ¬f.integral d r t n (q + 1)) :
      f.small d c r t n (q + 1) :=
    f.small_of_not_integral d c r t n (q + 1) hi
      (f.no_hit d t n hX hgood.1 (q + 1) (hmem q hq))
  have hpart : range f.S = Ji ∪ Jg ∪ Jb := by
    ext q
    simp only [Ji, Jg, Jb, mem_union, mem_filter]
    tauto
  have hd1 : Disjoint Ji Jg := by
    apply disjoint_left.mpr
    intro q hqi hqg
    exact (mem_filter.mp hqg).2.1 (mem_filter.mp hqi).2
  have hd2 : Disjoint (Ji ∪ Jg) Jb := by
    apply disjoint_left.mpr
    intro q hq hqb
    rcases mem_union.mp hq with hqi | hqg
    · exact (mem_filter.mp hqb).2.1 (mem_filter.mp hqi).2
    · exact (mem_filter.mp hqb).2.2 (mem_filter.mp hqg).2.2
  have hint : ∀ q ∈ Ji, siteTerm (c ^ t) d.coeff n (q + 1) =
      (f.carry d c r t n (q + 1) : ℝ) := by
    intro q hq
    exact f.integral_siteTerm d hc0 t n (q + 1) (by omega) hwz hS
      (hreg _ (hmem q (mem_filter.mp hq).1)) (mem_filter.mp hq).2
  have hscaled : (c : ℝ) ^ f.width t *
      (∑ q ∈ Jg, |siteTerm (c ^ t) d.coeff n (q + 1)|) ≤ f.W d c r t n := by
    rw [show (∑ q ∈ Jg, |siteTerm (c ^ t) d.coeff n (q + 1)|) =
      ∑ q ∈ range f.S, if ¬f.integral d r t n (q + 1) ∧ f.retained d n (q + 1)
        then |siteTerm (c ^ t) d.coeff n (q + 1)| else 0 by
          exact sum_filter _ _]
    rw [mul_sum, W, LambertDigits.Digits.Foundation.Resonant.sum_Ioc_zero_eq_range_add_one]
    apply sum_le_sum
    intro q hq
    by_cases hcond : ¬f.integral d r t n (q + 1) ∧ f.retained d n (q + 1)
    · rw [if_pos hcond]
      exact f.small_retained_majorant d hc t n (q + 1) (by omega) hwz hS
        (hreg _ (hmem q hq)) (hsmall q hq hcond.1) hcond.2
        ((f.Z_eq_zero_iff d c r t n).mp hgood.1 _ (hmem q hq))
    · rw [if_neg hcond, mul_zero]
      exact f.V_nonneg d c r t n (q + 1)
  have hgsmall : (∑ q ∈ Jg, |siteTerm (c ^ t) d.coeff n (q + 1)|) <
      f.threshold c t := by
    apply (mul_lt_mul_iff_right₀ (pow_pos hcR (f.width t))).mp
    calc
      _ ≤ f.W d c r t n := hscaled
      _ < f.M₀ c t := hgood.2
      _ = _ := (f.width_mul_threshold hc0 t).symm
  have hbadle : (∑ q ∈ Jb, |siteTerm (c ^ t) d.coeff n (q + 1)|) ≤
      f.smallBadSum d t n := by
    change (∑ q ∈ (range f.S).filter _, _) ≤ _
    rw [sum_filter, smallBadSum, LambertDigits.Digits.Foundation.Resonant.sum_Ioc_zero_eq_range_add_one]
    apply sum_le_sum
    intro q hq
    by_cases hcond : ¬f.integral d r t n (q + 1) ∧ ¬f.retained d n (q + 1)
    · rw [if_pos hcond, if_pos ⟨hsmall q hq hcond.1, hcond.2⟩]
    · rw [if_neg hcond]
      split_ifs <;> positivity
  have hbsmall := hbadle.trans_lt (f.not_exceptional_smallBad d t n hX)
  have htail : |∑' q : ℕ, siteTerm (c ^ t) d.coeff n (q + f.S + 1)| <
      f.threshold c t := by
    rw [← signedFarTail_eq_actual]
    exact (abs_signedFarTail_le hB hg n f.S).trans_lt
      (f.not_exceptional_tail d t n hX)
  constructor
  · exact zero_event_of_finite_partition hB hs n f.L f.S Ji Jg Jb
      (fun q => f.carry d c r t n (q + 1)) hpart hd1 hd2 hint hgsmall hbsmall htail
  · intro hnonneg
    exact one_sided_event_of_finite_partition hB hs hnonneg n f.L f.S Ji Jg Jb
      (fun q => f.carry d c r t n (q + 1)) hpart hd1 hd2 hint hgsmall hbsmall htail

#print axioms deterministic
#print axioms small_retained_majorant
#print axioms V_pos_not_H

end Window
end LambertDigits.Resonance.Geometry
