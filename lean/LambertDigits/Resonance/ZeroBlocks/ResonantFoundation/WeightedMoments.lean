import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.MarkedPatterns
import Mathlib.Algebra.BigOperators.Fin

/-!
# Actual weighted hit moments from exact-core pattern counts

The weights may depend on both the shift and its exact prime core.  The proof
uses literal marked points `(j,d)`.  Conflicting marks at one shift define the
empty event; compatible marks are exactly one raw arithmetic pattern.

The finite tuple polynomial is bounded by an explicit insertion recurrence.
No weighted moment, independence assertion, or desired Touchard bound is an
input.  The additive per-pattern error is retained throughout the expansion.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

section FiniteWeighted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def tupleSupport {q : ℕ} (f : Fin q → ι) : Finset ι := univ.image f

noncomputable def tupleWeight (β : ι → ℝ) {q : ℕ} (f : Fin q → ι) : ℝ :=
  ∏ k, β (f k)

noncomputable def tupleModel (β a : ι → ℝ) {q : ℕ} (f : Fin q → ι) : ℝ :=
  tupleWeight β f * ∏ i ∈ tupleSupport f, a i

noncomputable def weightedTupleMoment (β a : ι → ℝ) (q : ℕ) : ℝ :=
  ∑ f : Fin q → ι, tupleModel β a f

omit [Fintype ι] in
theorem tupleSupport_card_le {q : ℕ} (f : Fin q → ι) :
    (tupleSupport f).card ≤ q := by
  simpa [tupleSupport] using card_image_le (s := (univ : Finset (Fin q))) (f := f)

omit [Fintype ι] in
theorem tupleSupport_cons {q : ℕ} (i : ι) (f : Fin q → ι) :
    tupleSupport (Fin.cons i f) = insert i (tupleSupport f) := by
  ext j
  simp [tupleSupport, Fin.exists_fin_succ, eq_comm]

omit [Fintype ι] in
theorem tupleSupport_forall_iff {q : ℕ} (f : Fin q → ι) (p : ι → Prop) :
    (∀ i ∈ tupleSupport f, p i) ↔ ∀ k, p (f k) := by
  simp [tupleSupport]

def tupleConsEquiv (q : ℕ) : (ι × (Fin q → ι)) ≃ (Fin (q + 1) → ι) where
  toFun x := Fin.cons x.1 x.2
  invFun f := (f 0, Fin.tail f)
  left_inv x := by simp
  right_inv f := Fin.cons_self_tail f

omit [Fintype ι] in
theorem tupleModel_cons (β a : ι → ℝ) {q : ℕ} (i : ι) (f : Fin q → ι) :
    tupleModel β a (Fin.cons i f) = tupleModel β a f *
      (if i ∈ tupleSupport f then β i else β i * a i) := by
  unfold tupleModel tupleWeight
  rw [Fin.prod_univ_succ, tupleSupport_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases hi : i ∈ tupleSupport f
  · rw [if_pos hi, insert_eq_of_mem hi]
    ring
  · rw [if_neg hi, prod_insert hi]
    ring

omit [Fintype ι] [DecidableEq ι] in
theorem tupleWeight_nonneg (β : ι → ℝ) (hβ : ∀ i, 0 ≤ β i)
    {q : ℕ} (f : Fin q → ι) : 0 ≤ tupleWeight β f :=
  prod_nonneg fun k _ => hβ (f k)

omit [Fintype ι] in
theorem tupleModel_nonneg (β a : ι → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (ha : ∀ i, 0 ≤ a i) {q : ℕ} (f : Fin q → ι) : 0 ≤ tupleModel β a f :=
  mul_nonneg (tupleWeight_nonneg β hβ f) (prod_nonneg fun i _ => ha i)

theorem tuple_extension_sum_le (β a : ι → ℝ)
    (hβ0 : ∀ i, 0 ≤ β i) (hβ1 : ∀ i, β i ≤ 1) (ha : ∀ i, 0 ≤ a i)
    {q : ℕ} (f : Fin q → ι) :
    (∑ i, if i ∈ tupleSupport f then β i else β i * a i) ≤
      (q : ℝ) + ∑ i, β i * a i := by
  have hpoint (i : ι) :
      (if i ∈ tupleSupport f then β i else β i * a i) ≤
        (if i ∈ tupleSupport f then (1 : ℝ) else 0) + β i * a i := by
    split_ifs with hi
    · exact (hβ1 i).trans (le_add_of_nonneg_right (mul_nonneg (hβ0 i) (ha i)))
    · simp
  have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hpoint i)
  have hcard : ((tupleSupport f).card : ℝ) ≤ q := by
    exact_mod_cast tupleSupport_card_le f
  have hind : (∑ i, if i ∈ tupleSupport f then (1 : ℝ) else 0) =
      (tupleSupport f).card := by simp
  rw [sum_add_distrib, hind] at hs
  exact hs.trans (add_le_add hcard le_rfl)

theorem weightedTupleMoment_succ_le (β a : ι → ℝ)
    (hβ0 : ∀ i, 0 ≤ β i) (hβ1 : ∀ i, β i ≤ 1) (ha : ∀ i, 0 ≤ a i)
    (q : ℕ) :
    weightedTupleMoment β a (q + 1) ≤
      ((q : ℝ) + ∑ i, β i * a i) * weightedTupleMoment β a q := by
  unfold weightedTupleMoment
  rw [← (tupleConsEquiv (ι := ι) q).sum_comp (tupleModel β a)]
  simp only [tupleConsEquiv, Fintype.sum_prod_type]
  rw [sum_comm]
  change (∑ f : Fin q → ι, ∑ i, tupleModel β a (Fin.cons i f)) ≤ _
  calc
    _ = ∑ f : Fin q → ι, tupleModel β a f *
        (∑ i, if i ∈ tupleSupport f then β i else β i * a i) := by
      simp only [tupleModel_cons, mul_sum]
    _ ≤ ∑ f : Fin q → ι,
        tupleModel β a f * ((q : ℝ) + ∑ i, β i * a i) := by
      exact sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
        (tuple_extension_sum_le β a hβ0 hβ1 ha f) (tupleModel_nonneg β a hβ0 ha f)
    _ = _ := by rw [← sum_mul]; ring

theorem weightedTupleMoment_zero (β a : ι → ℝ) :
    weightedTupleMoment β a 0 = 1 := by
  simp [weightedTupleMoment, tupleModel, tupleWeight, tupleSupport]

theorem weightedTupleMoment_le_pow (β a : ι → ℝ)
    (hβ0 : ∀ i, 0 ≤ β i) (hβ1 : ∀ i, β i ≤ 1) (ha : ∀ i, 0 ≤ a i)
    (q : ℕ) :
    weightedTupleMoment β a q ≤ ((∑ i, β i * a i) + q) ^ q := by
  have hΛ : 0 ≤ ∑ i, β i * a i := sum_nonneg fun i _ => mul_nonneg (hβ0 i) (ha i)
  induction q with
  | zero => simp [weightedTupleMoment_zero]
  | succ q ih =>
      calc
        _ ≤ ((q : ℝ) + ∑ i, β i * a i) * weightedTupleMoment β a q :=
          weightedTupleMoment_succ_le β a hβ0 hβ1 ha q
        _ ≤ ((q : ℝ) + ∑ i, β i * a i) *
            ((∑ i, β i * a i) + q) ^ q :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((∑ i, β i * a i) + q) ^ (q + 1) := by rw [pow_succ]; ring
        _ ≤ ((∑ i, β i * a i) + (q + 1 : ℕ)) ^ (q + 1) := by
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast (show (∑ i, β i * a i) + (q : ℝ) ≤
            (∑ i, β i * a i) + ((q : ℝ) + 1) by linarith)

noncomputable def finiteJointMass {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
    (p : Ω → ι → Prop) (u : Finset ι) : ℝ :=
  ∑ n ∈ s, w n * if ∀ i ∈ u, p n i then 1 else 0

theorem weighted_event_moment_expansion {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
    (p : Ω → ι → Prop) (β : ι → ℝ) (q : ℕ) :
    (∑ n ∈ s, w n * (∑ i, β i * if p n i then 1 else 0) ^ q) =
      ∑ f : Fin q → ι, tupleWeight β f * finiteJointMass s w p (tupleSupport f) := by
  simp_rw [Fintype.sum_pow, prod_mul_distrib, prod_boole, mem_univ,
    forall_true_left, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  unfold tupleWeight finiteJointMass
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [if_congr (tupleSupport_forall_iff f (p n)) rfl rfl]
  ring

theorem weighted_event_moment_le {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
    (p : Ω → ι → Prop) (β a : ι → ℝ) (q : ℕ) (C R : ℝ)
    (hC : 0 ≤ C) (hβ0 : ∀ i, 0 ≤ β i) (hβ1 : ∀ i, β i ≤ 1)
    (ha : ∀ i, 0 ≤ a i)
    (hraw : ∀ u : Finset ι, u.card ≤ q →
      finiteJointMass s w p u ≤ C * (∏ i ∈ u, a i) + R) :
    (∑ n ∈ s, w n * (∑ i, β i * if p n i then 1 else 0) ^ q) ≤
      C * ((∑ i, β i * a i) + q) ^ q + R * (∑ i, β i) ^ q := by
  rw [weighted_event_moment_expansion]
  calc
    _ ≤ ∑ f : Fin q → ι, tupleWeight β f *
        (C * (∏ i ∈ tupleSupport f, a i) + R) := by
      exact sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
        (hraw (tupleSupport f) (tupleSupport_card_le f)) (tupleWeight_nonneg β hβ0 f)
    _ = C * weightedTupleMoment β a q + R * (∑ i, β i) ^ q := by
      rw [Fintype.sum_pow]
      unfold weightedTupleMoment tupleModel tupleWeight
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro f hf <;> ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (weightedTupleMoment_le_pow β a hβ0 hβ1 ha q) hC) le_rfl

end FiniteWeighted

namespace ArithmeticSieveData

/-- A literal mark consists of a shift and one member of its fixed core family. -/
abbrev CoreMark (D : ArithmeticSieveData) := Σ j : D.shifts, D.family j

def coreMarkShift {D : ArithmeticSieveData} (m : D.CoreMark) : ℕ := m.1

def coreMarkCore {D : ArithmeticSieveData} (m : D.CoreMark) : Finset ℕ := m.2

theorem coreMark_ext {D : ArithmeticSieveData} (m m' : D.CoreMark)
    (hj : coreMarkShift m = coreMarkShift m')
    (hd : coreMarkCore m = coreMarkCore m') : m = m' := by
  rcases m with ⟨⟨j, hjmem⟩, ⟨d, hdmem⟩⟩
  rcases m' with ⟨⟨j', hj'mem⟩, ⟨d', hd'mem⟩⟩
  dsimp only [coreMarkShift, coreMarkCore] at hj hd
  subst j'
  subst d'
  rfl

theorem coreMark_sum (D : ArithmeticSieveData) (f : ℕ → Finset ℕ → ℝ) :
    (∑ m : D.CoreMark, f (coreMarkShift m) (coreMarkCore m)) =
      ∑ j ∈ D.shifts, ∑ d ∈ D.family j, f j d := by
  rw [Fintype.sum_sigma]
  simp only [coreMarkShift, coreMarkCore, sum_coe_sort]
  exact sum_coe_sort D.shifts (fun j => ∑ d ∈ D.family j, f j d)

noncomputable def coreMarkShiftEquiv (D : ArithmeticSieveData) (u : Finset D.CoreMark)
    (hinj : Set.InjOn coreMarkShift (↑u : Set D.CoreMark)) :
    u ≃ u.image coreMarkShift :=
  Equiv.ofBijective
    (fun m : u => (⟨coreMarkShift m.val, mem_image.mpr ⟨m.val, m.property, rfl⟩⟩ :
      u.image coreMarkShift))
    ⟨fun m m' h => Subtype.ext (hinj m.property m'.property
        (congrArg (fun j : u.image coreMarkShift => (j : ℕ)) h)),
      fun j => by
        rcases mem_image.mp j.property with ⟨m, hm, hj⟩
        exact ⟨⟨m, hm⟩, Subtype.ext hj⟩⟩

theorem coreMarkShiftEquiv_symm_shift (D : ArithmeticSieveData) (u : Finset D.CoreMark)
    (hinj : Set.InjOn coreMarkShift (↑u : Set D.CoreMark))
    (j : u.image coreMarkShift) :
    coreMarkShift ((D.coreMarkShiftEquiv u hinj).symm j).val = j := by
  exact congrArg Subtype.val ((D.coreMarkShiftEquiv u hinj).apply_symm_apply j)

noncomputable def markedPattern (D : ArithmeticSieveData) (u : Finset D.CoreMark)
    (hinj : Set.InjOn coreMarkShift (↑u : Set D.CoreMark))
    (j : u.image coreMarkShift) : Finset ℕ :=
  coreMarkCore ((D.coreMarkShiftEquiv u hinj).symm j).val

theorem markedPattern_mem (D : ArithmeticSieveData) (u : Finset D.CoreMark)
    (hinj : Set.InjOn coreMarkShift (↑u : Set D.CoreMark)) :
    D.markedPattern u hinj ∈
      Fintype.piFinset (fun j : u.image coreMarkShift => D.family j) := by
  apply Fintype.mem_piFinset.mpr
  intro j
  have hm := ((D.coreMarkShiftEquiv u hinj).symm j).val.2.property
  change coreMarkCore ((D.coreMarkShiftEquiv u hinj).symm j).val ∈
    D.family (coreMarkShift ((D.coreMarkShiftEquiv u hinj).symm j).val) at hm
  rw [D.coreMarkShiftEquiv_symm_shift u hinj j] at hm
  exact hm

theorem markedPattern_iff (D : ArithmeticSieveData) (u : Finset D.CoreMark)
    (hinj : Set.InjOn coreMarkShift (↑u : Set D.CoreMark)) (n : ℕ) :
    (∀ m ∈ u, D.core n (coreMarkShift m) = some (coreMarkCore m)) ↔
      ∀ j : u.image coreMarkShift, D.core n j = some (D.markedPattern u hinj j) := by
  constructor
  · intro h j
    have hm := h ((D.coreMarkShiftEquiv u hinj).symm j).val
      ((D.coreMarkShiftEquiv u hinj).symm j).property
    rw [D.coreMarkShiftEquiv_symm_shift u hinj j] at hm
    exact hm
  · intro h m hm
    have hj := h ((D.coreMarkShiftEquiv u hinj) ⟨m, hm⟩)
    dsimp only [markedPattern] at hj
    rw [Equiv.symm_apply_apply] at hj
    exact hj

theorem markedPattern_model (D : ArithmeticSieveData) (u : Finset D.CoreMark)
    (hinj : Set.InjOn coreMarkShift (↑u : Set D.CoreMark)) :
    (∏ j : u.image coreMarkShift, coreWeight D.primes (D.markedPattern u hinj j)) =
      ∏ m ∈ u, coreWeight D.primes (coreMarkCore m) := by
  have h := Fintype.prod_equiv (D.coreMarkShiftEquiv u hinj)
    (fun m : u => coreWeight D.primes (coreMarkCore m.val))
    (fun j : u.image coreMarkShift => coreWeight D.primes (D.markedPattern u hinj j))
    (by intro m; simp [markedPattern])
  exact h.symm.trans (prod_coe_sort u (fun m => coreWeight D.primes (coreMarkCore m)))

theorem marked_pattern_upper_all (D : ArithmeticSieveData) (q : ℕ) (ε R : ℝ)
    (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hraw : ∀ r ≤ q, D.RawExactPatternEstimate r ε R)
    (u : Finset ℕ) (hu : u ⊆ D.shifts) (hcard : u.card ≤ q)
    (d : u → Finset ℕ) (hd : d ∈ Fintype.piFinset (fun j : u => D.family j)) :
    patternMass D.sample D.weight (fun n (j : u) => D.core n j) d ≤
      (1 + ε) * (∏ j : u, coreWeight D.primes (d j)) + R := by
  by_cases hg : DisjointPattern u d
  · have hr := (abs_le.mp (hraw u.card hcard u (mem_powersetCard.mpr ⟨hu, rfl⟩)
      d hd hg)).2
    linarith
  · have hz := patternMass_eq_zero_of_unsupported D.sample D.weight
      (fun n (j : u) => D.core n j) (DisjointPattern u) d
      (fun n _ he => D.actual_pattern_disjoint hu d n he) hg
    rw [hz]
    have hp : 0 ≤ ∏ j : u, coreWeight D.primes (d j) :=
      prod_nonneg fun j _ => D.coreWeight_nonneg (d j)
    positivity

/-- Mutually inconsistent marks have mass zero.  Every consistent marked event
is one of the literal exact-core patterns in the raw sieve hypothesis. -/
theorem markedJointMass_upper (D : ArithmeticSieveData) (q : ℕ) (ε R : ℝ)
    (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hraw : ∀ r ≤ q, D.RawExactPatternEstimate r ε R)
    (u : Finset D.CoreMark) (hcard : u.card ≤ q) :
    finiteJointMass D.sample D.weight
      (fun n m => D.core n (coreMarkShift m) = some (coreMarkCore m)) u ≤
        (1 + ε) * (∏ m ∈ u, coreWeight D.primes (coreMarkCore m)) + R := by
  by_cases hinj : Set.InjOn coreMarkShift (↑u : Set D.CoreMark)
  · have hu : u.image coreMarkShift ⊆ D.shifts := by
      intro j hj
      rcases mem_image.mp hj with ⟨m, hm, rfl⟩
      exact m.1.property
    have hjoint : finiteJointMass D.sample D.weight
        (fun n m => D.core n (coreMarkShift m) = some (coreMarkCore m)) u =
        patternMass D.sample D.weight
          (fun n (j : u.image coreMarkShift) => D.core n j) (D.markedPattern u hinj) := by
      unfold finiteJointMass patternMass
      apply sum_congr rfl
      intro n hn
      dsimp only
      by_cases hp : ∀ m ∈ u, D.core n (coreMarkShift m) = some (coreMarkCore m)
      · have hp' := (D.markedPattern_iff u hinj n).mp hp
        simp only [if_pos hp, if_pos hp']
      · have hp' := mt (D.markedPattern_iff u hinj n).mpr hp
        simp only [if_neg hp, if_neg hp']
    rw [hjoint]
    have hr := D.marked_pattern_upper_all q ε R hε hR hraw
      (u.image coreMarkShift) hu ((card_image_le).trans hcard)
      (D.markedPattern u hinj) (D.markedPattern_mem u hinj)
    rw [D.markedPattern_model u hinj] at hr
    exact hr
  · have hempty (n : ℕ) :
        ¬∀ m ∈ u, D.core n (coreMarkShift m) = some (coreMarkCore m) := by
      intro hall
      apply hinj
      intro m hm m' hm' hj
      apply coreMark_ext m m' hj
      have he := hall m hm
      rw [hj] at he
      exact Option.some.inj (he.symm.trans (hall m' hm'))
    have hz : finiteJointMass D.sample D.weight
        (fun n m => D.core n (coreMarkShift m) = some (coreMarkCore m)) u = 0 := by
      simp [finiteJointMass, hempty]
    rw [hz]
    have hp : 0 ≤ ∏ m ∈ u, coreWeight D.primes (coreMarkCore m) :=
      prod_nonneg fun m _ => D.coreWeight_nonneg (coreMarkCore m)
    positivity

noncomputable def exactCoreIndicator (D : ArithmeticSieveData) (n j : ℕ)
    (d : Finset ℕ) : ℝ :=
  @ite ℝ (D.core n j = some d) (Classical.propDecidable _) 1 0

theorem exactCoreIndicator_eq (D : ArithmeticSieveData) (n j : ℕ) (d : Finset ℕ) :
    D.exactCoreIndicator n j d = (if D.core n j = some d then (1 : ℝ) else 0) := by
  by_cases h : D.core n j = some d <;> simp [exactCoreIndicator, h]

noncomputable def weightedHitValue (D : ArithmeticSieveData)
    (β : ℕ → Finset ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ D.shifts, ∑ d ∈ D.family j, β j d * D.exactCoreIndicator n j d

theorem weightedHitValue_eq (D : ArithmeticSieveData)
    (β : ℕ → Finset ℕ → ℝ) (n : ℕ) :
    D.weightedHitValue β n =
      ∑ j ∈ D.shifts, ∑ d ∈ D.family j, β j d * if D.core n j = some d then 1 else 0 := by
  simp only [weightedHitValue, exactCoreIndicator_eq]

noncomputable def weightedIntensity (D : ArithmeticSieveData)
    (β : ℕ → Finset ℕ → ℝ) : ℝ :=
  ∑ j ∈ D.shifts, ∑ d ∈ D.family j, β j d * coreWeight D.primes d

noncomputable def totalMarkWeight (D : ArithmeticSieveData)
    (β : ℕ → Finset ℕ → ℝ) : ℝ :=
  ∑ j ∈ D.shifts, ∑ d ∈ D.family j, β j d

theorem weighted_moment_from_raw (D : ArithmeticSieveData)
    (β : ℕ → Finset ℕ → ℝ) (q : ℕ) (ε R : ℝ)
    (hβ : ∀ j ∈ D.shifts, ∀ d ∈ D.family j, 0 ≤ β j d ∧ β j d ≤ 1)
    (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hraw : ∀ r ≤ q, D.RawExactPatternEstimate r ε R) :
    (∑ n ∈ D.sample, D.weight n * D.weightedHitValue β n ^ q) ≤
      (1 + ε) * (D.weightedIntensity β + q) ^ q + R * D.totalMarkWeight β ^ q := by
  have h := weighted_event_moment_le D.sample D.weight
    (fun n (m : D.CoreMark) => D.core n (coreMarkShift m) = some (coreMarkCore m))
    (fun m : D.CoreMark => β (coreMarkShift m) (coreMarkCore m))
    (fun m : D.CoreMark => coreWeight D.primes (coreMarkCore m)) q (1 + ε) R
    (by positivity)
    (fun m => (hβ m.1 m.1.property m.2 m.2.property).1)
    (fun m => (hβ m.1 m.1.property m.2 m.2.property).2)
    (fun m => D.coreWeight_nonneg (coreMarkCore m))
    (fun u hu => D.markedJointMass_upper q ε R hε hR hraw u hu)
  have hv (n : ℕ) :
      (∑ m : D.CoreMark, β (coreMarkShift m) (coreMarkCore m) *
        D.exactCoreIndicator n (coreMarkShift m) (coreMarkCore m)) =
        D.weightedHitValue β n :=
    D.coreMark_sum (fun j d => β j d * D.exactCoreIndicator n j d)
  have hΛ :
      (∑ m : D.CoreMark, β (coreMarkShift m) (coreMarkCore m) *
        coreWeight D.primes (coreMarkCore m)) = D.weightedIntensity β :=
    D.coreMark_sum (fun j d => β j d * coreWeight D.primes d)
  have hβsum : (∑ m : D.CoreMark, β (coreMarkShift m) (coreMarkCore m)) =
      D.totalMarkWeight β := D.coreMark_sum β
  change (∑ n ∈ D.sample, D.weight n *
    (∑ m : D.CoreMark, β (coreMarkShift m) (coreMarkCore m) *
      D.exactCoreIndicator n (coreMarkShift m) (coreMarkCore m)) ^ q) ≤ _ at h
  simpa only [hv, hΛ, hβsum] using h

theorem weighted_moment_from_raw_family_bound (D : ArithmeticSieveData)
    (β : ℕ → Finset ℕ → ℝ) (q Dcut : ℕ) (ε R : ℝ)
    (hβ : ∀ j ∈ D.shifts, ∀ d ∈ D.family j, 0 ≤ β j d ∧ β j d ≤ 1)
    (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hraw : ∀ r ≤ q, D.RawExactPatternEstimate r ε R)
    (hfamily : ∀ j ∈ D.shifts, (D.family j).card ≤ Dcut) :
    (∑ n ∈ D.sample, D.weight n * D.weightedHitValue β n ^ q) ≤
      (1 + ε) * (D.weightedIntensity β + q) ^ q +
        ((D.shifts.card : ℝ) * Dcut) ^ q * R := by
  have hmass0 : 0 ≤ D.totalMarkWeight β := by
    exact sum_nonneg fun j hj => sum_nonneg fun d hd => (hβ j hj d hd).1
  have hmass : D.totalMarkWeight β ≤ (D.shifts.card : ℝ) * Dcut := by
    unfold totalMarkWeight
    calc
      _ ≤ ∑ j ∈ D.shifts, (Dcut : ℝ) := by
        apply sum_le_sum
        intro j hj
        calc
          _ ≤ ∑ d ∈ D.family j, (1 : ℝ) :=
            sum_le_sum fun d hd => (hβ j hj d hd).2
          _ = ((D.family j).card : ℝ) := by simp
          _ ≤ Dcut := by exact_mod_cast hfamily j hj
      _ = _ := by simp
  have hpow := pow_le_pow_left₀ hmass0 hmass q
  have h := D.weighted_moment_from_raw β q ε R hβ hε hR hraw
  calc
    _ ≤ (1 + ε) * (D.weightedIntensity β + q) ^ q + R * D.totalMarkWeight β ^ q := h
    _ ≤ (1 + ε) * (D.weightedIntensity β + q) ^ q +
        R * ((D.shifts.card : ℝ) * Dcut) ^ q :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hR)
    _ = _ := by ring

end ArithmeticSieveData

end LambertDigits.Digits.Foundation.Resonant
