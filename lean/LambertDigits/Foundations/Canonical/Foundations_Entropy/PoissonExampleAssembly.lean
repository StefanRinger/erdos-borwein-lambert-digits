

import Mathlib.Analysis.SpecialFunctions.Log.Base
import LambertDigits.Foundations.Canonical.Foundations_Entropy.EntropyCountable
import LambertDigits.Foundations.Canonical.Foundations_Entropy.PoissonCentral
import LambertDigits.Foundations.Entropy.FrameworkData

section PoissonExample_000

/-!
# Explicit binary pivot geometry of the worked example

The theorems use checkable numerical hypotheses on k, L₀, and H₀.
No asymptotic parameter estimate is hidden among the inputs.
In their list order, the natural-number positions are pairwise more than
k apart. The range width of a central count is R = 2ν√μ; translation by
its least value does not change this width.
-/

noncomputable section
open Real LambertDigits.Digits.Foundation.Pivot
open scoped Classical

namespace LambertDigits.Foundations.Entropy

set_option backward.isDefEq.respectTransparency false

def binaryWeight (j : ℕ) : ℝ := 1 / (2 : ℝ) ^ j

theorem binary_weight_pos (j : ℕ) : 0 < binaryWeight j := by
  unfold binaryWeight
  positivity

theorem binary_weight_antitone {i j : ℕ} (hij : i ≤ j) :
    binaryWeight j ≤ binaryWeight i :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

theorem binary_weight_add (i j : ℕ) :
    binaryWeight (i + j) = binaryWeight i * binaryWeight j := by
  simp only [binaryWeight, pow_add, one_div_mul_one_div]

theorem binary_weight_succ (j : ℕ) :
    binaryWeight (j + 1) = binaryWeight j / 2 := by
  rw [binary_weight_add]
  norm_num [binaryWeight, div_eq_mul_inv]

def binaryRange (R : ℝ) (js : List ℕ) : ℝ :=
  (js.map (fun j => R * binaryWeight j)).sum

/-- A finite strictly increasing list of positions contributes at most the
full geometric series starting at its lower position bound. -/
theorem binary_range_le {R : ℝ} (hR : 0 ≤ R) (js : List ℕ) {H : ℕ}
    (hsort : js.Pairwise (fun i j => i < j)) (hmin : ∀ j ∈ js, H ≤ j) :
    binaryRange R js ≤ 2 * R * binaryWeight H := by
  induction js generalizing H with
  | nil =>
      simp only [binaryRange, List.map_nil, List.sum_nil]
      exact mul_nonneg (mul_nonneg (by norm_num) hR) (binary_weight_pos H).le
  | cons j js ih =>
      obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hsort
      have htailmin : ∀ t ∈ js, j + 1 ≤ t := by
        intro t ht
        have h := hfirst t ht
        omega
      have htailbound := ih htail htailmin
      have hhead := binary_weight_antitone (hmin j (by simp))
      have hhalf : 2 * R * binaryWeight (j + 1) = R * binaryWeight j := by
        rw [binary_weight_succ]
        ring
      change R * binaryWeight j + binaryRange R js ≤ _
      calc
        _ ≤ R * binaryWeight j + 2 * R * binaryWeight (j + 1) :=
          add_le_add (le_refl _) htailbound
        _ = 2 * R * binaryWeight j := by rw [hhalf]; ring
        _ ≤ 2 * R * binaryWeight H :=
          mul_le_mul_of_nonneg_left hhead (mul_nonneg (by norm_num) hR)

def binaryPoissonSummand {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (j : ℕ) :
    FiniteSummand :=
  poissonCentralSummand hμ hν (binaryWeight j) (binary_weight_pos j)

def binaryPoissonList {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (js : List ℕ) :
    List FiniteSummand := js.map (binaryPoissonSummand hμ hν)

theorem binary_poisson_summand_width {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (j : ℕ) :
    (binaryPoissonSummand hμ hν j).upper - (binaryPoissonSummand hμ hν j).lower =
      (2 * ν * sqrt μ) * binaryWeight j :=
  poisson_central_summand_width hμ hν (binaryWeight j) (binary_weight_pos j)

theorem binary_poisson_list_width {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (js : List ℕ) :
    widthSum (binaryPoissonList hμ hν js) = binaryRange (2 * ν * sqrt μ) js := by
  simp only [widthSum, binaryPoissonList, List.map_map, Function.comp_def,
    binary_poisson_summand_width, binaryRange]

/-- The concrete ShortAtEveryPivot hypothesis follows from the position gaps
and the single explicit inequality 2⁻ᴸ⁰ + 2R·2⁻ᵏ < 1. -/
theorem binary_poisson_short {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (js : List ℕ) {k L0 ell : ℕ}
    (hsep : js.Pairwise (fun j t => j + k < t))
    (hword : ∀ j ∈ js, j + L0 ≤ ell)
    (hnum : binaryWeight L0 + 2 * (2 * ν * sqrt μ) * binaryWeight k < 1) :
    ShortAtEveryPivot (binaryPoissonList hμ hν js) (binaryWeight ell) := by
  have hR : 0 ≤ 2 * ν * sqrt μ :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sqrt_nonneg μ)
  induction js with
  | nil => trivial
  | cons j js ih =>
      obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hsep
      have hsort : js.Pairwise (fun a b => a < b) :=
        htail.imp (by intro a b hab; omega)
      have hmin : ∀ t ∈ js, j + k ≤ t := by
        intro t ht
        have h := hfirst t ht
        omega
      have htailbound := binary_range_le hR js hsort hmin
      have hdelta := binary_weight_antitone (hword j (by simp))
      change (binaryWeight ell + widthSum (binaryPoissonList hμ hν js) <
          binaryWeight j) ∧
        ShortAtEveryPivot (binaryPoissonList hμ hν js) (binaryWeight ell)
      refine ⟨?_, ih htail (fun t ht => hword t (by simp [ht]))⟩
      rw [binary_poisson_list_width]
      calc
        _ ≤ binaryWeight (j + L0) + 2 * (2 * ν * sqrt μ) * binaryWeight (j + k) :=
          add_le_add hdelta htailbound
        _ = binaryWeight j *
            (binaryWeight L0 + 2 * (2 * ν * sqrt μ) * binaryWeight k) := by
          rw [binary_weight_add, binary_weight_add]
          ring
        _ < binaryWeight j * 1 := mul_lt_mul_of_pos_left hnum (binary_weight_pos j)
        _ = binaryWeight j := mul_one _

/-- The first position bound H₀ makes the total pivot width small.
This is exactly the global condition needed for separated periodic targets. -/
theorem binary_poisson_total_width {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (js : List ℕ) {k H0 : ℕ} {gap : ℝ}
    (hsep : js.Pairwise (fun j t => j + k < t))
    (hmin : ∀ j ∈ js, H0 ≤ j)
    (hsize : 2 * (2 * ν * sqrt μ) * binaryWeight H0 < gap) :
    widthSum (binaryPoissonList hμ hν js) < gap := by
  rw [binary_poisson_list_width]
  have hsort : js.Pairwise (fun a b => a < b) :=
    hsep.imp (by intro a b hab; omega)
  have hR : 0 ≤ 2 * ν * sqrt μ :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sqrt_nonneg μ)
  exact (binary_range_le hR js hsort hmin).trans_lt hsize

theorem binary_poisson_cap_product {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (js : List ℕ) :
    pivotCapProduct (binaryPoissonList hμ hν js) = (6 / sqrt μ) ^ js.length := by
  induction js with
  | nil => simp [binaryPoissonList, pivotCapProduct]
  | cons j js ih =>
      change (6 / sqrt μ) * pivotCapProduct (binaryPoissonList hμ hν js) =
        (6 / sqrt μ) ^ (js.length + 1)
      rw [ih, pow_succ, mul_comm]

/-- The concrete binary tower for arbitrary finite lists of retained positions.
All geometric inputs are now numerical scale conditions and position
inequalities, with no remaining unestablished local atom bound. -/
theorem binary_poisson_tower {A : Type*} {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (js : List ℕ) {k L0 H0 ell : ℕ} {gap : ℝ}
    (hsep : js.Pairwise (fun j t => j + k < t))
    (hmin : ∀ j ∈ js, H0 ≤ j) (hword : ∀ j ∈ js, j + L0 ≤ ell)
    (hnum : binaryWeight L0 + 2 * (2 * ν * sqrt μ) * binaryWeight k < 1)
    (hsize : 2 * (2 * ν * sqrt μ) * binaryWeight H0 < gap)
    (hgap : 0 < gap) (a b : A → ℝ)
    (hlen : ∀ c, b c - a c ≤ binaryWeight ell)
    (htarget : ∀ c d, c ≠ d → b c + gap ≤ a d ∨ b d + gap ≤ a c) (σ : ℝ) :
    finiteSumEventMass (binaryPoissonList hμ hν js)
      (fun x => if σ + x ∈ ⋃ c, Set.Icc (a c) (b c) then 1 else 0) ≤
        (6 / sqrt μ) ^ js.length := by
  have h := finite_tower_periodic (binaryPoissonList hμ hν js) a b
    (binary_weight_pos ell).le hgap hlen htarget
    (binary_poisson_short hμ hν js hsep hword hnum)
    (binary_poisson_total_width hμ hν js hsep hmin hsize) σ
  rwa [binary_poisson_cap_product] at h

set_option pp.proofs false in
#print binary_poisson_short
#print axioms binary_poisson_short
set_option pp.proofs false in
#print binary_poisson_total_width
#print axioms binary_poisson_total_width
set_option pp.proofs false in
#print binary_poisson_tower
#print axioms binary_poisson_tower

end LambertDigits.Foundations.Entropy
end
end PoissonExample_000

section PoissonExample_001

/-!
# The concrete coarse record in the linear example

A fixed candidate is hidden precisely when its Poisson count is central.
All other counts are fully revealed. Each record fiber is a finite product
of central sets and singletons, or is empty.
The normalized reference law on the fiber is explicitly the product of
the centrally conditioned Poisson laws and the revealed Dirac laws.

Every statement concerns the independent reference law. Any remainder
value `w` is solely a free parameter of an observable; no independence
from the actually coupled remainder is assumed.
-/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy

open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
theorem nat_product_fin_has_sum {k : ℕ} (p : Fin k → LambertDigits.Arithmetic.Model.DiscreteDistribution ℕ) :
    HasSum (fun z : Fin k → ℕ => ∏ i, (p i).mass (z i)) 1 := by
  induction k with
  | zero =>
      simpa only [Fin.prod_univ_zero] using
        hasSum_unique (fun _ : Fin 0 → ℕ => (1 : ℝ))
  | succ k ih =>
      have ht := ih (fun i => p i.succ)
      have hs : Summable (fun xz : ℕ × (Fin k → ℕ) =>
          (p 0).mass xz.1 * ∏ i, (p i.succ).mass (xz.2 i)) :=
        (p 0).sum.summable.mul_of_nonneg ht.summable (p 0).nonneg
          (fun z => prod_nonneg (fun i _ => (p i.succ).nonneg (z i)))
      have hm : HasSum (fun xz : ℕ × (Fin k → ℕ) =>
          (p 0).mass xz.1 * ∏ i, (p i.succ).mass (xz.2 i)) 1 := by
        simpa only [one_mul] using (p 0).sum.mul ht hs
      apply (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).hasSum_iff.mp
      simpa only [Function.comp_def, Fin.prod_univ_succ,
        Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ] using hm

theorem nat_product_has_sum {I : Type} [Fintype I]
    (p : I → LambertDigits.Arithmetic.Model.DiscreteDistribution ℕ) :
    HasSum (fun z : I → ℕ => ∏ i, (p i).mass (z i)) 1 := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let pfade : (I → ℕ) ≃ (Fin (Fintype.card I) → ℕ) :=
    { toFun := fun z j => z (e.symm j)
      invFun := fun z i => z (e i)
      left_inv := by intro z; funext i; simp
      right_inv := by intro z; funext j; simp }
  have hs := nat_product_fin_has_sum (fun j => p (e.symm j))
  apply (pfade.hasSum_iff.mpr hs).congr_fun
  intro z
  change (∏ i, (p i).mass (z i)) =
    ∏ j : Fin (Fintype.card I), (p (e.symm j)).mass (z (e.symm j))
  exact (Fintype.prod_equiv e.symm _ _ (fun _ => rfl)).symm

def natProductLaw {I : Type} [Fintype I]
    (p : I → LambertDigits.Arithmetic.Model.DiscreteDistribution ℕ) : LambertDigits.Arithmetic.Model.DiscreteDistribution (I → ℕ) where
  mass := fun z => ∏ i, (p i).mass (z i)
  nonneg := fun z => prod_nonneg (fun i _ => (p i).nonneg (z i))
  sum := nat_product_has_sum p

/-- A fully revealed natural-number datum has a Dirac law. -/
def natDiracLaw (n : ℕ) : LambertDigits.Arithmetic.Model.DiscreteDistribution ℕ where
  mass := fun m => if m = n then 1 else 0
  nonneg := by intro m; split_ifs <;> positivity
  sum := by simpa only [eq_comm] using (hasSum_ite_eq n (1 : ℝ))

/-- `none` denotes a central candidate; `some n` reveals the count. -/
def poissonRecordCoordinate (μ ν : ℝ) (kandidat : Prop) [Decidable kandidat]
    (n : ℕ) : Option ℕ :=
  if kandidat ∧ n ∈ poissonCentral μ ν then none else some n

/-- The actual weight of an individual record fiber. Impossible records
have weight zero and require no artificial conditioning. -/
def poissonRecordFactor (μ ν : ℝ) (kandidat : Prop) [Decidable kandidat]
    (e : Option ℕ) : ℝ :=
  match e with
  | none => if kandidat then poissonCentralMass μ ν else 0
  | some n => if kandidat ∧ n ∈ poissonCentral μ ν then 0 else poissonWeight μ n

/-- The normalized coordinate law after a record is revealed. -/
def poissonRecordReference {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (e : Option ℕ) : LambertDigits.Arithmetic.Model.DiscreteDistribution ℕ :=
  match e with
  | none => poissonCentralLaw hμ hν
  | some n => natDiracLaw n

/-- The finite value box of an individual revealed coordinate. -/
def poissonRecordSupport (μ ν : ℝ) (e : Option ℕ) : Finset ℕ :=
  match e with
  | none => poissonCentral μ ν
  | some n => {n}

def poissonRecordAdmissible (μ ν : ℝ) (kandidat : Prop) (e : Option ℕ) : Prop :=
  match e with
  | none => kandidat
  | some n => ¬ (kandidat ∧ n ∈ poissonCentral μ ν)

theorem poissonRecord_eq_iff (μ ν : ℝ) (kandidat : Prop) [Decidable kandidat]
    (e : Option ℕ) (n : ℕ) :
    poissonRecordCoordinate μ ν kandidat n = e ↔
      poissonRecordAdmissible μ ν kandidat e ∧ n ∈ poissonRecordSupport μ ν e := by
  cases e with
  | none =>
      by_cases hh : kandidat ∧ n ∈ poissonCentral μ ν <;>
        simp [poissonRecordCoordinate, poissonRecordAdmissible, poissonRecordSupport, hh]
  | some m =>
      by_cases hnm : n = m
      · subst n
        by_cases hh : kandidat ∧ m ∈ poissonCentral μ ν <;>
          simp [poissonRecordCoordinate, poissonRecordAdmissible, poissonRecordSupport, hh]
      · by_cases hh : kandidat ∧ n ∈ poissonCentral μ ν <;>
          simp [poissonRecordCoordinate, poissonRecordAdmissible, poissonRecordSupport, hh, hnm]

theorem poisson_record_factor_nonneg {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (kandidat : Prop) [Decidable kandidat] (e : Option ℕ) :
    0 ≤ poissonRecordFactor μ ν kandidat e := by
  cases e with
  | none =>
      simp only [poissonRecordFactor]
      split_ifs
      · exact (poisson_central_mass_pos hμ hν).le
      · exact le_rfl
  | some n =>
      simp only [poissonRecordFactor]
      split_ifs
      · exact le_rfl
      · exact poissonWeight_nonneg hμ.le n

/-- The key elementary identity: the restricted original mass equals
the fiber weight times the normalized conditional coordinate law. -/
theorem poisson_record_factored {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (kandidat : Prop) [Decidable kandidat] (e : Option ℕ) (n : ℕ) :
    (if poissonRecordCoordinate μ ν kandidat n = e then poissonWeight μ n else 0) =
      poissonRecordFactor μ ν kandidat e * (poissonRecordReference hμ hν e).mass n := by
  cases e with
  | none =>
      by_cases hk : kandidat
      · by_cases hn : n ∈ poissonCentral μ ν
        · simp [poissonRecordCoordinate, hk, hn,
            poissonRecordFactor, poissonRecordReference, poissonCentralLaw,
            poissonCentralWeight]
          <;> field_simp [(poisson_central_mass_pos hμ hν).ne']
        · simp [poissonRecordCoordinate, poissonRecordFactor, poissonRecordReference,
            poissonCentralLaw, poissonCentralWeight, hk, hn]
      · simp [poissonRecordCoordinate, poissonRecordFactor, hk]
  | some m =>
      by_cases hnm : n = m
      · subst n
        by_cases hh : kandidat ∧ m ∈ poissonCentral μ ν <;>
          simp [poissonRecordCoordinate, poissonRecordFactor, poissonRecordReference,
            natDiracLaw, hh]
      · by_cases hh : kandidat ∧ n ∈ poissonCentral μ ν <;>
          simp [poissonRecordCoordinate, poissonRecordFactor, poissonRecordReference,
            natDiracLaw, hh, hnm]

section Produkt

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The full actual Poisson vector, without truncating its support. -/
def poissonReferenceProduct (μ : ℝ) (hμ : 0 ≤ μ) :
    LambertDigits.Arithmetic.Model.DiscreteDistribution (I → ℕ) :=
  natProductLaw (fun _ : I => LambertDigits.Arithmetic.Model.poissonDistribution μ hμ)

/-- The candidate set is fixed before the Poisson counts are observed. -/
def poissonCoarseRecord (μ ν : ℝ) (K : Finset I) (z : I → ℕ) : I → Option ℕ :=
  fun i => poissonRecordCoordinate μ ν (i ∈ K) (z i)

/-- A finite product of central sets and singletons. -/
def poissonCoarseRecordBox (μ ν : ℝ) (e : I → Option ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset (fun i => poissonRecordSupport μ ν (e i))

def poissonCoarseRecordAdmissible (μ ν : ℝ) (K : Finset I) (e : I → Option ℕ) : Prop :=
  ∀ i, poissonRecordAdmissible μ ν (i ∈ K) (e i)

/-- The actual fiber as a finite set; impossible records give ∅. -/
def poissonCoarseRecordFiber (μ ν : ℝ) (K : Finset I) (e : I → Option ℕ) :
    Finset (I → ℕ) :=
  (poissonCoarseRecordBox μ ν e).filter (fun z => poissonCoarseRecord μ ν K z = e)

theorem poisson_coarse_record_eq_iff (μ ν : ℝ) (K : Finset I) (e : I → Option ℕ)
    (z : I → ℕ) :
    poissonCoarseRecord μ ν K z = e ↔
      poissonCoarseRecordAdmissible μ ν K e ∧ z ∈ poissonCoarseRecordBox μ ν e := by
  constructor
  · intro h
    have hc (i : I) := (poissonRecord_eq_iff μ ν (i ∈ K) (e i) (z i)).mp (congrFun h i)
    exact ⟨fun i => (hc i).1, Fintype.mem_piFinset.mpr (fun i => (hc i).2)⟩
  · rintro ⟨he, hz⟩
    apply funext
    intro i
    exact (poissonRecord_eq_iff μ ν (i ∈ K) (e i) (z i)).mpr
      ⟨he i, Fintype.mem_piFinset.mp hz i⟩

theorem mem_poisson_coarse_record_fiber (μ ν : ℝ) (K : Finset I) (e : I → Option ℕ)
    (z : I → ℕ) : z ∈ poissonCoarseRecordFiber μ ν K e ↔ poissonCoarseRecord μ ν K z = e := by
  simp only [poissonCoarseRecordFiber, mem_filter]
  constructor
  · exact And.right
  · intro h
    exact ⟨((poisson_coarse_record_eq_iff μ ν K e z).mp h).2, h⟩

theorem poisson_coarse_record_fiber_eq_box (μ ν : ℝ) (K : Finset I) (e : I → Option ℕ)
    (he : poissonCoarseRecordAdmissible μ ν K e) :
    poissonCoarseRecordFiber μ ν K e = poissonCoarseRecordBox μ ν e := by
  ext z
  rw [mem_poisson_coarse_record_fiber, poisson_coarse_record_eq_iff]
  simp only [he, true_and]

theorem poisson_coarse_record_fiber_eq_empty (μ ν : ℝ) (K : Finset I) (e : I → Option ℕ)
    (he : ¬ poissonCoarseRecordAdmissible μ ν K e) :
    poissonCoarseRecordFiber μ ν K e = ∅ := by
  ext z
  rw [mem_poisson_coarse_record_fiber, poisson_coarse_record_eq_iff]
  simp only [he, false_and, Finset.notMem_empty]

def poissonCoarseRecordWeight (μ ν : ℝ) (K : Finset I) (e : I → Option ℕ) : ℝ :=
  ∏ i, poissonRecordFactor μ ν (i ∈ K) (e i)

/-- This law is normalized even on unreachable records. There it is
always multiplied by the fiber weight already shown to be zero. -/
def poissonFiberReference {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (e : I → Option ℕ) : LambertDigits.Arithmetic.Model.DiscreteDistribution (I → ℕ) :=
  natProductLaw (fun i => poissonRecordReference hμ hν (e i))

theorem poisson_coarse_record_weight_nonneg {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (K : Finset I) (e : I → Option ℕ) : 0 ≤ poissonCoarseRecordWeight μ ν K e :=
  prod_nonneg (fun i _ => poisson_record_factor_nonneg hμ hν (i ∈ K) (e i))

/-- Exact factorization of the actual restricted vector mass.
The theorem holds for every record, including empty fibers. -/
theorem poisson_coarse_record_factored {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (K : Finset I) (e : I → Option ℕ) (z : I → ℕ) :
    (if poissonCoarseRecord μ ν K z = e then
      (poissonReferenceProduct (I := I) μ hμ.le).mass z else 0) =
      poissonCoarseRecordWeight μ ν K e * (poissonFiberReference hμ hν e).mass z := by
  have hprod : (if poissonCoarseRecord μ ν K z = e then
      (poissonReferenceProduct (I := I) μ hμ.le).mass z else 0) =
      ∏ i, (if poissonRecordCoordinate μ ν (i ∈ K) (z i) = e i then
        poissonWeight μ (z i) else 0) := by
    rw [Fintype.prod_ite_zero]
    by_cases h : ∀ i, poissonRecordCoordinate μ ν (i ∈ K) (z i) = e i
    · have heq : poissonCoarseRecord μ ν K z = e := funext h
      simp only [heq, h, forall_true_iff, if_true]
      rfl
    · have hne : poissonCoarseRecord μ ν K z ≠ e := fun heq => h (congrFun heq)
      simp only [hne, h, if_false]
  rw [hprod]
  simp_rw [poisson_record_factored hμ hν]
  rw [prod_mul_distrib] <;> rfl

/-- The mass of each actual record fiber is the product of the individually
computed centrality or revelation probabilities. -/
theorem poisson_coarse_record_fiber_has_sum {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (K : Finset I) (e : I → Option ℕ) :
    HasSum (fun z : I → ℕ => if poissonCoarseRecord μ ν K z = e then
      (poissonReferenceProduct (I := I) μ hμ.le).mass z else 0)
        (poissonCoarseRecordWeight μ ν K e) := by
  have hs : HasSum (fun z : I → ℕ => poissonCoarseRecordWeight μ ν K e *
      (poissonFiberReference hμ hν e).mass z) (poissonCoarseRecordWeight μ ν K e) := by
    simpa only [mul_one] using
      (poissonFiberReference hμ hν e).sum.mul_left (poissonCoarseRecordWeight μ ν K e)
  exact hs.congr_fun (poisson_coarse_record_factored hμ hν K e)

theorem poisson_coarse_record_image_mass {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (K : Finset I) (e : I → Option ℕ) :
    weightedPushforward (poissonReferenceProduct (I := I) μ hμ.le).mass
      (poissonCoarseRecord μ ν K) e =
      poissonCoarseRecordWeight μ ν K e := by
  simpa only [weightedPushforward, weightedEventMass, Set.indicator, Set.mem_setOf_eq]
    using (poisson_coarse_record_fiber_has_sum hμ hν K e).tsum_eq

/-- On a positive fiber, the normalized restricted law is exactly
the independent product of the central and Dirac laws. -/
theorem poisson_coarse_record_normalized {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (K : Finset I) (e : I → Option ℕ)
    (he : 0 < poissonCoarseRecordWeight μ ν K e) (z : I → ℕ) :
    (if poissonCoarseRecord μ ν K z = e then
      (poissonReferenceProduct (I := I) μ hμ.le).mass z else 0) /
        poissonCoarseRecordWeight μ ν K e = (poissonFiberReference hμ hν e).mass z := by
  rw [poisson_coarse_record_factored hμ hν K e z]
  field_simp [he.ne']

/-- Every joint observable-and-record mass has exactly the same
factorization. `w` may be any fixed remainder value. -/
theorem poisson_coarse_record_joint_mass {W A : Type*} [DecidableEq A]
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν) (K : Finset I)
    (X : W → (I → ℕ) → A) (w : W) (a : A) (e : I → Option ℕ) :
    weightedEventMass (poissonReferenceProduct (I := I) μ hμ.le).mass
        {z | X w z = a ∧ poissonCoarseRecord μ ν K z = e} =
      poissonCoarseRecordWeight μ ν K e *
        weightedEventMass (poissonFiberReference hμ hν e).mass {z | X w z = a} := by
  unfold weightedEventMass
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  by_cases hX : X w z = a
  · simp only [Set.indicator_apply, Set.mem_setOf_eq, hX, true_and, if_true]
    exact poisson_coarse_record_factored hμ hν K e z
  · simp only [Set.indicator_apply, Set.mem_setOf_eq, hX, false_and, if_false, mul_zero]

/-- An atom bound under the constructed independent fiber reference law
yields exactly the joint bound required for Lemma.
-/
theorem poisson_coarse_record_atom_of_reference {W A : Type*} [DecidableEq A]
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν) (K : Finset I)
    (X : W → (I → ℕ) → A) (w : W) (a : A) (e : I → Option ℕ) {cap : ℝ}
    (hcap : weightedEventMass (poissonFiberReference hμ hν e).mass
      {z | X w z = a} ≤ cap) :
    weightedEventMass (poissonReferenceProduct (I := I) μ hμ.le).mass
        {z | X w z = a ∧ poissonCoarseRecord μ ν K z = e} ≤
      weightedEventMass (poissonReferenceProduct (I := I) μ hμ.le).mass
        {z | poissonCoarseRecord μ ν K z = e} * cap := by
  rw [poisson_coarse_record_joint_mass hμ hν K X w a e]
  have hmass : weightedEventMass (poissonReferenceProduct (I := I) μ hμ.le).mass
      {z | poissonCoarseRecord μ ν K z = e} = poissonCoarseRecordWeight μ ν K e := by
    simpa only [weightedEventMass, Set.indicator, Set.mem_setOf_eq]
      using (poisson_coarse_record_fiber_has_sum hμ hν K e).tsum_eq
  rw [hmass]
  exact mul_le_mul_of_nonneg_left hcap (poisson_coarse_record_weight_nonneg hμ hν K e)

/-- Unreachable records need no pivot geometry. Both actual masses
are zero, so the joint atom bound holds for every cap. -/
theorem poisson_coarse_record_atom_inadmissible {W A : Type*}
    {μ ν : ℝ} (hμ : 0 ≤ μ) (K : Finset I)
    (X : W → (I → ℕ) → A) (w : W) (a : A) (e : I → Option ℕ) (cap : ℝ)
    (he : ¬ poissonCoarseRecordAdmissible μ ν K e) :
    weightedEventMass (poissonReferenceProduct (I := I) μ hμ).mass
        {z | X w z = a ∧ poissonCoarseRecord μ ν K z = e} ≤
      weightedEventMass (poissonReferenceProduct (I := I) μ hμ).mass
        {z | poissonCoarseRecord μ ν K z = e} * cap := by
  have hne (z : I → ℕ) : poissonCoarseRecord μ ν K z ≠ e := by
    intro hz
    exact he ((poisson_coarse_record_eq_iff μ ν K e z).mp hz).1
  have h0 : weightedEventMass (poissonReferenceProduct (I := I) μ hμ).mass
      {z | poissonCoarseRecord μ ν K z = e} = 0 := by
    simp only [weightedEventMass, Set.indicator, Set.mem_setOf_eq, hne, if_false, tsum_zero]
  have h1 : weightedEventMass (poissonReferenceProduct (I := I) μ hμ).mass
      {z | X w z = a ∧ poissonCoarseRecord μ ν K z = e} = 0 := by
    simp only [weightedEventMass, Set.indicator, Set.mem_setOf_eq, hne, and_false, if_false, tsum_zero]
  simpa only [h0, h1, zero_mul] using (le_refl (0 : ℝ))

end Produkt

set_option pp.proofs false in
#print poisson_coarse_record_fiber_has_sum
#print axioms poisson_coarse_record_fiber_has_sum
set_option pp.proofs false in
#print poisson_coarse_record_normalized
#print axioms poisson_coarse_record_normalized
set_option pp.proofs false in
#print poisson_coarse_record_atom_of_reference
#print axioms poisson_coarse_record_atom_of_reference

end LambertDigits.Foundations.Entropy
end
end PoissonExample_001

section PoissonExample_002

/-!
# Mean number of centrally retained candidates

The candidate set is fixed (in the application, by the residue class).
Only the individual Poisson marginals are used. In particular, no
independence between the model vector and an arithmetic remainder is needed.
-/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy

set_option backward.isDefEq.respectTransparency false

open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer

variable {I : Type} [Fintype I] [DecidableEq I]

def retainedCount (μ ν : ℝ) (K : Finset I) (z : I → ℕ) : ℕ :=
  (K.filter (fun i => z i ∈ poissonCentral μ ν)).card

theorem retained_count_eq_record (μ ν : ℝ) (K : Finset I) (z : I → ℕ) :
    retainedCount μ ν K z =
      (Finset.univ.filter (fun i => poissonCoarseRecord μ ν K z i = none)).card := by
  unfold retainedCount
  apply congrArg Finset.card
  ext i
  by_cases hi : i ∈ K <;> by_cases hz : z i ∈ poissonCentral μ ν <;>
    simp [poissonCoarseRecord, poissonRecordCoordinate, hi, hz]

theorem retained_count_sum (μ ν : ℝ) (K : Finset I) (z : I → ℕ) :
    (retainedCount μ ν K z : ℝ) =
      ∑ i ∈ K, if z i ∈ poissonCentral μ ν then (1 : ℝ) else 0 := by
  simp only [sum_boole, retainedCount]

theorem poisson_central_mass_eq_weighted_event_mass (μ ν : ℝ) :
    poissonCentralMass μ ν =
      weightedEventMass (poissonWeight μ) (↑(poissonCentral μ ν) : Set ℕ) := by
  have hset : (↑(poissonCentral μ ν) : Set ℕ) =
      {n : ℕ | |(n : ℝ) - μ| ≤ ν * sqrt μ} := by
    ext n
    exact mem_poisson_central μ ν n
  rw [hset]
  exact poisson_central_mass_eq_event μ ν

/-- Individual centrality indicators have their actual Poisson mass,
even when their ambient joint distribution is arbitrarily coupled. -/
theorem central_indicator_has_sum {Ω : Type*} (p : Ω → ℝ) (hs : HasSum p 1)
    (Z : Ω → ℕ) {μ ν : ℝ}
    (hZ : ∀ n, weightedPushforward p Z n = poissonWeight μ n) :
    HasSum (fun ω => if Z ω ∈ poissonCentral μ ν then p ω else 0)
      (poissonCentralMass μ ν) := by
  have hsum : Summable (fun ω => if Z ω ∈ poissonCentral μ ν then p ω else 0) := by
    apply (hs.summable.indicator {ω | Z ω ∈ poissonCentral μ ν}).congr
    intro ω
    by_cases hω : Z ω ∈ poissonCentral μ ν <;> simp [Set.indicator, hω]
  have hm : weightedEventMass p (Z ⁻¹' (↑(poissonCentral μ ν) : Set ℕ)) =
      poissonCentralMass μ ν := by
    rw [← weightedEventMass_pushforward hs.summable Z]
    have hfun : weightedPushforward p Z = poissonWeight μ := funext hZ
    rw [hfun]
    exact (poisson_central_mass_eq_weighted_event_mass μ ν).symm
  have hm' : (∑' ω, if Z ω ∈ poissonCentral μ ν then p ω else 0) =
      poissonCentralMass μ ν := by
    simpa only [weightedEventMass, Set.indicator, Set.mem_preimage, Finset.mem_coe] using hm
  exact hm' ▸ hsum.hasSum

/-- Exact coverage identity: the theorem assumes neither a product law
nor independence from the remainder, only the actual marginals. -/
theorem retained_count_has_sum {Ω : Type*} (p : Ω → ℝ) (hs : HasSum p 1)
    (Z : Ω → I → ℕ) {μ ν : ℝ} (K : Finset I)
    (hZ : ∀ i ∈ K, ∀ n, weightedPushforward p (fun ω => Z ω i) n = poissonWeight μ n) :
    HasSum (fun ω => p ω * (retainedCount μ ν K (Z ω) : ℝ))
      ((K.card : ℝ) * poissonCentralMass μ ν) := by
  have hi (i : I) (hi : i ∈ K) := central_indicator_has_sum (μ := μ) (ν := ν) p hs
    (fun ω => Z ω i) (hZ i hi)
  have hsum : HasSum (fun ω => ∑ i ∈ K,
      if Z ω i ∈ poissonCentral μ ν then p ω else 0)
        ((K.card : ℝ) * poissonCentralMass μ ν) := by
    simpa only [sum_const, nsmul_eq_mul] using hasSum_sum hi
  apply hsum.congr_fun
  intro ω
  rw [retained_count_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  by_cases h : Z ω i ∈ poissonCentral μ ν <;> simp [h]

/-- Failure of centrality costs at most ν⁻² per candidate,
already in any actual sample arbitrarily coupled to the remainder. -/
theorem retained_count_expectation_lower {Ω : Type*} (p : Ω → ℝ) (hs : HasSum p 1)
    (Z : Ω → I → ℕ) {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (K : Finset I)
    (hZ : ∀ i ∈ K, ∀ n, weightedPushforward p (fun ω => Z ω i) n = poissonWeight μ n) :
    (K.card : ℝ) * (1 - 1 / ν ^ 2) ≤
      ∑' ω, p ω * (retainedCount μ ν K (Z ω) : ℝ) := by
  rw [(retained_count_has_sum p hs Z K hZ).tsum_eq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [poisson_central_loss hμ hν]

set_option pp.proofs false in
#print retained_count_has_sum
#print axioms retained_count_has_sum
set_option pp.proofs false in
#print retained_count_expectation_lower
#print axioms retained_count_expectation_lower

end LambertDigits.Foundations.Entropy
end
end PoissonExample_002

section PoissonExample_003

/-! # Finite entropy of the full Poisson product model

The coordinates are not truncated. The existing actual first Poisson
moment gives summable cross-entropy against a geometric reference law;
countable_gibbs then gives Shannon summability. For the finite product,
negMulLog_mul is summed inductively with the actual normalized product
masses. The endpoint assumes no moment, entropy, or summability condition
beyond nonnegativity of the Poisson parameter.
-/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy

open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer

set_option backward.isDefEq.respectTransparency false

/-- The nonnegative Shannon term of an actual normalized mass. -/
theorem discrete_distribution_neg_mul_log_nonneg {A : Type}
    (p : LambertDigits.Arithmetic.Model.DiscreteDistribution A) (a : A) :
    0 ≤ negMulLog (p.mass a) := by
  apply negMulLog_nonneg (p.nonneg a)
  have h := p.sum.summable.le_tsum a (fun b _ => p.nonneg b)
  simpa only [p.sum.tsum_eq] using h

/-- A full Poisson coordinate: the finite Shannon series follows from
the previously established first moment, also when μ = 0. -/
theorem poisson_negMulLog_summable {μ : ℝ} (hμ : 0 ≤ μ) :
    Summable (fun n : ℕ => negMulLog (poissonWeight μ n)) := by
  let q := LambertDigits.Averages.geometricWeight 1
  have hp := hasSum_poissonWeight hμ
  have hm : Summable (fun n : ℕ => poissonWeight μ n * (n : ℝ)) := by
    simpa only [mul_comm] using (hasSum_poisson_first_moment hμ).summable
  have hlog (n : ℕ) : -log (q n) = log 2 + (n : ℝ) * log 2 := by
    simpa only [q, one_add_one_eq_two, log_one, sub_zero] using
      LambertDigits.Averages.neg_log_geometricWeight (by norm_num : (0 : ℝ) < 1) n
  have hcross : Summable (fun n : ℕ => poissonWeight μ n * (-log (q n))) := by
    simpa only [hlog, mul_add, ← mul_assoc] using
      (hp.summable.mul_right (log 2)).add (hm.mul_right (log 2))
  have hqmass : (∑' n, q n) ≤ 1 := by
    simpa only [q] using (LambertDigits.Averages.tsum_geometricWeight
      (by norm_num : (0 : ℝ) < 1)).le
  exact (countable_gibbs (poissonWeight μ) q (poissonWeight_nonneg hμ) hp
    (LambertDigits.Averages.geometricWeight_pos (by norm_num : (0 : ℝ) < 1))
    (LambertDigits.Averages.summable_geometricWeight (by norm_num : (0 : ℝ) < 1))
    hqmass hcross).1

set_option maxHeartbeats 1000000 in
theorem nat_product_fin_entropy_summable {k : ℕ}
    (p : Fin k → LambertDigits.Arithmetic.Model.DiscreteDistribution ℕ)
    (hE : ∀ i, Summable (fun n => negMulLog ((p i).mass n))) :
    Summable (fun z : Fin k → ℕ => negMulLog (∏ i, (p i).mass (z i))) := by
  induction k with
  | zero =>
      simpa only [Fin.prod_univ_zero, negMulLog_one] using
        (summable_zero : Summable (fun _ : Fin 0 → ℕ => (0 : ℝ)))
  | succ k ih =>
      let q := natProductLaw (fun i : Fin k => p i.succ)
      have ht : Summable (fun z : Fin k → ℕ => negMulLog (q.mass z)) :=
        ih (fun i => p i.succ) (fun i => hE i.succ)
      have hs₁ : Summable (fun nz : ℕ × (Fin k → ℕ) =>
          negMulLog ((p 0).mass nz.1) * q.mass nz.2) :=
        (hE 0).mul_of_nonneg q.sum.summable
          (discrete_distribution_neg_mul_log_nonneg (p 0)) q.nonneg
      have hs₂ : Summable (fun nz : ℕ × (Fin k → ℕ) =>
          (p 0).mass nz.1 * negMulLog (q.mass nz.2)) :=
        (p 0).sum.summable.mul_of_nonneg ht (p 0).nonneg
          (discrete_distribution_neg_mul_log_nonneg q)
      apply (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).summable_iff.mp
      simpa only [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv,
        Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, negMulLog_mul,
        q, natProductLaw, mul_comm] using hs₁.add hs₂

/-- Reindexing by an arbitrary finite original index type. -/
theorem nat_product_entropy_summable {I : Type} [Fintype I]
    (p : I → LambertDigits.Arithmetic.Model.DiscreteDistribution ℕ)
    (hE : ∀ i, Summable (fun n => negMulLog ((p i).mass n))) :
    Summable (fun z : I → ℕ => negMulLog ((natProductLaw p).mass z)) := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let pfade : (I → ℕ) ≃ (Fin (Fintype.card I) → ℕ) :=
    { toFun := fun z j => z (e.symm j)
      invFun := fun z i => z (e i)
      left_inv := by intro z; funext i; simp
      right_inv := by intro z; funext j; simp }
  have hs := nat_product_fin_entropy_summable
    (fun j => p (e.symm j)) (fun j => hE (e.symm j))
  apply (pfade.summable_iff.mpr hs).congr
  intro z
  change negMulLog (∏ j : Fin (Fintype.card I), (p (e.symm j)).mass (z (e.symm j))) =
    negMulLog (∏ i, (p i).mass (z i))
  exact congrArg negMulLog (Fintype.prod_equiv e.symm _ _ (fun _ => rfl))

/-- Finite Shannon entropy of the full independent Poisson model.
There is no support truncation and no additional entropy assumption. -/
theorem poisson_product_neg_mul_log_summable {I : Type} [Fintype I]
    {μ : ℝ} (hμ : 0 ≤ μ) :
    Summable (fun z : I → ℕ =>
      negMulLog ((poissonReferenceProduct (I := I) μ hμ).mass z)) := by
  apply nat_product_entropy_summable
  intro i
  exact poisson_negMulLog_summable hμ

/-- The same endpoint stated literally in the framework finiteness definition. -/
theorem poisson_product_finite_entropy {I : Type} [Fintype I]
    {μ : ℝ} (hμ : 0 ≤ μ) :
    finiteEntropy (poissonReferenceProduct (I := I) μ hμ).mass id := by
  have hid (z : I → ℕ) :
      imageMass (poissonReferenceProduct (I := I) μ hμ).mass id z =
        (poissonReferenceProduct (I := I) μ hμ).mass z := by
    unfold imageMass
    rw [tsum_eq_single z]
    · simp
    · intro t ht
      simp [ht]
  simpa only [finiteEntropy, hid, negMulLog] using
    (poisson_product_neg_mul_log_summable (I := I) hμ)

set_option pp.proofs false in
#print poisson_product_neg_mul_log_summable
#print axioms poisson_product_neg_mul_log_summable
set_option pp.proofs false in
#print poisson_product_finite_entropy
#print axioms poisson_product_finite_entropy

end LambertDigits.Foundations.Entropy
end
end PoissonExample_003

section PoissonExample_004

/-!
# Joint atoms of all binary pivot rows

The sources are actual finite products of central Poisson counts. A row
is a finite list of independent counts, and the rows form another
independent product. The passage to finite convolution is established.
All translations are free fixed parameters and may later come from a
remainder arbitrarily coupled to the counts.
-/

noncomputable section
open Finset Real LambertDigits.Digits.Foundation.Pivot
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy

set_option backward.isDefEq.respectTransparency false

/-- The actual finite central range. -/
abbrev centralValue (μ ν : ℝ) := ↥(poissonCentral μ ν)

/-- An ordered finite product of actual central counts. -/
@[reducible] def centralListsValues (μ ν : ℝ) : List ℕ → Type
  | [] => PUnit
  | _ :: js => centralValue μ ν × centralListsValues μ ν js

instance centralListsValuesFintype (μ ν : ℝ) :
    (js : List ℕ) → Fintype (centralListsValues μ ν js)
  | [] => inferInstanceAs (Fintype PUnit)
  | _ :: js => @instFintypeProd _ _ inferInstance (centralListsValuesFintype μ ν js)

def centralListsMass (μ ν : ℝ) :
    (js : List ℕ) → centralListsValues μ ν js → ℝ
  | [], _ => 1
  | _ :: js, z => poissonCentralWeight μ ν z.1 * centralListsMass μ ν js z.2

def binaryListsSum (μ ν : ℝ) :
    (js : List ℕ) → centralListsValues μ ν js → ℝ
  | [], _ => 0
  | j :: js, z => binaryWeight j * (z.1 : ℕ) + binaryListsSum μ ν js z.2

theorem central_lists_mass_nonneg {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (js : List ℕ) (z : centralListsValues μ ν js) :
    0 ≤ centralListsMass μ ν js z := by
  induction js with
  | nil => exact zero_le_one
  | cons j js ih => exact mul_nonneg (poisson_central_weight_nonneg hμ hν z.1) (ih z.2)

/-- Every sum over the actual scaled count equals the corresponding sum
over the central natural-number support. -/
theorem binary_poisson_summand_expectation {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (j : ℕ) (f : ℝ → ℝ) :
    (∑ x ∈ (binaryPoissonSummand hμ hν j).support,
      (binaryPoissonSummand hμ hν j).mass x * f x) =
        ∑ n : centralValue μ ν,
          poissonCentralWeight μ ν n * f (binaryWeight j * (n : ℕ)) := by
  let g : ℕ → ℝ := fun n => binaryWeight j * (n : ℝ)
  have hinj : Function.Injective g := by
    intro n m h
    exact_mod_cast (mul_left_cancel₀ (binary_weight_pos j).ne' h)
  change (∑ x ∈ (poissonCentral μ ν).image g,
      (poissonCentralSample (by linarith : 0 < μ) hν).law g x * f x) = _
  rw [Finset.sum_image (fun n _ m _ h => hinj h), ← Finset.sum_coe_sort]
  apply sum_congr rfl
  intro n _
  rw [sample_law_of_injective _ g hinj n.2]
  rfl

/-- For every real observable, the actual product distribution of a row
agrees exactly with the previously checked finite convolution. -/
theorem central_lists_expectation_eq_convolution {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (js : List ℕ) (f : ℝ → ℝ) :
    (∑ z : centralListsValues μ ν js,
      centralListsMass μ ν js z * f (binaryListsSum μ ν js z)) =
        finiteSumEventMass (binaryPoissonList hμ hν js) f := by
  induction js generalizing f with
  | nil => simp [centralListsValues, centralListsMass, binaryListsSum,
      binaryPoissonList, finiteSumEventMass]
  | cons j js ih =>
      change (∑ z : centralValue μ ν × centralListsValues μ ν js,
        (poissonCentralWeight μ ν z.1 * centralListsMass μ ν js z.2) *
          f (binaryWeight j * (z.1 : ℕ) + binaryListsSum μ ν js z.2)) = _
      rw [Fintype.sum_prod_type]
      simp_rw [mul_assoc]
      change _ = ∑ x ∈ (binaryPoissonSummand hμ hν j).support,
        (binaryPoissonSummand hμ hν j).mass x *
          finiteSumEventMass (binaryPoissonList hμ hν js) (fun y => f (x + y))
      calc
        _ = ∑ n : centralValue μ ν,
            poissonCentralWeight μ ν n * finiteSumEventMass (binaryPoissonList hμ hν js)
              (fun y => f (binaryWeight j * (n : ℕ) + y)) := by
          apply sum_congr rfl
          intro n _
          rw [← mul_sum]
          congr 1
          exact ih (fun y => f (binaryWeight j * (n : ℕ) + y))
        _ = _ := (binary_poisson_summand_expectation hμ hν j
          (fun x => finiteSumEventMass (binaryPoissonList hμ hν js)
            (fun y => f (x + y)))).symm

theorem central_lists_mass_sum {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (js : List ℕ) : (∑ z : centralListsValues μ ν js, centralListsMass μ ν js z) = 1 := by
  simpa only [mul_one] using
    (central_lists_expectation_eq_convolution hμ hν js (fun _ => 1)).trans
      (finiteSumEventMass_const _ 1)

/-- A purely finite product theorem for arbitrary independent rows. -/
theorem finite_rows_event_factored {D : Type*} [Fintype D]
    {A : D → Type*} [∀ d, Fintype (A d)]
    (p : ∀ d, A d → ℝ) (E : ∀ d, A d → Prop) :
    (∑ z : ∀ d, A d, (if ∀ d, E d (z d) then ∏ d, p d (z d) else 0)) =
      ∏ d, ∑ z : A d, if E d z then p d z else 0 := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  exact (Fintype.prod_ite_zero (p := fun d => E d (z d)) (f := fun d => p d (z d))).symm

def centralRowsMass {D : Type*} [Fintype D] (μ ν : ℝ) (js : D → List ℕ)
    (z : ∀ d, centralListsValues μ ν (js d)) : ℝ :=
  ∏ d, centralListsMass μ ν (js d) (z d)

/-- The atom mass of all rows is the actual sum under the joint
product law, and is bounded by the product of all pivot caps. -/
theorem central_rows_atom {D A : Type*} [Fintype D]
    {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (js : D → List ℕ)
    {k L0 H0 ell : ℕ} {gap : ℝ}
    (hsep : ∀ d, (js d).Pairwise (fun j t => j + k < t))
    (hmin : ∀ d j, j ∈ js d → H0 ≤ j)
    (hword : ∀ d j, j ∈ js d → j + L0 ≤ ell)
    (hnum : binaryWeight L0 + 2 * (2 * ν * sqrt μ) * binaryWeight k < 1)
    (hsize : 2 * (2 * ν * sqrt μ) * binaryWeight H0 < gap)
    (hgap : 0 < gap) (a b : D → A → ℝ)
    (hlen : ∀ d c, b d c - a d c ≤ binaryWeight ell)
    (htarget : ∀ d c c', c ≠ c' → b d c + gap ≤ a d c' ∨ b d c' + gap ≤ a d c)
    (σ : D → ℝ) :
    (∑ z : ∀ d, centralListsValues μ ν (js d),
      if ∀ d, σ d + binaryListsSum μ ν (js d) (z d) ∈ ⋃ c, Set.Icc (a d c) (b d c)
      then centralRowsMass μ ν js z else 0) ≤
        (6 / sqrt μ) ^ (∑ d, (js d).length) := by
  simp only [centralRowsMass]
  rw [finite_rows_event_factored
    (fun d z => centralListsMass μ ν (js d) z)
    (fun d z => σ d + binaryListsSum μ ν (js d) z ∈ ⋃ c, Set.Icc (a d c) (b d c))]
  have hrow (d : D) :
      (∑ z : centralListsValues μ ν (js d),
        if σ d + binaryListsSum μ ν (js d) z ∈ ⋃ c, Set.Icc (a d c) (b d c)
        then centralListsMass μ ν (js d) z else 0) ≤
          (6 / sqrt μ) ^ (js d).length := by
    have hid : (fun z : centralListsValues μ ν (js d) =>
        if σ d + binaryListsSum μ ν (js d) z ∈ ⋃ c, Set.Icc (a d c) (b d c)
        then centralListsMass μ ν (js d) z else 0) =
      (fun z => centralListsMass μ ν (js d) z *
        (if σ d + binaryListsSum μ ν (js d) z ∈ ⋃ c, Set.Icc (a d c) (b d c)
          then 1 else 0)) := by
      funext z
      split_ifs <;> simp
    rw [hid]
    calc
      _ = finiteSumEventMass (binaryPoissonList hμ hν (js d))
          (fun x => if σ d + x ∈ ⋃ c, Set.Icc (a d c) (b d c) then 1 else 0) :=
        central_lists_expectation_eq_convolution hμ hν (js d)
          (fun x => if σ d + x ∈ ⋃ c, Set.Icc (a d c) (b d c) then 1 else 0)
      _ ≤ _ := binary_poisson_tower hμ hν (js d) (hsep d) (hmin d) (hword d)
        hnum hsize hgap (a d) (b d) (hlen d) (htarget d) (σ d)
  calc
    _ ≤ ∏ d, (6 / sqrt μ) ^ (js d).length := by
      apply Finset.prod_le_prod₀
      · intro d _
        apply sum_nonneg
        intro z _
        split_ifs
        · exact central_lists_mass_nonneg (by linarith) hν (js d) z
        · exact le_rfl
      · intro d _
        exact hrow d
    _ = (6 / sqrt μ) ^ (∑ d, (js d).length) := by rw [Finset.prod_pow_eq_pow_sum]

/-- Gain in bits for the concrete atom cap established here. -/
def poissonPivotGain (μ : ℝ) (P : ℕ) : ℝ :=
  (P : ℝ) * (log (sqrt μ / 6) / log 2)

theorem poisson_pivot_gain_nonneg {μ : ℝ} (hμ : 36 ≤ μ) (P : ℕ) :
    0 ≤ poissonPivotGain μ P := by
  have hμpos : 0 < μ := by linarith
  have hs : 6 ≤ sqrt μ := (le_sqrt (by norm_num) hμpos.le).mpr (by nlinarith)
  have hratio : 1 ≤ sqrt μ / 6 := (le_div_iff₀ (by norm_num)).mpr (by simpa using hs)
  exact mul_nonneg (Nat.cast_nonneg P)
    (div_nonneg (log_nonneg hratio) (log_pos (by norm_num : (1 : ℝ) < 2)).le)

theorem poisson_pivot_gain_atom {μ : ℝ} (hμ : 0 < μ) (P : ℕ) :
    (6 / sqrt μ) ^ P = (2 : ℝ) ^ (-poissonPivotGain μ P) := by
  have hl : log (2 : ℝ) ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hr : 0 < sqrt μ / 6 := div_pos (sqrt_pos.mpr hμ) (by norm_num)
  have hbase : (2 : ℝ) ^ (-log (sqrt μ / 6) / log 2) = 6 / sqrt μ := by
    rw [rpow_def_of_pos (by norm_num)]
    have he : log 2 * (-log (sqrt μ / 6) / log 2) = -log (sqrt μ / 6) := by
      field_simp [hl]
    rw [he, exp_neg, exp_log hr]
    field_simp
  have he : -poissonPivotGain μ P =
      (-log (sqrt μ / 6) / log 2) * (P : ℝ) := by
    unfold poissonPivotGain
    ring
  rw [he, rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), hbase]

/-- The mean actual gain requires only the individual Poisson marginals.
The candidates K are fixed; the coupled remainder variable is fully
allowed to depend on all counts. -/
theorem poisson_pivot_gain_expectation {I : Type} {Ω : Type*} [Fintype I] [DecidableEq I]
    (p : Ω → ℝ) (hs : HasSum p 1) (Z : Ω → I → ℕ)
    {μ ν : ℝ} (hμ : 36 ≤ μ) (hν : 0 < ν) (K : Finset I)
    (hZ : ∀ i ∈ K, ∀ n, LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward p (fun ω => Z ω i) n =
      LambertDigits.Digits.Foundation.PoissonCells.poissonWeight μ n) :
    (K.card : ℝ) * (1 - 1 / ν ^ 2) * (log (sqrt μ / 6) / log 2) ≤
      ∑' ω, p ω * poissonPivotGain μ (retainedCount μ ν K (Z ω)) := by
  have hg : 0 ≤ log (sqrt μ / 6) / log 2 := by
    simpa only [poissonPivotGain, Nat.cast_one, one_mul] using
      poisson_pivot_gain_nonneg hμ 1
  have hc := retained_count_expectation_lower p hs Z (by linarith : 0 < μ) hν K hZ
  have hid (ω : Ω) : p ω * poissonPivotGain μ (retainedCount μ ν K (Z ω)) =
      (p ω * (retainedCount μ ν K (Z ω) : ℝ)) * (log (sqrt μ / 6) / log 2) := by
    unfold poissonPivotGain
    ring
  simp_rw [hid]
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hc hg

set_option pp.proofs false in
#print central_lists_expectation_eq_convolution
#print axioms central_lists_expectation_eq_convolution
set_option pp.proofs false in
#print central_rows_atom
#print axioms central_rows_atom
set_option pp.proofs false in
#print poisson_pivot_gain_atom
#print axioms poisson_pivot_gain_atom
set_option pp.proofs false in
#print poisson_pivot_gain_expectation
#print axioms poisson_pivot_gain_expectation

end LambertDigits.Foundations.Entropy
end
end PoissonExample_004

section PoissonExample_005

/-!
# Exact assembly of the η-fiber with all pivot rows

The finite fiber box is explicitly identified with the product of the
central counts that remain hidden. An index bijection distributes these
counts among the rows. The mass under this bijection is derived, rather
than supplied as an independence assumption. The remainder appears only
as an arbitrary fixed translation of the deterministic row observables.
-/

noncomputable section
open Finset Real LambertDigits.Digits.Foundation.Pivot
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy

open LambertDigits.Digits.Foundation.EntropyTransfer

set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev hiddenCoordinate (e : I → Option ℕ) := {i : I // e i = none}
abbrev poissonFiberValue (μ ν : ℝ) (e : I → Option ℕ) := ↥(poissonCoarseRecordBox μ ν e)

/-- The gain is already a function of the coarse record alone. -/
def poissonRecordGain (μ : ℝ) (e : I → Option ℕ) : ℝ :=
  poissonPivotGain μ (Fintype.card (hiddenCoordinate e))

theorem poisson_record_gain_nonneg {μ : ℝ} (hμ : 36 ≤ μ) (e : I → Option ℕ) :
    0 ≤ poissonRecordGain μ e := poisson_pivot_gain_nonneg hμ _

theorem poisson_record_gain_from_counters (μ ν : ℝ) (K : Finset I) (z : I → ℕ) :
    poissonRecordGain μ (poissonCoarseRecord μ ν K z) =
      poissonPivotGain μ (retainedCount μ ν K z) := by
  unfold poissonRecordGain
  rw [retained_count_eq_record]
  congr 1
  exact Fintype.card_subtype _

/-- The hidden part of a fiber is exactly the product of its central
coordinates. The inverse map literally inserts the revealed counts. -/
def poissonFiberRetainedEquiv (μ ν : ℝ) (e : I → Option ℕ) :
    poissonFiberValue μ ν e ≃ (hiddenCoordinate e → centralValue μ ν) where
  toFun := fun z i => ⟨z.1 i.1, by
    have h := Fintype.mem_piFinset.mp z.2 i.1
    simpa only [poissonRecordSupport, i.2] using h⟩
  invFun := fun z => ⟨fun i => if h : e i = none then (z ⟨i, h⟩ : ℕ)
      else (e i).getD 0, by
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases he : e i = none
    · rw [dif_pos he]
      simpa only [he, poissonRecordSupport] using (z ⟨i, he⟩).2
    · rw [dif_neg he]
      cases hopt : e i with
      | none => exact False.elim (he hopt)
      | some n => simp [hopt, poissonRecordSupport]⟩
  left_inv := by
    intro z
    apply Subtype.ext
    funext i
    cases he : e i with
    | none => simp [he]
    | some n =>
        have hz := Fintype.mem_piFinset.mp z.2 i
        have hz' : z.1 i = n := by simpa only [he, poissonRecordSupport, mem_singleton] using hz
        simp [he, hz']
  right_inv := by
    intro z
    funext i
    apply Subtype.ext
    simp only [dif_pos i.2]

/-- On the fiber, all revealed Dirac factors equal one. -/
theorem poisson_fiber_retained_mass {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (e : I → Option ℕ) (z : poissonFiberValue μ ν e) :
    (poissonFiberReference hμ hν e).mass z.1 =
      ∏ i : hiddenCoordinate e,
        poissonCentralWeight μ ν (poissonFiberRetainedEquiv μ ν e z i) := by
  change (∏ i, (poissonRecordReference hμ hν (e i)).mass (z.1 i)) = _
  have hcoord (i : I) : (poissonRecordReference hμ hν (e i)).mass (z.1 i) =
      if e i = none then poissonCentralWeight μ ν (z.1 i) else 1 := by
    cases he : e i with
    | none => simp [he, poissonRecordReference, poissonCentralLaw]
    | some n =>
        have hz := Fintype.mem_piFinset.mp z.2 i
        have hz' : z.1 i = n := by simpa only [he, poissonRecordSupport, mem_singleton] using hz
        simp [he, poissonRecordReference, natDiracLaw, hz']
  simp_rw [hcoord]
  rw [← Finset.prod_filter]
  rw [Finset.prod_subtype (p := fun i : I => e i = none)
    (univ.filter (fun i => e i = none)) (by intro i; simp)]
  rfl

/-- The normalized fiber reference law actually has mass zero outside
its finite box; no additional truncation is performed. -/
theorem poisson_fiber_reference_outside {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (e : I → Option ℕ) (z : I → ℕ) (hz : z ∉ poissonCoarseRecordBox μ ν e) :
    (poissonFiberReference hμ hν e).mass z = 0 := by
  have hex : ∃ i, z i ∉ poissonRecordSupport μ ν (e i) := by
    by_contra h
    push_neg at h
    exact hz (Fintype.mem_piFinset.mpr h)
  obtain ⟨i, hi⟩ := hex
  change (∏ i, (poissonRecordReference hμ hν (e i)).mass (z i)) = 0
  apply prod_eq_zero (mem_univ i)
  cases he : e i with
  | none =>
      have hz' : z i ∉ poissonCentral μ ν := by simpa [he, poissonRecordSupport] using hi
      simp [he, poissonRecordReference, poissonCentralLaw, poissonCentralWeight, hz']
  | some n =>
      have hz' : z i ≠ n := by simpa [he, poissonRecordSupport] using hi
      simp [he, poissonRecordReference, natDiracLaw, hz']

/-- The countable event mass is exactly the finite sum over the fiber. -/
theorem poisson_fiber_reference_event {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (e : I → Option ℕ) (E : Set (I → ℕ)) :
    weightedEventMass (poissonFiberReference hμ hν e).mass E =
      ∑ z : poissonFiberValue μ ν e,
        if z.1 ∈ E then (poissonFiberReference hμ hν e).mass z.1 else 0 := by
  unfold weightedEventMass
  rw [tsum_eq_sum (s := poissonCoarseRecordBox μ ν e) (fun z hz => by
    simp only [Set.indicator_apply]
    split_ifs
    · exact poisson_fiber_reference_outside hμ hν e z hz
    · rfl)]
  rw [← Finset.sum_coe_sort]
  simp only [Set.indicator_apply]

/-- List products and products indexed by pivot number have the same
values, including for the empty list. -/
def centralListsEquivFin (μ ν : ℝ) : (js : List ℕ) →
    centralListsValues μ ν js ≃ (Fin js.length → centralValue μ ν)
  | [] => Equiv.ofUnique PUnit (Fin 0 → centralValue μ ν)
  | _ :: js =>
      (Equiv.prodCongr (Equiv.refl _) (centralListsEquivFin μ ν js)).trans
        (Fin.consEquiv (fun _ : Fin (js.length + 1) => centralValue μ ν))

theorem central_lists_equiv_fin_mass (μ ν : ℝ) (js : List ℕ)
    (z : centralListsValues μ ν js) :
    centralListsMass μ ν js z =
      ∏ i, poissonCentralWeight μ ν (centralListsEquivFin μ ν js z i) := by
  induction js with
  | nil => simp [centralListsMass]
  | cons j js ih =>
      change poissonCentralWeight μ ν z.1 * centralListsMass μ ν js z.2 = _
      rw [ih z.2]
      exact (Fin.prod_univ_succ (fun i : Fin (js.length + 1) =>
        poissonCentralWeight μ ν (centralListsEquivFin μ ν (j :: js) z i))).symm

/-- A concrete index bijection distributes all hidden coordinates among
rows and pivot numbers. No random coordinates remain untreated. -/
def poissonFiberRowsEquiv {D : Type} [Fintype D] (μ ν : ℝ)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length)) :
    poissonFiberValue μ ν e ≃ (∀ d, centralListsValues μ ν (js d)) :=
  (poissonFiberRetainedEquiv μ ν e).trans
    ((Equiv.piCongrLeft' (fun _ => centralValue μ ν) κ).trans
      ((Equiv.piCurry (fun d (_ : Fin (js d).length) => centralValue μ ν)).trans
        (Equiv.piCongrRight (fun d => (centralListsEquivFin μ ν (js d)).symm))))

/-- The number of pivots counted in the atom cap equals the actual
number of centrally retained candidates whenever the record comes from the counts. -/
theorem poisson_coarse_record_pivot_count {D : Type} [Fintype D]
    (μ ν : ℝ) (K : Finset I) (z : I → ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate (poissonCoarseRecord μ ν K z) ≃ (Σ d, Fin (js d).length)) :
    retainedCount μ ν K z = ∑ d, (js d).length := by
  rw [retained_count_eq_record]
  have h := Fintype.card_congr κ
  simpa only [hiddenCoordinate, Fintype.card_subtype, Fintype.card_sigma,
    Fintype.card_fin] using h

/-- Under the explicit fiber bijection, the reference mass is literally
the product of all independent central row masses. -/
theorem poisson_fiber_rows_mass {D : Type} [Fintype D]
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 2 ≤ ν)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    (z : poissonFiberValue μ ν e) :
    (poissonFiberReference hμ hν e).mass z.1 =
      centralRowsMass μ ν js (poissonFiberRowsEquiv μ ν e js κ z) := by
  rw [poisson_fiber_retained_mass hμ hν]
  change (∏ i : hiddenCoordinate e,
      poissonCentralWeight μ ν (poissonFiberRetainedEquiv μ ν e z i)) =
    ∏ d, centralListsMass μ ν (js d) (poissonFiberRowsEquiv μ ν e js κ z d)
  simp_rw [central_lists_equiv_fin_mass]
  simp only [poissonFiberRowsEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map,
    Equiv.apply_symm_apply, Equiv.piCurry_apply, Equiv.piCongrLeft'_apply,
    Sigma.curry]
  calc
    _ = ∏ a : (Σ d, Fin (js d).length),
        poissonCentralWeight μ ν (poissonFiberRetainedEquiv μ ν e z (κ.symm a)) :=
      Fintype.prod_equiv κ _ _ (fun i => by simp)
    _ = _ := Fintype.prod_sigma _

/-- Every target condition that follows deterministically from the rows
satisfies the actual joint reference atom bound. No claim about the actual
conditional distribution after learning the remainder is required. -/
theorem poisson_fiber_atom_from_rows {D A : Type} [Fintype D]
    {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    {k L0 H0 ell : ℕ} {gap : ℝ}
    (hsep : ∀ d, (js d).Pairwise (fun j t => j + k < t))
    (hmin : ∀ d j, j ∈ js d → H0 ≤ j)
    (hword : ∀ d j, j ∈ js d → j + L0 ≤ ell)
    (hnum : binaryWeight L0 + 2 * (2 * ν * sqrt μ) * binaryWeight k < 1)
    (hsize : 2 * (2 * ν * sqrt μ) * binaryWeight H0 < gap)
    (hgap : 0 < gap) (a b : D → A → ℝ)
    (hlen : ∀ d c, b d c - a d c ≤ binaryWeight ell)
    (htarget : ∀ d c c', c ≠ c' → b d c + gap ≤ a d c' ∨ b d c' + gap ≤ a d c)
    (σ : D → ℝ) (E : Set (I → ℕ))
    (hE : ∀ z : poissonFiberValue μ ν e, z.1 ∈ E →
      ∀ d, σ d + binaryListsSum μ ν (js d)
        (poissonFiberRowsEquiv μ ν e js κ z d) ∈ ⋃ c, Set.Icc (a d c) (b d c)) :
    weightedEventMass (poissonFiberReference (by linarith : 0 < μ) hν e).mass E ≤
      (2 : ℝ) ^ (-poissonPivotGain μ (∑ d, (js d).length)) := by
  rw [← poisson_pivot_gain_atom (by linarith : 0 < μ), poisson_fiber_reference_event]
  let eqv := poissonFiberRowsEquiv μ ν e js κ
  have hfinite : (∑ z : poissonFiberValue μ ν e,
      if z.1 ∈ E then (poissonFiberReference (by linarith : 0 < μ) hν e).mass z.1 else 0) ≤
    ∑ z : poissonFiberValue μ ν e,
      if ∀ d, σ d + binaryListsSum μ ν (js d) (eqv z d) ∈ ⋃ c, Set.Icc (a d c) (b d c)
      then centralRowsMass μ ν js (eqv z) else 0 := by
    apply sum_le_sum
    intro z _
    by_cases hz : z.1 ∈ E
    · have ht : ∀ d, σ d + binaryListsSum μ ν (js d) (eqv z d) ∈
          ⋃ c, Set.Icc (a d c) (b d c) := hE z hz
      simp only [hz, ht, forall_true_iff, if_true]
      exact le_of_eq (poisson_fiber_rows_mass (by linarith : 0 < μ) hν e js κ z)
    · simp only [hz, if_false]
      split_ifs
      · exact prod_nonneg (fun d _ => central_lists_mass_nonneg (by linarith) hν (js d) (eqv z d))
      · exact le_rfl
  have hreindex := Fintype.sum_equiv eqv
    (fun z => if ∀ d, σ d + binaryListsSum μ ν (js d) (eqv z d) ∈ ⋃ c, Set.Icc (a d c) (b d c)
      then centralRowsMass μ ν js (eqv z) else 0)
    (fun z => if ∀ d, σ d + binaryListsSum μ ν (js d) (z d) ∈ ⋃ c, Set.Icc (a d c) (b d c)
      then centralRowsMass μ ν js z else 0) (fun _ => rfl)
  rw [hreindex] at hfinite
  exact hfinite.trans (central_rows_atom hμ hν js hsep hmin hword
    hnum hsize hgap a b hlen htarget σ)

/-- The joint (word,η) atom bound in the form of Lemma.
`w` is an arbitrary fixed remainder value. The theorem conditions the
original law neither on W nor on any assumed independence.
The arithmetic data still to be supplied are an index bijection and
the deterministic implication from a word atom to the row targets.
-/
theorem poisson_coarse_record_atom_from_rows {D A : Type} [Fintype D]
    {W B : Type*} [DecidableEq B]
    {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (K : Finset I) (X : W → (I → ℕ) → B) (w : W) (x : B)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    {k L0 H0 ell : ℕ} {gap : ℝ}
    (hsep : ∀ d, (js d).Pairwise (fun j t => j + k < t))
    (hmin : ∀ d j, j ∈ js d → H0 ≤ j)
    (hword : ∀ d j, j ∈ js d → j + L0 ≤ ell)
    (hnum : binaryWeight L0 + 2 * (2 * ν * sqrt μ) * binaryWeight k < 1)
    (hsize : 2 * (2 * ν * sqrt μ) * binaryWeight H0 < gap)
    (hgap : 0 < gap) (a b : D → A → ℝ)
    (hlen : ∀ d c, b d c - a d c ≤ binaryWeight ell)
    (htarget : ∀ d c c', c ≠ c' → b d c + gap ≤ a d c' ∨ b d c' + gap ≤ a d c)
    (σ : D → ℝ)
    (hX : ∀ z : poissonFiberValue μ ν e, X w z.1 = x →
      ∀ d, σ d + binaryListsSum μ ν (js d)
        (poissonFiberRowsEquiv μ ν e js κ z d) ∈ ⋃ c, Set.Icc (a d c) (b d c)) :
    weightedEventMass (poissonReferenceProduct (I := I) μ (by linarith)).mass
      {z | X w z = x ∧ poissonCoarseRecord μ ν K z = e} ≤
    weightedEventMass (poissonReferenceProduct (I := I) μ (by linarith)).mass
      {z | poissonCoarseRecord μ ν K z = e} *
        (2 : ℝ) ^ (-poissonRecordGain μ e) := by
  have hP : Fintype.card (hiddenCoordinate e) = ∑ d, (js d).length := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr κ
  rw [poissonRecordGain, hP]
  apply poisson_coarse_record_atom_of_reference (by linarith : 0 < μ) hν K X w x e
  exact poisson_fiber_atom_from_rows hμ hν e js κ hsep hmin hword hnum hsize
    hgap a b hlen htarget σ {z | X w z = x} hX

set_option pp.proofs false in
#print poisson_fiber_retained_mass
#print axioms poisson_fiber_retained_mass
set_option pp.proofs false in
#print poisson_fiber_rows_mass
#print axioms poisson_fiber_rows_mass
set_option pp.proofs false in
#print poisson_coarse_record_pivot_count
#print axioms poisson_coarse_record_pivot_count
set_option pp.proofs false in
#print poisson_fiber_atom_from_rows
#print axioms poisson_fiber_atom_from_rows
set_option pp.proofs false in
#print poisson_coarse_record_atom_from_rows
#print axioms poisson_coarse_record_atom_from_rows

end LambertDigits.Foundations.Entropy
end
end PoissonExample_005

section PoissonExample_006

/-!
# The concrete bijection from retained candidates to model coordinates

The candidate index set consists of pairs (row, actual position). Its
offset map is injective on this set. For each admissible record fiber,
exactly the candidates that remain central are listed in each row. This
constructs the index bijection used in the fiber and row assembly, with
an explicit evaluation formula for each original model offset.
-/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy

set_option backward.isDefEq.respectTransparency false

variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]

/-- A hidden entry of an admissible record was an actual candidate. -/
theorem poisson_coarse_record_none_mem {μ ν : ℝ} (K : Finset I) (e : I → Option ℕ)
    (he : poissonCoarseRecordAdmissible μ ν K e) (i : I) (hi : e i = none) : i ∈ K := by
  have h := he i
  simpa only [hi, poissonRecordAdmissible] using h

/-- The map from each retained list index to its original offset. -/
def retainedPivotOffset (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (e : I → Option ℕ) (js : D → List ℕ)
    (hlist : ∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none) :
    (Σ d, Fin (js d).length) → hiddenCoordinate e :=
  fun a => ⟨offset (a.1, (js a.1).get a.2),
    ((hlist a.1 ((js a.1).get a.2)).mp (List.get_mem _ _)).2⟩

theorem retainedPivotOffset_injective (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (hoffset : Set.InjOn offset (↑P : Set (D × ℕ)))
    (e : I → Option ℕ) (js : D → List ℕ)
    (hlist : ∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none)
    (hnodup : ∀ d, (js d).Nodup) :
    Function.Injective (retainedPivotOffset P offset e js hlist) := by
  rintro ⟨d, i⟩ ⟨d', i'⟩ h
  have hval : offset (d, (js d).get i) = offset (d', (js d').get i') :=
    congrArg Subtype.val h
  have hp : (d, (js d).get i) ∈ P :=
    ((hlist d _).mp (List.get_mem _ _)).1
  have hp' : (d', (js d').get i') ∈ P :=
    ((hlist d' _).mp (List.get_mem _ _)).1
  have hpair := hoffset hp hp' hval
  have hd : d = d' := congrArg Prod.fst hpair
  subst d'
  have hi : (js d).get i = (js d).get i' := congrArg Prod.snd hpair
  have hii : i = i' := (hnodup d).get_inj_iff.mp hi
  subst i'
  rfl

theorem retainedPivotOffset_surjective (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (e : I → Option ℕ)
    (hnone : ∀ i, e i = none → i ∈ P.image offset)
    (js : D → List ℕ)
    (hlist : ∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none) :
    Function.Surjective (retainedPivotOffset P offset e js hlist) := by
  intro i
  obtain ⟨⟨d, j⟩, hp, hoff⟩ := mem_image.mp (hnone i.1 i.2)
  have hj : j ∈ js d := (hlist d j).mpr ⟨hp, by rw [hoff]; exact i.2⟩
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp hj
  refine ⟨⟨d, a⟩, ?_⟩
  apply Subtype.ext
  change offset (d, (js d).get a) = i.1
  rw [ha, hoff]

/-- The bijection needed for the fiber and row assembly is constructed from
the actual candidate index set and its injective original offsets. -/
def poissonPivotIndexEquiv (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (hoffset : Set.InjOn offset (↑P : Set (D × ℕ)))
    (e : I → Option ℕ) (hnone : ∀ i, e i = none → i ∈ P.image offset)
    (js : D → List ℕ)
    (hlist : ∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none)
    (hnodup : ∀ d, (js d).Nodup) :
    hiddenCoordinate e ≃ (Σ d, Fin (js d).length) :=
  (Equiv.ofBijective (retainedPivotOffset P offset e js hlist)
    ⟨retainedPivotOffset_injective P offset hoffset e js hlist hnodup,
      retainedPivotOffset_surjective P offset e hnone js hlist⟩).symm

theorem poissonPivotIndexEquiv_symm_apply (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (hoffset : Set.InjOn offset (↑P : Set (D × ℕ)))
    (e : I → Option ℕ) (hnone : ∀ i, e i = none → i ∈ P.image offset)
    (js : D → List ℕ)
    (hlist : ∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none)
    (hnodup : ∀ d, (js d).Nodup) (d : D) (i : Fin (js d).length) :
    ((poissonPivotIndexEquiv P offset hoffset e hnone js hlist hnodup).symm ⟨d, i⟩).1 =
      offset (d, (js d).get i) := rfl

/-- The list convolution uses exactly the binary weights of the
natural-number positions actually listed. -/
theorem binary_lists_sum_eq_sum_fin (μ ν : ℝ) (js : List ℕ)
    (z : centralListsValues μ ν js) :
    binaryListsSum μ ν js z =
      ∑ i, binaryWeight (js.get i) * (centralListsEquivFin μ ν js z i : ℕ) := by
  induction js with
  | nil => simp [binaryListsSum]
  | cons j js ih =>
      change binaryWeight j * (z.1 : ℕ) + binaryListsSum μ ν js z.2 = _
      rw [ih z.2]
      exact (Fin.sum_univ_succ (fun i : Fin (js.length + 1) =>
        binaryWeight ((j :: js).get i) *
          (centralListsEquivFin μ ν (j :: js) z i : ℕ))).symm

theorem poisson_fiber_rows_coordinate {μ ν : ℝ} (e : I → Option ℕ)
    (js : D → List ℕ) (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    (z : poissonFiberValue μ ν e) (d : D) (i : Fin (js d).length) :
    (centralListsEquivFin μ ν (js d) (poissonFiberRowsEquiv μ ν e js κ z d) i : ℕ) =
      z.1 (κ.symm ⟨d, i⟩).1 := by
  simp only [poissonFiberRowsEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map,
    Equiv.apply_symm_apply, Equiv.piCurry_apply, Equiv.piCongrLeft'_apply, Sigma.curry]
  rfl

/-- The sums in the established atom bound are the actual binary sums
of the original model coordinates, with no substitute variables. -/
theorem poisson_fiber_row_eq_model_sum {μ ν : ℝ}
    (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (hoffset : Set.InjOn offset (↑P : Set (D × ℕ)))
    (e : I → Option ℕ) (hnone : ∀ i, e i = none → i ∈ P.image offset)
    (js : D → List ℕ)
    (hlist : ∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none)
    (hnodup : ∀ d, (js d).Nodup)
    (z : poissonFiberValue μ ν e) (d : D) :
    binaryListsSum μ ν (js d)
      (poissonFiberRowsEquiv μ ν e js
        (poissonPivotIndexEquiv P offset hoffset e hnone js hlist hnodup) z d) =
      ∑ i, binaryWeight ((js d).get i) * (z.1 (offset (d, (js d).get i)) : ℝ) := by
  rw [binary_lists_sum_eq_sum_fin]
  apply sum_congr rfl
  intro i _
  rw [poisson_fiber_rows_coordinate, poissonPivotIndexEquiv_symm_apply]

/-- Joint atom bound from the actual candidate index set. The index
bijection and product distribution are no longer assumptions here.
`hX` is solely the deterministic implication of the word atom
for the actual original model coordinates. -/
theorem poisson_candidates_atom {A W B : Type} [DecidableEq B]
    {μ ν : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (hoffset : Set.InjOn offset (↑P : Set (D × ℕ)))
    (X : W → (I → ℕ) → B) (w : W) (x : B)
    (e : I → Option ℕ) (he : poissonCoarseRecordAdmissible μ ν (P.image offset) e)
    (js : D → List ℕ)
    (hlist : ∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none)
    (hnodup : ∀ d, (js d).Nodup)
    {k L0 H0 ell : ℕ} {gap : ℝ}
    (hsep : ∀ d, (js d).Pairwise (fun j t => j + k < t))
    (hmin : ∀ d j, j ∈ js d → H0 ≤ j)
    (hword : ∀ d j, j ∈ js d → j + L0 ≤ ell)
    (hnum : binaryWeight L0 + 2 * (2 * ν * sqrt μ) * binaryWeight k < 1)
    (hsize : 2 * (2 * ν * sqrt μ) * binaryWeight H0 < gap)
    (hgap : 0 < gap) (a b : D → A → ℝ)
    (hlen : ∀ d c, b d c - a d c ≤ binaryWeight ell)
    (htarget : ∀ d c c', c ≠ c' → b d c + gap ≤ a d c' ∨ b d c' + gap ≤ a d c)
    (σ : D → ℝ)
    (hX : ∀ z : poissonFiberValue μ ν e, X w z.1 = x →
      ∀ d, σ d + (∑ i, binaryWeight ((js d).get i) *
        (z.1 (offset (d, (js d).get i)) : ℝ)) ∈ ⋃ c, Set.Icc (a d c) (b d c)) :
    LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass (poissonReferenceProduct (I := I) μ (by linarith)).mass
      {z | X w z = x ∧ poissonCoarseRecord μ ν (P.image offset) z = e} ≤
    LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass (poissonReferenceProduct (I := I) μ (by linarith)).mass
      {z | poissonCoarseRecord μ ν (P.image offset) z = e} *
        (2 : ℝ) ^ (-poissonRecordGain μ e) := by
  have hnone : ∀ i, e i = none → i ∈ P.image offset :=
    fun i hi => poisson_coarse_record_none_mem (P.image offset) e he i hi
  let κ := poissonPivotIndexEquiv P offset hoffset e hnone js hlist hnodup
  apply poisson_coarse_record_atom_from_rows hμ hν (P.image offset) X w x e js κ
    hsep hmin hword hnum hsize hgap a b hlen htarget σ
  intro z hz d
  change σ d + binaryListsSum μ ν (js d)
    (poissonFiberRowsEquiv μ ν e js
      (poissonPivotIndexEquiv P offset hoffset e hnone js hlist hnodup) z d) ∈ _
  rw [poisson_fiber_row_eq_model_sum]
  exact hX z hz d

set_option pp.proofs false in
#print poissonPivotIndexEquiv_symm_apply
#print axioms poissonPivotIndexEquiv_symm_apply
set_option pp.proofs false in
#print poisson_fiber_row_eq_model_sum
#print axioms poisson_fiber_row_eq_model_sum
set_option pp.proofs false in
#print poisson_candidates_atom
#print axioms poisson_candidates_atom

end LambertDigits.Foundations.Entropy
end
end PoissonExample_006

section PoissonExample_007

/-!
# Explicit numerical pivot conditions for the paper parameters

k = ceil(log₂(ν√μ)) + L₀ and H₀ = ceil(4lam/log 2) satisfy the
geometric conditions under simple numerical hypotheses.
The parameter limit theorems are neither assumed nor reconstructed here;
they only need to give eventually L₀≥3, lam≥1, ν≤lam, and μ≤lam².
-/

noncomputable section
open Real

namespace LambertDigits.Foundations.Entropy

set_option backward.isDefEq.respectTransparency false

theorem poisson_logarithmic_scale {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (L0 : ℕ) :
    ν * sqrt μ * binaryWeight (⌈logb 2 (ν * sqrt μ)⌉₊ + L0) ≤
      binaryWeight L0 := by
  have ht : 0 < ν * sqrt μ := mul_pos hν (sqrt_pos.mpr hμ)
  have hpow : ν * sqrt μ ≤ (2 : ℝ) ^ ⌈logb 2 (ν * sqrt μ)⌉₊ := by
    have h := (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) ht).mp
      (Nat.le_ceil (logb 2 (ν * sqrt μ)))
    simpa only [rpow_natCast] using h
  have hquot : (ν * sqrt μ) / (2 : ℝ) ^ ⌈logb 2 (ν * sqrt μ)⌉₊ ≤ 1 :=
    (div_le_one (by positivity)).mpr hpow
  calc
    _ = ((ν * sqrt μ) / (2 : ℝ) ^ ⌈logb 2 (ν * sqrt μ)⌉₊) * binaryWeight L0 := by
      unfold binaryWeight
      rw [pow_add]
      ring
    _ ≤ 1 * binaryWeight L0 :=
      mul_le_mul_of_nonneg_right hquot (binary_weight_pos L0).le
    _ = binaryWeight L0 := one_mul _

/-- The concrete choice of k costs at most 5·2⁻ᴸ⁰; for L₀≥3,
the strict single-pivot condition already holds. -/
theorem poisson_k_paper_numerics {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    {L0 : ℕ} (hL0 : 3 ≤ L0) :
    binaryWeight L0 + 2 * (2 * ν * sqrt μ) *
      binaryWeight (⌈logb 2 (ν * sqrt μ)⌉₊ + L0) < 1 := by
  have hs := poisson_logarithmic_scale hμ hν L0
  have hsmall : binaryWeight L0 ≤ (1 / 8 : ℝ) := by
    have h := binary_weight_antitone hL0
    norm_num [binaryWeight] at h ⊢
    exact h
  nlinarith

/-- An elementary exponential bound, with no asymptotic input. -/
theorem exp_four_ge_sixteen_square {lam : ℝ} (hlam : 0 ≤ lam) :
    16 * lam ^ 2 ≤ exp (4 * lam) := by
  have h1 : lam + 1 ≤ exp lam := add_one_le_exp lam
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ lam + 1) h1 2
  have h2 : 4 * lam ≤ (exp lam) ^ 2 := by
    nlinarith [sq_nonneg (lam - 1)]
  have hsq2 := pow_le_pow_left₀ (by linarith : 0 ≤ 4 * lam) h2 2
  have he : exp (4 * lam) = (exp lam) ^ 4 := by
    simpa only [Nat.cast_ofNat] using exp_nat_mul lam 4
  rw [he]
  nlinarith

/-- Rounding the paper boundary up to a natural number gives the actual
binary power bound, with the factor log 2 explicitly retained. -/
theorem poisson_h0_power (lam : ℝ) :
    exp (4 * lam) ≤ (2 : ℝ) ^ ⌈4 * lam / log 2⌉₊ := by
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hc := Nat.le_ceil (4 * lam / log 2)
  have hmul : 4 * lam ≤ log 2 * (⌈4 * lam / log 2⌉₊ : ℝ) := by
    have h := (div_le_iff₀ hl).mp hc
    nlinarith
  have he : (2 : ℝ) ^ ⌈4 * lam / log 2⌉₊ =
      exp (log 2 * (⌈4 * lam / log 2⌉₊ : ℝ)) := by
    rw [← rpow_natCast (2 : ℝ) ⌈4 * lam / log 2⌉₊,
      rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [he]
  exact exp_le_exp.mpr hmul

/-- For the paper choice of H₀, eventual bounds ν≤lam and μ≤lam² suffice.
The total pivot width is then smaller than the fixed periodic cell gap 1/2. -/
theorem poisson_h0_paper_numerics {μ ν lam : ℝ} (hlam : 1 ≤ lam)
    (hν : ν ≤ lam) (hμ : μ ≤ lam ^ 2) :
    2 * (2 * ν * sqrt μ) * binaryWeight ⌈4 * lam / log 2⌉₊ < 1 / 2 := by
  have hlampos : 0 < lam := by linarith
  have hs : sqrt μ ≤ lam := (sqrt_le_iff).mpr ⟨hlampos.le, hμ⟩
  have hm : ν * sqrt μ ≤ lam ^ 2 := by
    have h := mul_le_mul hν hs (sqrt_nonneg μ) hlampos.le
    nlinarith
  have hp : 16 * lam ^ 2 ≤ (2 : ℝ) ^ ⌈4 * lam / log 2⌉₊ :=
    (exp_four_ge_sixteen_square hlampos.le).trans (poisson_h0_power lam)
  have he : 2 * (2 * ν * sqrt μ) * binaryWeight ⌈4 * lam / log 2⌉₊ =
      (4 * (ν * sqrt μ)) / (2 : ℝ) ^ ⌈4 * lam / log 2⌉₊ := by
    unfold binaryWeight
    ring
  rw [he]
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [sq_pos_of_pos hlampos]

set_option pp.proofs false in
#print poisson_k_paper_numerics
#print axioms poisson_k_paper_numerics
set_option pp.proofs false in
#print poisson_h0_paper_numerics
#print axioms poisson_h0_paper_numerics

end LambertDigits.Foundations.Entropy
end
end PoissonExample_007

section PoissonExample_008

/-!
# Actual binary word cells of the affine Poisson rows

The word codes are explicitly the natural-number floor values of
2^ell * fract(x). Their preimages lie in the actual periodic intervals
of the local atom bound. On every η-fiber, all revealed counts are
absorbed into a fixed translation; the remaining sum consists exactly
of the retained binary pivots.
-/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Entropy

set_option backward.isDefEq.respectTransparency false

def binaryModelWord (ell : ℕ) (x : ℝ) : ℕ :=
  ⌊(2 : ℝ) ^ ell * Int.fract x⌋₊

def binaryCellLeft (ell c : ℕ) (m : ℤ) : ℝ :=
  (m : ℝ) + (c : ℝ) * binaryWeight ell

def binaryCellRight (ell c : ℕ) (m : ℤ) : ℝ :=
  (m : ℝ) + ((c : ℝ) + 1) * binaryWeight ell

theorem binary_cell_width (ell c : ℕ) (m : ℤ) :
    binaryCellRight ell c m - binaryCellLeft ell c m = binaryWeight ell := by
  unfold binaryCellRight binaryCellLeft
  ring

theorem binary_cells_separated {ell : ℕ} (hell : 1 ≤ ell) (c : ℕ) (m n : ℤ)
    (hmn : m ≠ n) :
    binaryCellRight ell c m + 1 / 2 ≤ binaryCellLeft ell c n ∨
      binaryCellRight ell c n + 1 / 2 ≤ binaryCellLeft ell c m := by
  have hdelta : binaryWeight ell ≤ (1 / 2 : ℝ) := by
    simpa only [binaryWeight, pow_one] using binary_weight_antitone hell
  rcases lt_or_gt_of_ne hmn with hmn | hnm
  · left
    have hi : m + 1 ≤ n := by omega
    have hr : (m : ℝ) + 1 ≤ n := by exact_mod_cast hi
    unfold binaryCellRight binaryCellLeft
    nlinarith
  · right
    have hi : n + 1 ≤ m := by omega
    have hr : (n : ℝ) + 1 ≤ m := by exact_mod_cast hi
    unfold binaryCellRight binaryCellLeft
    nlinarith

/-- An actual floor-and-fractional-part word code lies in its periodic cell.
The closed upper bound is sufficient for the tower. -/
theorem binary_model_word_mem_cells (ell c : ℕ) (x : ℝ)
    (hx : binaryModelWord ell x = c) :
    x ∈ ⋃ m : ℤ, Set.Icc (binaryCellLeft ell c m) (binaryCellRight ell c m) := by
  have hA : 0 < (2 : ℝ) ^ ell := by positivity
  have hnn : 0 ≤ (2 : ℝ) ^ ell * Int.fract x :=
    mul_nonneg hA.le (Int.fract_nonneg x)
  have hcell : (c : ℝ) ≤ (2 : ℝ) ^ ell * Int.fract x ∧
      (2 : ℝ) ^ ell * Int.fract x < (c : ℝ) + 1 :=
    (Nat.floor_eq_iff hnn).mp hx
  have hlo : (c : ℝ) / (2 : ℝ) ^ ell ≤ Int.fract x :=
    (div_le_iff₀ hA).mpr (by nlinarith [hcell.1])
  have hhi : Int.fract x ≤ ((c : ℝ) + 1) / (2 : ℝ) ^ ell :=
    (le_div_iff₀ hA).mpr (by nlinarith [hcell.2])
  have hfract : (⌊x⌋ : ℝ) + Int.fract x = x := by
    unfold Int.fract
    ring
  apply Set.mem_iUnion.mpr
  refine ⟨⌊x⌋, ?_⟩
  simp only [Set.mem_Icc, binaryCellLeft, binaryCellRight, binaryWeight,
    div_eq_mul_inv, one_mul] at hlo hhi ⊢
  constructor <;> linarith

variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]

def poissonRecordTranslation {W : Type} (V : W → D → ℝ) (c : D → I → ℝ)
    (w : W) (e : I → Option ℕ) (d : D) : ℝ :=
  V w d + ∑ i, c d i * ((e i).getD 0 : ℕ)

def linearPoissonWords {W : Type} (ell : ℕ) (V : W → D → ℝ)
    (c : D → I → ℝ) (w : W) (z : I → ℕ) : D → ℕ :=
  fun d => binaryModelWord ell (V w d + ∑ i, c d i * (z i : ℝ))

/-- The revealed coordinates of the actual fiber give a fixed translation.
No probability is used in this step. -/
theorem poisson_fiber_linear_decomposition {μ ν : ℝ} (e : I → Option ℕ)
    (z : poissonFiberValue μ ν e) (V : ℝ) (c : I → ℝ) :
    V + ∑ i, c i * (z.1 i : ℝ) =
      (V + ∑ i, c i * ((e i).getD 0 : ℕ)) +
        ∑ i : hiddenCoordinate e, c i.1 * (z.1 i.1 : ℝ) := by
  have hcoord (i : I) : c i * (z.1 i : ℝ) =
      c i * ((e i).getD 0 : ℕ) + (if e i = none then c i * (z.1 i : ℝ) else 0) := by
    cases he : e i with
    | none => simp [he]
    | some n =>
        have hz := Fintype.mem_piFinset.mp z.2 i
        have hz' : z.1 i = n := by simpa only [he, poissonRecordSupport, mem_singleton] using hz
        simp [he, hz']
  have hrestricted : (∑ i, if e i = none then c i * (z.1 i : ℝ) else 0) =
      ∑ i : hiddenCoordinate e, c i.1 * (z.1 i.1 : ℝ) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (univ.filter (fun i => e i = none)) (by intro i; simp) _
  calc
    _ = V + ∑ i, (c i * ((e i).getD 0 : ℕ) +
        (if e i = none then c i * (z.1 i : ℝ) else 0)) := by
      congr 1
      exact sum_congr rfl (fun i _ => hcoord i)
    _ = _ := by rw [sum_add_distrib, hrestricted]; ring

/-- Unshared pivots occur only in their own row, with the correct binary
coefficient. The corresponding sum identity follows from the explicit
index bijection. -/
theorem poisson_fiber_retained_sum {μ ν : ℝ} (e : I → Option ℕ)
    (js : D → List ℕ) (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    (c : D → I → ℝ)
    (hc : ∀ d d' (i : Fin (js d').length),
      c d (κ.symm ⟨d', i⟩).1 = if d' = d then binaryWeight ((js d').get i) else 0)
    (z : poissonFiberValue μ ν e) (d : D) :
    (∑ i : hiddenCoordinate e, c d i.1 * (z.1 i.1 : ℝ)) =
      binaryListsSum μ ν (js d) (poissonFiberRowsEquiv μ ν e js κ z d) := by
  calc
    _ = ∑ a : Σ d', Fin (js d').length,
        c d (κ.symm a).1 * (z.1 (κ.symm a).1 : ℝ) :=
      Fintype.sum_equiv κ _ _ (fun i => by simp)
    _ = ∑ d', ∑ i : Fin (js d').length,
        c d (κ.symm ⟨d', i⟩).1 * (z.1 (κ.symm ⟨d', i⟩).1 : ℝ) :=
      Fintype.sum_sigma _
    _ = ∑ i : Fin (js d).length,
        binaryWeight ((js d).get i) * (z.1 (κ.symm ⟨d, i⟩).1 : ℝ) := by
      rw [Finset.sum_eq_single d]
      · apply sum_congr rfl
        intro i _
        rw [hc]
        simp only [if_true]
      · intro d' _ hne
        apply sum_eq_zero
        intro i _
        rw [hc, if_neg hne, zero_mul]
      · intro hd
        exact False.elim (hd (mem_univ d))
    _ = _ := by
      rw [binary_lists_sum_eq_sum_fin]
      apply sum_congr rfl
      intro i _
      rw [poisson_fiber_rows_coordinate]

/-- On the actual η-fiber, the whole affine model row equals the fixed
record translation plus the previously checked pivot-row sum. -/
theorem poisson_fiber_affine_row {W : Type} {μ ν : ℝ}
    (V : W → D → ℝ) (c : D → I → ℝ) (w : W)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    (hc : ∀ d d' (i : Fin (js d').length),
      c d (κ.symm ⟨d', i⟩).1 = if d' = d then binaryWeight ((js d').get i) else 0)
    (z : poissonFiberValue μ ν e) (d : D) :
    V w d + ∑ i, c d i * (z.1 i : ℝ) =
      poissonRecordTranslation V c w e d +
        binaryListsSum μ ν (js d) (poissonFiberRowsEquiv μ ν e js κ z d) := by
  rw [poisson_fiber_linear_decomposition e z (V w d) (c d),
    poisson_fiber_retained_sum e js κ c hc z d]
  rfl

/-- Actual joint word-and-record atom bound for affine binary model rows.
The word cells, their separation, the fixed translation, and the reference
factorization are established here; only the concrete geometric coefficient
and position data remain in the theorem statement. -/
theorem poisson_linear_word_atom {W : Type} {μ ν : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (K : Finset I)
    (V : W → D → ℝ) (c : D → I → ℝ) (w : W) (x : D → ℕ)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    (hc : ∀ d d' (i : Fin (js d').length),
      c d (κ.symm ⟨d', i⟩).1 = if d' = d then binaryWeight ((js d').get i) else 0)
    {k L0 H0 ell : ℕ} (hell : 1 ≤ ell)
    (hsep : ∀ d, (js d).Pairwise (fun j t => j + k < t))
    (hmin : ∀ d j, j ∈ js d → H0 ≤ j)
    (hword : ∀ d j, j ∈ js d → j + L0 ≤ ell)
    (hnum : binaryWeight L0 + 2 * (2 * ν * sqrt μ) * binaryWeight k < 1)
    (hsize : 2 * (2 * ν * sqrt μ) * binaryWeight H0 < 1 / 2) :
    LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass (poissonReferenceProduct (I := I) μ (by linarith)).mass
      {z | linearPoissonWords ell V c w z = x ∧ poissonCoarseRecord μ ν K z = e} ≤
    LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass (poissonReferenceProduct (I := I) μ (by linarith)).mass
      {z | poissonCoarseRecord μ ν K z = e} * (2 : ℝ) ^ (-poissonRecordGain μ e) := by
  apply poisson_coarse_record_atom_from_rows hμ hν K (linearPoissonWords ell V c) w x e js κ
    hsep hmin hword hnum hsize (by norm_num : (0 : ℝ) < 1 / 2)
    (fun d => binaryCellLeft ell (x d)) (fun d => binaryCellRight ell (x d))
    (fun d m => (binary_cell_width ell (x d) m).le)
    (fun d => binary_cells_separated hell (x d)) (poissonRecordTranslation V c w e)
  intro z hz d
  apply binary_model_word_mem_cells
  have hwordcode := congrFun hz d
  change binaryModelWord ell (V w d + ∑ i, c d i * (z.1 i : ℝ)) = x d at hwordcode
  rwa [poisson_fiber_affine_row V c w e js κ hc z d] at hwordcode

set_option pp.proofs false in
#print binary_model_word_mem_cells
#print axioms binary_model_word_mem_cells
set_option pp.proofs false in
#print poisson_fiber_affine_row
#print axioms poisson_fiber_affine_row
set_option pp.proofs false in
#print poisson_linear_word_atom
#print axioms poisson_linear_word_atom

end LambertDigits.Foundations.Entropy
end
end PoissonExample_008
