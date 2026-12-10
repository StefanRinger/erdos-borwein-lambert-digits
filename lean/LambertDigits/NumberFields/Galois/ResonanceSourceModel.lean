import LambertDigits.NumberFields.Galois.ResonanceCoupling
import LambertDigits.NumberFields.Galois.ResonanceMean
import LambertDigits.Additive.Model.TameModelLaws
import LambertDigits.Arithmetic.Model.PoissonTail

/-!
# The actual active source Poisson model

The sieve coupling is lifted back to the original n through the existing
fiber lift. The entire independent Poisson field remains unchanged;
only the capped remainder is set to zero at unread positions.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology

namespace LambertDigits.NumberFields.Galois.ActiveSourceModel
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open LambertDigits.Additive.Model.TameModel

def activePrimeCount (P₀ : Set ℕ) (Y : ℝ) (n v : ℕ) : ℕ :=
  ((activePrimes P₀ Y).filter (fun p => p ∣ n + v)).card

def rest (P₀ : Set ℕ) (Y : ℝ) (n v : ℕ) : ℕ :=
  min (w Y) (((n + v).primeFactors.filter
    (fun p => p ∈ P₀ ∧ windowUpper Y < (p : ℝ))).card)

structure Coupling (P₀ : Set ℕ) (C : ℕ) (Y : ℝ) (s : Fin (Q Y)) where
  count : ModelImport.CountCoupling (N Y) (lambda Y) (Q Y)
    (LambertDigits.Additive.Model.TameParameters.candidates C Y) (activePrimes P₀ Y) s
  lift : UniformFiberLift (classSample Y s)
    (fun n (v : LambertDigits.Additive.Model.TameParameters.Offset C Y) => activePrimeCount P₀ Y n v.val)
    count.law

abbrev Coupling.law {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) := K.lift.law

/-- This is a genuine source coupling, not just a coupling of count vectors. -/
def fromCounters (P₀ : Set ℕ) (C : ℕ) (Y : ℝ) (s : Fin (Q Y))
    (hN : 2 * (Q Y : ℝ) ≤ N Y)
    (Z : ModelImport.CountCoupling (N Y) (lambda Y) (Q Y)
      (LambertDigits.Additive.Model.TameParameters.candidates C Y) (activePrimes P₀ Y) s) :
    Coupling P₀ C Y s where
  count := Z
  lift := uniformFiberLift (classSample Y s) (class_sample_nonempty Y s hN)
    (fun n (v : LambertDigits.Additive.Model.TameParameters.Offset C Y) => activePrimeCount P₀ Y n v.val) Z.law (by
      intro v
      change (∑' z, Z.law.mass (v, z)) =
        (fiberCount (classSample Y s)
          (ModelImport.count (LambertDigits.Additive.Model.TameParameters.candidates C Y)
            (activePrimes P₀ Y)) v : ℝ) / (classSample Y s).card
      calc
        _ = ((ModelImport.countFiber (N Y) (Q Y)
          (LambertDigits.Additive.Model.TameParameters.candidates C Y) (activePrimes P₀ Y) s v).card : ℝ) /
          (ModelImport.probe (N Y) (Q Y) s).card := Z.arith_marginal v
        _ = _ := by
          rw [ModelImport.sample_paper_eq_class_sample]
          congr 2
          unfold ModelImport.countFiber fiberCount
          rw [ModelImport.sample_paper_eq_class_sample]
          congr 1
          ext n
          simp only [Finset.mem_filter])

theorem Coupling.arith_marginal {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (n : ℕ) :
    (∑' z, K.law.mass (n, z)) = sampleWeight Y s n := by
  simpa only [sampleWeight, one_div] using K.lift.firstMarginalDistribution n

theorem Coupling.poisson_marginal {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (z : LambertDigits.Additive.Model.TameParameters.Offset C Y → ℕ) :
    (∑' n, K.law.mass (n, z)) =
      ∏ v : LambertDigits.Additive.Model.TameParameters.Offset C Y, poissonMass (mean P₀ Y) (z v) :=
  (K.lift.second_marginal_distribution z).trans (K.count.poisson_marginal z)

/-- One global discrepancy event, with no extra factor for the number of sites. -/
theorem Coupling.error {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) :
    (∑' nz, if (fun v : LambertDigits.Additive.Model.TameParameters.Offset C Y =>
      activePrimeCount P₀ Y nz.1 v.val) ≠ nz.2 then K.law.mass nz else 0) ≤ 4 / lambda Y ^ 4 := by
  change (∑' nz, if (fun v : LambertDigits.Additive.Model.TameParameters.Offset C Y =>
    activePrimeCount P₀ Y nz.1 v.val) ≠ nz.2 then K.lift.law.mass nz else 0) ≤ _
  have he : (∑' nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y → ℕ),
      if (fun v => activePrimeCount P₀ Y nz.1 v.val) ≠ nz.2 then K.lift.law.mass nz else 0) =
      ∑' az, if az.1 ≠ az.2 then K.count.law.mass az else 0 := by
    convert K.lift.discrepancy_sum_equal using 1
    · apply tsum_congr
      intro nz
      by_cases h : (fun v : LambertDigits.Additive.Model.TameParameters.Offset C Y => activePrimeCount P₀ Y nz.1 v.val) = nz.2
      · simp [h]
      · simp [h]
    · apply tsum_congr
      intro az
      by_cases h : az.1 = az.2 <;> simp [h]
  apply he.trans_le
  convert K.count.error using 1
  congr 1
  funext az
  have hp : az.1 ≠ az.2 ↔ ∃ v, az.1 v ≠ az.2 v := by
    constructor
    · intro h
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    · rintro ⟨v, hv⟩ heq
      exact hv (congrFun heq v)
  simp only [hp]

/-- Existence at all sufficiently large real scales, uniformly in the
initial residue. The active set is fixed before the limit. -/
theorem coupling_threshold (P₀ : Set ℕ) (C : ℕ) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ s : Fin (Q Y), Nonempty (Coupling P₀ C Y s) := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hM⟩ := LambertDigits.NumberFields.Galois.lemma26_subset
  obtain ⟨Yp, hYp, hParam⟩ := LambertDigits.Additive.Model.TameParameters.lemma26_parameter_threshold C
  have hready : ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (Q Y), Nonempty (Coupling P₀ C Y s) := by
    filter_upwards [eventually_ge_atTop Yp, N_tendsto.eventually_ge_atTop N₀,
      lambda_tendsto.eventually_ge_atTop xi₀, eventually_four_Q_le_N]
      with Y hY hN hxi hfour
    obtain ⟨hlam, hQ, hQN, hlog, hT, hdiam, hP⟩ := hParam Y hY
    intro s
    obtain ⟨Z⟩ := hM (N Y) (lambda Y) hN hxi hlog (Q Y) hQ hQN
      (LambertDigits.Additive.Model.TameParameters.candidates C Y) (meanPrimes Y) P₀
      hT hdiam hP s
    exact ⟨fromCounters P₀ C Y s (by linarith [Nat.cast_nonneg (α := ℝ) (Q Y)]) Z⟩
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y₁, le_max_left _ _, fun Y hY => hY₁ Y ((le_max_right _ _).trans hY)⟩

/-- The mask depends only on information available before the site is read. -/
def remainderPath (P₀ : Set ℕ) (C : ℕ) (Y : ℝ) (mask : Fin (k C Y) → Prop)
    (n : ℕ) (i : Fin (k C Y)) : ℕ :=
  if mask i then rest P₀ Y n i.val else 0

def shared {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (mask : Fin (k C Y) → Prop) :
    DiscreteDistribution ((Fin (k C Y) → ℕ) × (Fin (k C Y) → ℕ)) :=
  K.law.image (fun nz => (poissonPathEquiv C Y nz.2, remainderPath P₀ C Y mask nz.1))

def poissonMarginal (P₀ : Set ℕ) (C : ℕ) (Y : ℝ) (_i : Fin (k C Y)) :
    DiscreteDistribution ℕ :=
  poissonDistribution (mean P₀ Y) (ModelImport.mean_nonneg _)

theorem shared_z {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (mask : Fin (k C Y) → Prop) (z : Fin (k C Y) → ℕ) :
    (∑' v, (shared K mask).mass (z, v)) =
      ∏ i, (poissonMarginal P₀ C Y i).mass (z i) := by
  calc
    _ = ((shared K mask).image Prod.fst).mass z :=
      (DiscreteDistribution.image_fst_mass _ _).symm
    _ = (K.law.image (fun nz => poissonPathEquiv C Y nz.2)).mass z :=
      DiscreteDistribution.image_composition_mass _ _ _ _
    _ = ((K.law.image Prod.snd).image (poissonPathEquiv C Y)).mass z :=
      (DiscreteDistribution.image_composition_mass _ _ _ _).symm
    _ = (K.law.image Prod.snd).mass ((poissonPathEquiv C Y).symm z) :=
      DiscreteDistribution.image_equiv_mass _ _ _
    _ = ∑' n, K.law.mass (n, (poissonPathEquiv C Y).symm z) :=
      DiscreteDistribution.image_snd_mass _ _
    _ = ∏ v : LambertDigits.Additive.Model.TameParameters.Offset C Y,
        poissonMass (mean P₀ Y) ((poissonPathEquiv C Y).symm z v) := K.poisson_marginal _
    _ = _ := Fintype.prod_equiv (offsetEquiv C Y).symm _ _ (fun _ => rfl)

theorem shared_support {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (mask : Fin (k C Y) → Prop)
    (zv : (Fin (k C Y) → ℕ) × (Fin (k C Y) → ℕ))
    (hzv : (shared K mask).mass zv ≠ 0) (i : Fin (k C Y)) : zv.2 i ≤ w Y := by
  obtain ⟨nz, hnz, hmass⟩ := (DiscreteDistribution.image_mass_ne_zero_iff K.law
    (fun nz => (poissonPathEquiv C Y nz.2, remainderPath P₀ C Y mask nz.1)) zv).mp hzv
  rw [← hnz]
  dsimp only
  unfold remainderPath rest
  split_ifs
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _

/-- The existing exact budget constructor supplies all entropy and
absolute-continuity fields; no independence of the rest is assumed. -/
def budgetData {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (mask : Fin (k C Y) → Prop) : BudgetData (k C Y) :=
  budgetDataFromAdditive (shared K mask) (poissonMarginal P₀ C Y)
    (shared_z K mask) (w Y) (shared_support K mask)

theorem budget_data_raw_ac {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (mask : Fin (k C Y) → Prop)
    (x : Fin (k C Y) → ℕ) (hx : (budgetData K mask).X.mass x ≠ 0)
    (i : Fin (k C Y)) : ((budgetData K mask).q i).mass (x i) ≠ 0 :=
  budget_data_from_additive_raw_ac _ _ (shared_z K mask) x hx i

/-- Rest support inherited from the actual capped source variable. -/
theorem budget_data_w_support {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (mask : Fin (k C Y) → Prop)
    (i : Fin (k C Y)) (j : ℕ) (hj : w Y < j) :
    ((budgetData K mask).W i).mass j = 0 :=
  remainder_law_support _ (shared_support K mask) i j hj

theorem budget_data_w_image {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (mask : Fin (k C Y) → Prop) (i : Fin (k C Y)) (j : ℕ) :
    ((budgetData K mask).W i).mass j =
      (K.law.image (fun nz => remainderPath P₀ C Y mask nz.1 i)).mass j :=
  DiscreteDistribution.image_composition_mass _ _ _ _

/-- Unread sites have a deterministic rest; the independent Poisson
coordinate itself is retained in the original joint law. -/
theorem budget_data_w_unread {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (mask : Fin (k C Y) → Prop)
    (i : Fin (k C Y)) (hi : ¬mask i) (j : ℕ) :
    ((budgetData K mask).W i).mass j = if j = 0 then 1 else 0 := by
  rw [budget_data_w_image]
  have heq : (fun nz : ℕ × (LambertDigits.Additive.Model.TameParameters.Offset C Y → ℕ) =>
      remainderPath P₀ C Y mask nz.1 i) = (fun _ => 0) := by
    funext nz
    simp only [remainderPath, if_neg hi]
  rw [heq]
  by_cases hj : j = 0 <;>
    simpa only [hj, if_true, if_false] using DiscreteDistribution.image_constant K.law 0 j

theorem budget_data_q_atom_le {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (mask : Fin (k C Y) → Prop) (a : ℝ)
    (ha : ∀ z, poissonMass (mean P₀ Y) z ≤ a) (i : Fin (k C Y)) (y : ℕ) :
    ((budgetData K mask).q i).mass y ≤ a :=
  DiscreteDistribution.additions_image_atom_le _ _ a ha y

theorem remainder_path_le (P₀ : Set ℕ) (C : ℕ) (Y : ℝ) (mask : Fin (k C Y) → Prop)
    (n : ℕ) (i : Fin (k C Y)) : remainderPath P₀ C Y mask n i ≤ w Y := by
  unfold remainderPath rest
  split_ifs
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _

theorem Coupling.poisson_image {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (z : Fin (k C Y) → ℕ) :
    (K.law.image (fun nz => poissonPathEquiv C Y nz.2)).mass z =
      ∏ i, (poissonMarginal P₀ C Y i).mass (z i) := by
  calc
    _ = ((shared K (fun _ => False)).image Prod.fst).mass z :=
      (DiscreteDistribution.image_composition_mass _ _ _ _).symm
    _ = ∑' v, (shared K (fun _ => False)).mass (z, v) :=
      DiscreteDistribution.image_fst_mass _ _
    _ = _ := shared_z K (fun _ => False) z

theorem Coupling.poisson_coordinate {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (i : Fin (k C Y)) (j : ℕ) :
    (K.law.image (fun nz => poissonPathEquiv C Y nz.2 i)).mass j =
      poissonMass (mean P₀ Y) j := by
  calc
    _ = ((K.law.image (fun nz => poissonPathEquiv C Y nz.2)).image (fun z => z i)).mass j :=
      (DiscreteDistribution.image_composition_mass _ _ _ _).symm
    _ = ∑' z : Fin (k C Y) → ℕ,
        if z i = j then ∏ v, (poissonMarginal P₀ C Y v).mass (z v) else 0 := by
      rw [DiscreteDistribution.image_mass]
      apply tsum_congr
      intro z
      rw [K.poisson_image]
      split_ifs <;> rfl
    _ = (poissonMarginal P₀ C Y i).mass j := product_coordinate_mass _ _ _
    _ = _ := rfl

theorem Coupling.poissonTail {P₀ : Set ℕ} {C : ℕ} {Y : ℝ} {s : Fin (Q Y)}
    (K : Coupling P₀ C Y s) (i : Fin (k C Y)) (cut : ℕ) :
    K.law.eventMass (fun nz => cut < poissonPathEquiv C Y nz.2 i) ≤
      Real.exp (mean P₀ Y) / (2 : ℝ) ^ cut := by
  rw [← DiscreteDistribution.event_mass_image K.law
    (fun nz => poissonPathEquiv C Y nz.2 i) (fun j => cut < j)]
  simp only [DiscreteDistribution.eventMass, K.poisson_coordinate]
  exact poisson_tail_le (mean_nonneg _ _) cut

#print axioms coupling_threshold
#print axioms shared_z
#print axioms budget_data_raw_ac

end LambertDigits.NumberFields.Galois.ActiveSourceModel
