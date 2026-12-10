import LambertDigits.Resonance.SplitWindows
import LambertDigits.MultiValue.Model.Exponential.PoissonVectorOccupancy
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RawMarginalization

/-! # Conditional products of count vectors on selected physical sites -/

noncomputable section
open Finset Real
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice.SplitPoisson

variable {ι : Type*} [DecidableEq ι] {μ : Fin 2 → ℝ} {D : Parameters}

abbrev Source (ι : Type*) := ι × Fin 2 → ℕ

def vector (x : Source ι) (i : ι) : Counts := fun b => x (i, b)

/-- A card reveals its total only if the first count is in the window. -/
def visible (D : Parameters) (v : Counts) : Option ℕ :=
  if v 0 ∈ window D.p D.m D.L (total v) then some (total v) else none

theorem visible_eq {v : Counts} {z : ℕ} :
    visible D v = some z ↔ v ∈ fibre D.p D.m D.L z := by
  unfold visible
  split
  · simp only [Option.some.injEq, fibre, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h, h ▸ by assumption⟩, And.left⟩
  · simp only [reduceCtorEq, fibre, Set.mem_ofPred_eq, false_iff]
    rintro ⟨rfl, hw⟩
    contradiction

theorem modelCard_eq (h₀ : μ 0 = D.a) (h₁ : μ 1 = D.b) {L₀ : ℕ}
    (hL : (L₀ : ℝ) = D.L) (t r : ℕ) (v : ℤ) (j : ℕ) (u : Counts) :
    modelCard μ t r L₀ v j u = (visible D u).map (cardSize t r v j) := by
  unfold visible modelCard total Parameters.p Parameters.m
  rw [h₀, h₁, hL]
  split <;> rfl

def shape (D : Parameters) (x : Source ι) (i : ι) : Option ℕ := visible D (vector x i)

/-- Unselected sites reveal their full count vectors. -/
def raw (D : Parameters) (S : Source ι → Finset ι) (x : Source ι) :
    (ι → Option ℕ) × (ι → Option Counts) :=
  (shape D x, fun i => if i ∈ S x then none else some (vector x i))

def block (D : Parameters) (A : Finset ι) (x : Source ι) (i : ι) : Set Counts :=
  if i ∈ A then fibre D.p D.m D.L (total (vector x i)) else {vector x i}

/-- Every selected site must have a central eligible total. -/
def Eligible (D : Parameters) (x : Source ι) (i : ι) : Prop :=
  shape D x i = some (total (vector x i)) ∧
    |(total (vector x i) : ℝ) - (D.a + D.b)| ≤ 4 * sqrt (D.a + D.b)

def Determined {γ : Type*} (D : Parameters) (f : Source ι → γ) : Prop :=
  ∀ x y, shape D x = shape D y → f x = f y

variable {S : Source ι → Finset ι}

theorem raw_eq_iff (hS : Determined D S) {x y : Source ι}
    (hE : ∀ i ∈ S x, Eligible D x i) :
    raw D S y = raw D S x ↔ ∀ i, vector y i ∈ block D (S x) x i := by
  constructor
  · intro h i
    have hsh : shape D y = shape D x := congrArg Prod.fst h
    have hsel := hS y x hsh
    unfold block
    split
    · next hi => exact visible_eq.mp ((congrFun hsh i).trans (hE i hi).1)
    · next hi =>
      have he := congrFun (congrArg Prod.snd h) i
      simpa only [raw, hsel, hi, ↓reduceIte, Option.some.injEq, Set.mem_singleton_iff] using he
  · intro h
    have hs : shape D y = shape D x := by
      funext i
      have hi := h i
      by_cases hmem : i ∈ S x
      · rw [(hE i hmem).1]
        exact visible_eq.mpr (by simpa only [block, hmem, ↓reduceIte] using hi)
      · have he : vector y i = vector x i := by
          simpa only [block, hmem, ↓reduceIte, Set.mem_singleton_iff] using hi
        exact congrArg (visible D) he
    refine Prod.ext hs (funext fun i => ?_)
    simp only [raw, hS y x hs]
    split
    · rfl
    · next hi =>
      obtain he : vector y i = vector x i := by
        simpa only [block, hi, ↓reduceIte, Set.mem_singleton_iff] using h i
      rw [he]

variable [Fintype ι]

def law (μ : Fin 2 → ℝ) (x : Source ι) : ℝ :=
  poissonProductWeight (fun tb : ι × Fin 2 => μ tb.2) x

omit [DecidableEq ι] in
theorem law_hasSum (hμ : ∀ b, 0 ≤ μ b) : HasSum (law (ι := ι) μ) 1 :=
  hasSum_poissonProductWeight (fun tb => hμ tb.2)

theorem raw_mass (hμ : ∀ b, 0 ≤ μ b) (hS : Determined D S) {x : Source ι}
    (hE : ∀ i ∈ S x, Eligible D x i) :
    weightedEventMass (law μ) {y | raw D S y = raw D S x} =
      ∏ i, weightedEventMass (poissonProductWeight μ) (block D (S x) x i) := by
  have he : {y | raw D S y = raw D S x} = (Equiv.curry ι (Fin 2) ℕ) ⁻¹'
      {y | ∀ i, y i ∈ block D (S x) x i} := by
    ext y
    exact raw_eq_iff hS hE
  rw [he]
  unfold law
  rw [poissonVectorEventMass_curry]
  exact weightedEventMass_rectangle (fun _ => poissonProductWeight_nonneg hμ)
    (fun _ => (hasSum_poissonProductWeight hμ).summable) _

theorem singleton_mass {α : Type*} (w : α → ℝ) (x : α) :
    weightedEventMass w {x} = w x := by
  unfold weightedEventMass
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [hy]

theorem point_le_raw (h₀ : μ 0 = D.a) (h₁ : μ 1 = D.b)
    (hS : Determined D S) {x : Source ι} (hE : ∀ i ∈ S x, Eligible D x i) :
    law μ x ≤ weightedEventMass (law μ) {y | raw D S y = raw D S x} *
      D.cap ^ (S x).card := by
  have hn := means_nonneg D h₀ h₁
  rw [raw_mass hn hS hE]
  have hp : D.cap ^ (S x).card = ∏ i : ι, (if i ∈ S x then D.cap else 1) := by
    rw [Fintype.prod_ite_mem (S x) (fun _ => D.cap), prod_const]
  rw [hp, ← prod_mul_distrib]
  unfold law
  rw [poissonVectorWeight_curry]
  apply prod_le_prod₀ (fun i _ => poissonProductWeight_nonneg hn (vector x i))
  intro i _
  unfold block
  by_cases hi : i ∈ S x
  · simp only [hi, ↓reduceIte]
    exact weight_le_fibre D h₀ h₁ (hE i hi).2 (visible_eq.mp (hE i hi).1)
  · simp only [hi, ↓reduceIte, singleton_mass, mul_one]
    exact le_rfl

/-- Summing over the unbounded raw records after decoding the selected counts. -/
theorem marginal {β γ : Type*} (h₀ : μ 0 = D.a) (h₁ : μ 1 = D.b)
    (hS : Determined D S) (hE : ∀ x, ∀ i ∈ S x, Eligible D x i)
    (code : Source ι → β) (coarse : Source ι → γ) (hc : Determined D coarse)
    (injective : ∀ x y, raw D S y = raw D S x → code y = code x → y = x)
    (cap : γ → ℝ) (hp : ∀ x, cap (coarse x) = D.cap ^ (S x).card) (b : β) (e : γ) :
    weightedEventMass (law μ) {x | code x = b ∧ coarse x = e} ≤
      weightedEventMass (law μ) {x | coarse x = e} * cap e := by
  have hn := means_nonneg D h₀ h₁
  have hw : ∀ x : Source ι, 0 ≤ law μ x :=
    poissonProductWeight_nonneg (fun tb => hn tb.2)
  apply raw_fiber_marginal_le (law_hasSum hn).summable (raw D S) code coarse
    (fun x y h => hc x y (congrArg Prod.fst h)) cap b _ e
  intro x
  rw [hp]
  by_cases h : ∃ y, raw D S y = raw D S x ∧ code y = b
  · obtain ⟨y, hy, hb⟩ := h
    have he : {z | raw D S z = raw D S x ∧ code z = b} = {y} := by
      ext z
      exact ⟨fun hz => injective y z (hz.1.trans hy.symm) (hz.2.trans hb.symm),
        fun hz => (show z = y from hz).symm ▸ (show raw D S y = raw D S x ∧ code y = b from
          ⟨hy, hb⟩)⟩
    rw [he, singleton_mass, ← hy, ← hS _ _ (congrArg Prod.fst hy)]
    exact point_le_raw h₀ h₁ hS (hE y)
  · have he : {z | raw D S z = raw D S x ∧ code z = b} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun z hz => h ⟨z, hz⟩)
    rw [he, weightedEventMass_empty]
    exact mul_nonneg (weightedEventMass_nonneg hw _) (pow_nonneg D.cap_pos.le _)

end LambertDigits.Resonance.Lattice.SplitPoisson
