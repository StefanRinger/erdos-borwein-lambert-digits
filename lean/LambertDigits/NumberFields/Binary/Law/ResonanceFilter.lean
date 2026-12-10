import LambertDigits.NumberFields.Binary.Law.ResonanceField

/-! # Source-dependent class filters chosen before reading -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.ListFilter

variable {S : Type} [Fintype S] {J k : ℕ}

abbrev list (A : S → Fin k → ℕ → Finset (Fin J))
    (keep : S → Fin k → Fin J → Prop) (s : S) (i : Fin k) (y : ℕ) : Finset (Fin J) :=
  (A s i y).filter (keep s i)

abbrev alphabet (admissible : S → Fin k → Finset (Finset (Fin J)))
    (keep : S → Fin k → Fin J → Prop) (s : S) (i : Fin k) : Finset (Finset (Fin J)) :=
  (admissible s i).image (fun z => z.filter (keep s i))

theorem mem_alphabet (A : S → Fin k → ℕ → Finset (Fin J))
    (admissible : S → Fin k → Finset (Finset (Fin J)))
    (hzul : ∀ s i y, A s i y ∈ admissible s i) (keep : S → Fin k → Fin J → Prop)
    (s : S) (i : Fin k) (y : ℕ) : list A keep s i y ∈ alphabet admissible keep s i :=
  Finset.mem_image.mpr ⟨A s i y, hzul s i y, rfl⟩

def field (π : DiscreteDistribution S)
    (P : S → DiscreteDistribution (Fin k → ℕ)) (q : S → Fin k → DiscreteDistribution ℕ)
    (A : S → Fin k → ℕ → Finset (Fin J))
    (admissible : S → Fin k → Finset (Finset (Fin J)))
    (hzul : ∀ s i y, A s i y ∈ admissible s i)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0)
    (keep : S → Fin k → Fin J → Prop) : ReadField S J k :=
  readFieldFromDiscreteLaws π P q (list A keep) (alphabet admissible keep)
    (mem_alphabet A admissible hzul keep) hll

theorem projection (π : DiscreteDistribution S)
    (P : S → DiscreteDistribution (Fin k → ℕ)) (q : S → Fin k → DiscreteDistribution ℕ)
    (A : S → Fin k → ℕ → Finset (Fin J))
    (admissible : S → Fin k → Finset (Finset (Fin J)))
    (hzul : ∀ s i y, A s i y ∈ admissible s i)
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0)
    (keep : S → Fin k → Fin J → Prop) :
    isListProjection (field π P q A admissible hzul hll keep) P q (list A keep) :=
  read_field_from_discrete_laws_is_list_projection π P q (list A keep) (alphabet admissible keep)
    (mem_alphabet A admissible hzul keep) hll

/-- Finite geometry is monotone under a filter chosen before the read. -/
theorem geometry {I degree maxDegree : ℕ} {m : S → Fin k → ℕ}
    (F G : ReadField S J k) (hG : Geometry F I degree maxDegree m)
    (keep : S → Fin k → Fin J → Prop)
    (hzul : ∀ s i, G.admissible s i = alphabet F.admissible keep s i) :
    Geometry G I degree maxDegree m := by
  constructor
  · intro s i z hz
    rw [hzul] at hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.card_filter_le _ _).trans (hG.list s i v hv)
  · exact hG.sum
  · exact hG.single
  · intro s i j hij z hz z' hz'
    rw [hzul] at hz hz'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hz'
    apply (Finset.card_le_card ?_).trans (hG.codegree s i j hij v hv v' hv')
    intro a ha
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).1,
      (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).1⟩
  · exact hG.c_pos

theorem one_read (A : S → Fin k → ℕ → Finset (Fin J))
    (keep : S → Fin k → Fin J → Prop)
    (hA : ∀ s i a y y', a ∈ A s i y → a ∈ A s i y' → y = y') :
    ∀ s i a y y', a ∈ list A keep s i y → a ∈ list A keep s i y' → y = y' := by
  intro s i a y y' hy hy'
  exact hA s i a y y' (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy').1

end LambertDigits.NumberFields.Binary.Law.ListFilter

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def physicalCell (r C : ℕ) (Y η : ℝ) (a : Fin (cellCount r C Y η)) : ℕ × ℕ :=
  ((cellsEncoding (words Y η) (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y)).symm a).val

/-- This predicate is independent of the Poisson value y. -/
def keepClass (r C R γ : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k C Y))
    (a : Fin (cellCount r C Y η)) : Prop :=
  let U := d.unitMark (smallPartial Y s i.val / (physicalCell r C Y η a).1)
  U ≠ 0 ∧ U % ((c ^ r) ^ R : ℕ) = γ

def field (r C R γ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    ReadField (Fin (Q Y)) (cellCount r C Y η) (k C Y) :=
  ListFilter.field (initialDistribution Y)
    (fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).X)
    (fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).q)
    (sourceList d r C Y η good) (sourceAlphabet d r C Y η good)
    (sourceList_mem d r C Y η good)
    (fun s => DataSourceModel.budget_data_raw_ac d (K s) _) (keepClass d r C R γ Y η)

theorem field_projection (r C R γ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    isListProjection (field d r C R γ Y η good K)
      (fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).X)
      (fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).q)
      (ListFilter.list (sourceList d r C Y η good) (keepClass d r C R γ Y η)) :=
  ListFilter.projection _ _ _ _ _ (sourceList_mem d r C Y η good)
    (fun s => DataSourceModel.budget_data_raw_ac d (K s) _) _

theorem field_geometry (r C R γ : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    (Y η : ℝ) (hη : η ≤ 1 / 2) (hS : ∀ p ∈ d.factors.S₀, p ≤ D Y)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    Geometry (field d r C R γ Y η good K) (LambertDigits.Additive.Model.TameParameters.I C Y η)
      (2 * (d.initialExponent + C * smallBudget Y) + 1) (mStar Y)
      (LambertDigits.Additive.Model.TameModel.arrayMultiplicity C Y η good) :=
  ListFilter.geometry (PartiallyActiveField.field d r C Y η good K) _
    (PartiallyActiveField.field_geometry d r C hr hC Y η hη hS hdQ good K)
    (keepClass d r C R γ Y η) (fun _ _ => rfl)

theorem field_atom (r C R γ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (hμ : 2 ≤ DataSourceModel.mean d Y) :
    ∀ s i a, (field d r C R γ Y η good K).referenceHitMass s i a ≤
      2 / Real.sqrt (DataSourceModel.mean d Y) := by
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    (field d r C R γ Y η good K)
    (fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).X)
    (fun s => (DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val)).q)
    (ListFilter.list (sourceList d r C Y η good) (keepClass d r C R γ Y η))
    (field_projection d r C R γ Y η good K)
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k C Y) (DataSourceModel.budgetData d (K s) _)).1
  · intro s
    exact DataSourceModel.budget_data_raw_ac d (K s) _
  · apply ListFilter.one_read
    exact sourceList_one_read d r C Y η good
  · positivity
  · intro s i y
    exact DataSourceModel.budget_data_q_atom_le d (K s) _ hμ i y

/-- The pre-read class filter has the same raw entropy budget. -/
theorem field_budget_density (r C R γ : ℕ) (Y η : ℝ) (hη : η ≤ 1 / 2)
    (hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    (field d r C R γ Y η good K).Kbar ≤
      2 * k C Y * divisorDensity (D Y) * Real.log (WeightedSourceModel.cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y + 1) := by
  apply budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (field d r C R γ Y η good K)
    (fun s => DataSourceModel.budgetData d (K s) (fun i => read C Y η good s i.val))
    (ListFilter.list (sourceList d r C Y η good) (keepClass d r C R γ Y η))
    (field_projection d r C R γ Y η good K)
    (fun s => DataSourceModel.budget_data_raw_ac d (K s) _)
    (fun s i => read C Y η good s i.val)
    (fun s i => ∃ a ∈ Ioc (D Y / 2) (D Y), a ∣ s.val + i.val)
    (fun s i hi => LambertDigits.Additive.Model.TameModel.read_has_divisor C Y η hη good s hi) (WeightedSourceModel.cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y)
    (fun s => DataSourceModel.budget_data_w_support d (K s) _)
    (fun s => DataSourceModel.budget_data_w_unread d (K s) _)
  intro i
  have hmod : divisorModulus (D Y) ∣ Q Y := divisor_modulus_dvd fun a ha =>
    hdQ a (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2
  calc
    _ = ∑ s : Fin (Q Y), (Q Y : ℝ)⁻¹ *
        (if ∃ a ∈ Ioc (D Y / 2) (D Y), a ∣ s.val + i.val then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro s hs
      dsimp only [field, ListFilter.field, readFieldFromDiscreteLaws, initialDistribution, initialWeight]
      split_ifs <;> rfl
    _ ≤ divisorDensity (D Y) := (fin_mean_divisor_support (Q_pos Y) hmod i.val).le

#print axioms ListFilter.geometry
#print axioms field_geometry
#print axioms field_atom
#print axioms field_budget_density

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
