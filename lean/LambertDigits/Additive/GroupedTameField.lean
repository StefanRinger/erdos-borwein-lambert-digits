import LambertDigits.Additive.GroupedLists

/-! # The actual grouped tame field with an independent uniform residue -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.GroupedTame
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal common grouped target count on the unchanged tame parameters. -/
def cellCount (F : Finset ℕ) (C : ℕ) (Y η : ℝ) : ℕ :=
  groupedCellCount F (words Y η) (TameParameters.x0 C Y) (ell Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the true
grouped tame list is a finite projection of the unchanged original read. -/
def list (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)×Fin (patternSpan F))
    (i : Fin (k C Y)) (y : ℕ) : Finset (Fin (cellCount F C Y η)) :=
  groupedList F (words Y η) (TameParameters.x0 C Y) (ell Y)
    (TameParameters.LPrime C Y) s.1.val (kappa f Y s.1)
    (retained Y good s.1) s.2 i.val y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
exact grouped alphabet contains all and only real read-value images. -/
def alphabet (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)×Fin (patternSpan F))
    (i : Fin (k C Y)) : Finset (Finset (Fin (cellCount F C Y η))) :=
  groupedAlphabet F (words Y η) (TameParameters.x0 C Y) (ell Y)
    (TameParameters.LPrime C Y) s.1.val (kappa f Y s.1)
    (retained Y good s.1) s.2 i.val

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), genuine
read outcomes are admissible for every independently chosen residue. -/
theorem listAdmissible (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)×Fin (patternSpan F))
    (i : Fin (k C Y)) (y : ℕ) : list F f C Y η good s i y∈alphabet F f C Y η good s i :=
  groupedListAdmissible _ _ _ _ _ _ _ _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the true
initial state keeps the original class law and adjoins one independent
uniform residue, with no conditioning on any good event. -/
def initialLaw (F : Finset ℕ) (Y : ℝ) :
    DiscreteDistribution (Fin (Q Y)×Fin (patternSpan F)) :=
  (initialDistribution Y).product
    (ModelOnePrime.uniformResidueClass (patternSpan F) (patternSpanPositive F))

section Field
variable (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
  (good : Fin (Q Y) → Prop)
  (K : ∀a : Fin (Q Y),TameParameters.ModelCoupling C Y a)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual disjoint-group field uses the original complete tame coupling and
its own dependent arithmetic remainder. -/
def field : ReadField (Fin (Q Y)×Fin (patternSpan F)) (cellCount F C Y η) (k C Y) :=
  readFieldFromDiscreteLaws (initialLaw F Y)
    (fun s => (budgetData C Y η good s.1 (K s.1)).X)
    (fun s => (budgetData C Y η good s.1 (K s.1)).q)
    (list F f C Y η good) (alphabet F f C Y η good)
    (listAdmissible F f C Y η good)
    (fun s => budget_data_raw_ac C Y η good s.1 (K s.1))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
group field satisfies the exact finite list projection contract. -/
theorem fieldProjection :
    isListProjection (field F f C Y η good K)
      (fun s => (budgetData C Y η good s.1 (K s.1)).X)
      (fun s => (budgetData C Y η good s.1 (K s.1)).q)
      (list F f C Y η good) :=
  read_field_from_discrete_laws_is_list_projection _ _ _ _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), every
original class and residue retains exactly its uniform product weight. -/
theorem fieldInitialWeight (s : Fin (Q Y)×Fin (patternSpan F)) :
    (field F f C Y η good K).π s=(Q Y : ℝ)⁻¹*(patternSpan F : ℝ)⁻¹ := rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
model path keeps the real original masked dependent remainder. -/
def modelPath (a : Fin (Q Y)) (r : Fin (patternSpan F))
    (nz : ℕ×(TameParameters.Offset C Y → ℕ)) (i : Fin (k C Y)) :
    Finset (Fin (cellCount F C Y η)) :=
  list F f C Y η good (a,r) i
    (poissonPathEquiv C Y nz.2 i+remainderPath C Y η good a nz.1 i)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual grouped path distribution is the image of its one original
complete coupling; the independent residue changes only the list map. -/
theorem fieldActualLaw (s : Fin (Q Y)×Fin (patternSpan F))
    (x : Fin (k C Y) → Finset (Fin (cellCount F C Y η))) :
    (field F f C Y η good K).P s x=
      ((K s.1).law.image (modelPath F f C Y η good s.1 s.2)).mass x := by
  change (((budgetData C Y η good s.1 (K s.1)).X).image
    (fun y i => list F f C Y η good s i (y i))).mass x=_
  have hX : (budgetData C Y η good s.1 (K s.1)).X=
      (K s.1).law.image (fun nz i => poissonPathEquiv C Y nz.2 i+
        remainderPath C Y η good s.1 nz.1 i) := by
    apply ext_mass
    exact budget_data_x_image C Y η good s.1 (K s.1)
  rw [hX,image_composition]
  rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), every
grouped path statistic is averaged under the unchanged actual coupling. -/
theorem fieldExpectation (s : Fin (Q Y)×Fin (patternSpan F))
    (test : (Fin (k C Y) → Finset (Fin (cellCount F C Y η))) → ℝ) :
    (field F f C Y η good K).expectation s test=
      (K s.1).law.mean (fun nz => test (modelPath F f C Y η good s.1 s.2 nz)) := by
  unfold ReadField.expectation
  simp_rw [fieldActualLaw]
  exact mean_image_fintype _ _ _

end Field
end LambertDigits.Additive.GroupedTame
