import LambertDigits.Additive.GroupedTameField

/-! # Actual reference atom bounds for original pattern groups -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), one
original group has at most one read-value preimage per pattern member;
the true reference atom therefore costs exactly the fixed pattern size. -/
theorem groupedProjectedHitAtomLe (p : DiscreteDistribution ℕ)
    (F ds : Finset ℕ) (hpos : ∀d∈ds,0<d) (x₀ ell L a : ℕ)
    (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (r : Fin (patternSpan F)) (t : ℕ)
    {eta : ℝ} (heta : 0≤eta) (hatom : ∀y,p.mass y≤eta)
    (c : Fin (groupedCellCount F ds x₀ ell)) :
    (∑z∈groupedAlphabet F ds x₀ ell L a κ read r t,
      if c∈z then (p.image (groupedList F ds x₀ ell L a κ read r t)).mass z else 0)≤
        (F.card : ℝ)*eta := by
  rw [finiteProjectedHitMass _ _ _ (groupedListAdmissible _ _ _ _ _ _ _ _ _ _) c]
  let du := ((groupedCellCode F ds x₀ ell).symm c).val
  let E : ℕ → ℕ → Prop := fun f y =>
    (du.1,groupedStart F x₀ r du.2+f)∈rawTargetList ds x₀ ell L a κ read t y
  have hmono := p.event_mass_mono
    (fun y => c∈groupedList F ds x₀ ell L a κ read r t y)
    (fun y => ∃f∈F,E f y)
    (fun y hy => (mem_filter.mp (memGroupedList.mp hy)).2)
  have hf (f : ℕ) : p.eventMass (E f)≤eta := by
    by_cases hex : ∃y,E f y
    · obtain ⟨y₀,hy₀⟩ := hex
      have he := p.event_mass_mono (E f) (fun y => y=y₀)
        (fun y hy => one_read_value_per_cell hpos hy hy₀)
      have hsingle : p.eventMass (fun y => y=y₀)=p.mass y₀ := by
        unfold eventMass
        have hs : (∑'y : ℕ,if y=y₀ then p.mass y else (0 : ℝ))=
            (if y₀=y₀ then p.mass y₀ else (0 : ℝ)) :=
          tsum_eq_single y₀ (fun y hy => by simp only [hy,ite_false])
        convert hs using 1
        · apply tsum_congr
          intro y
          split_ifs <;> rfl
        · simp only [ite_true]
      exact he.trans (hsingle ▸ hatom y₀)
    · have hn : ∀y,¬E f y := by simpa using hex
      simpa only [eventMass,hn,ite_false,tsum_zero] using heta
  calc
    _ ≤ p.eventMass (fun y => ∃f∈F,E f y) := hmono
    _ ≤ ∑f∈F,p.eventMass (E f) := event_mass_finset_exists_le_sum p F E
    _ ≤ ∑_f∈F,eta := sum_le_sum (fun f _ => hf f)
    _ = _ := by simp

namespace GroupedTame
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual grouped tame field has the true Poisson/rest reference hit bound,
uniformly over every original class, grouping residue and target. -/
theorem fieldAtoms (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop)
    (K : ∀a : Fin (Q Y),TameParameters.ModelCoupling C Y a)
    (hμ : 2≤poissonMean Y) :
    ∀s i c,(field F f C Y η good K).referenceHitMass s i c≤(F.card : ℝ)*eta0 Y := by
  intro s i c
  apply groupedProjectedHitAtomLe
    ((budgetData C Y η good s.1 (K s.1)).q i) F (words Y η)
    (fun _ hd => dilations_pos hd) (TameParameters.x0 C Y) (ell Y)
    (TameParameters.LPrime C Y) s.1.val (kappa f Y s.1) (retained Y good s.1)
    s.2 i.val (show 0≤eta0 Y by unfold eta0; positivity) _ c
  intro y
  exact budget_data_q_atom_le C Y η good s.1 (K s.1) _
    (poisson_mass_le_two_div_sqrt hμ) i y

end GroupedTame
end LambertDigits.Additive

#print axioms LambertDigits.Additive.GroupedTame.fieldAtoms
