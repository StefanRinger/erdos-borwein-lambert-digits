import LambertDigits.NumberFields.Ideals.FieldDensity
import LambertDigits.NumberFields.Ideals.ClassMass

/-! # Positive mass for every occurring root-action value

The actual unramified prime classes have the literal Frobenius
fixed-point proportions. Each occurring active value therefore satisfies
the positive-mass condition required by the multi-value normality theorem.
-/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical BigOperators NumberField Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Ideals

variable (K : Type*) [Field K] [NumberField K]

/-- The precise coefficient of the actual arithmetic active class. -/
def idealClassDensity (b : Fin (Module.finrank ℚ K)) : ℝ :=
  fixedPointDistribution (FieldGaloisGroup K) (FieldRoots K) (activeCountIndex K b)

/-- actual unramified prime classes have exactly
the group-theoretic Abel coefficient. Ramified primes are removed finitely.
-/
theorem idealPrimeClass_abelBound (b : Fin (Module.finrank ℚ K)) :
    PrimeAbelBound (idealPrimeClass K b) (idealClassDensity K b) := by
  rw [idealPrimeClass_eq_countClass_outside]
  exact primeAbelBound_remove_finite _ _ _
    (idealRootPrimeClass_abelBound K (activeCountIndex K b))

/-- the corresponding exact harmonic Mertens law.
-/
theorem idealPrimeClass_mertens (b : Fin (Module.finrank ℚ K)) :
    LambertDigits.Resonance.ZeroBlocks.ActiveMertens (idealPrimeClass K b) (idealClassDensity K b) :=
  activeMertens_of_primeAbelBound _ _ (idealPrimeClass_abelBound K b)

/-- Exactly the active root-action values have positive class density. -/
theorem idealClassDensity_pos_iff (b : Fin (Module.finrank ℚ K)) :
    0 < idealClassDensity K b ↔ idealPrimeValue K b ∈ valueSet K :=
  active_fixedPointDistribution_pos_iff K b

/-- every occurring root-action value has the required
positive share of the actual total active prime mass.
-/
theorem idealPrimeClass_massShare_of_mem (b : Fin (Module.finrank ℚ K))
    (hb : idealPrimeValue K b ∈ valueSet K) :
    (idealMultiValueData K).HasPositiveMassShare b :=
  idealPrimeClass_hasPositiveMassShare K b
    ((idealClassDensity_pos_iff K b).mpr hb) (idealPrimeClass_mertens K b)

/-- Every active group value has its actual arithmetic class index. -/
theorem exists_idealPrimeValue_eq {v : ℕ} (hv : v ∈ valueSet K) :
    ∃ b : Fin (Module.finrank ℚ K), idealPrimeValue K b = v := by
  obtain ⟨hv2, hvn⟩ := valueSet_bounds K hv
  let b : Fin (Module.finrank ℚ K) := ⟨v - 2, by omega⟩
  refine ⟨b, ?_⟩
  unfold idealPrimeValue
  dsimp only [b]
  omega

/-- the paper's value set is covered by genuine
positive-mass arithmetic prime classes.
-/
theorem valueSet_hasPositiveMassShare {v : ℕ} (hv : v ∈ valueSet K) :
    ∃ b : Fin (Module.finrank ℚ K), idealPrimeValue K b = v ∧
      (idealMultiValueData K).HasPositiveMassShare b := by
  obtain ⟨b, hb⟩ := exists_idealPrimeValue_eq K hv
  exact ⟨b, hb, idealPrimeClass_massShare_of_mem K b (hb.symm ▸ hv)⟩

#print axioms idealPrimeClass_abelBound
#print axioms idealPrimeClass_mertens
#print axioms valueSet_hasPositiveMassShare
end LambertDigits.NumberFields.Ideals
