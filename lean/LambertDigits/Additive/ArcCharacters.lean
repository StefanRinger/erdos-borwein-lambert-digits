import LambertDigits.Additive.FourierPairs

/-! # Exact finite character identities for all constant-prime arcs

The c arcs are parametrized by (j+v)/c with j in Fin c and
v in the centered unit interval. Their character average is exact.
-/
noncomputable section
open Finset LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
rational character is trivial precisely on the required integer lattice. -/
theorem rationalPhaseEqOneIff {c : ℕ} (hc : 0 < c) (z : ℤ) :
    ePhase ((z : ℝ)/(c : ℝ))=1 ↔ (c : ℤ) ∣ z := by
  rw [ePhase_eq_phaseChar,LambertDigits.Digits.Laws.phaseChar_eq_one_iff]
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    have h : (z : ℝ)=(c : ℝ)*(k : ℝ) := by
      have hh := (div_eq_iff hcR).mp hk
      simpa only [mul_comm] using hh
    exact_mod_cast h
  · rintro ⟨k,rfl⟩
    refine ⟨k,?_⟩
    push_cast
    field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), exact
orthogonality of the c rational arc centres for every integer defect. -/
theorem rationalArcCharacterSum {c : ℕ} (hc : 0 < c) (z : ℤ) :
    (∑ j : Fin c, ePhase ((j.val : ℝ)*(z : ℝ)/(c : ℝ))) =
      if (c : ℤ) ∣ z then (c : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ePhase ((j : ℝ)*(z : ℝ)/(c : ℝ)))]
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hpow : ePhase ((z : ℝ)/(c : ℝ))^c=1 := by
    rw [ePhase_eq_phaseChar,←LambertDigits.Digits.Laws.phaseChar_nat_mul]
    have harg : (c : ℝ)*((z : ℝ)/(c : ℝ))=(z : ℝ) := by field_simp
    rw [harg,LambertDigits.Digits.Laws.phaseChar_intCast]
  have hsum : (∑ j ∈ range c, ePhase ((j : ℝ)*(z : ℝ)/(c : ℝ))) =
      ∑ j ∈ range c, ePhase ((z : ℝ)/(c : ℝ))^j := by
    apply sum_congr rfl
    intro j hj
    rw [ePhase_eq_phaseChar,ePhase_eq_phaseChar,←LambertDigits.Digits.Laws.phaseChar_nat_mul]
    congr 1
    ring
  rw [hsum]
  by_cases hd : (c : ℤ) ∣ z
  · rw [if_pos hd,(rationalPhaseEqOneIff hc z).mpr hd]
    simp
  · rw [if_neg hd,geom_sum_eq (mt (rationalPhaseEqOneIff hc z).mp hd),hpow]
    simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
literal equally weighted average over all c frequency arcs. -/
def arcCharacterMean (c : ℕ) (z : ℤ) (v : ℝ) : ℂ :=
  (1/(c : ℂ))*∑ j : Fin c, ePhase ((((j.val : ℝ)+v)/(c : ℝ))*(z : ℝ))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), averaging
all rational arc centres retains exactly the divisible integer defects. -/
theorem arcCharacterMeanEq {c : ℕ} (hc : 0 < c) (z : ℤ) (v : ℝ) :
    arcCharacterMean c z v =
      if (c : ℤ) ∣ z then ePhase (v*((z : ℝ)/(c : ℝ))) else 0 := by
  have hsplit (j : Fin c) : ePhase ((((j.val : ℝ)+v)/(c : ℝ))*(z : ℝ)) =
      ePhase ((j.val : ℝ)*(z : ℝ)/(c : ℝ))*ePhase (v*((z : ℝ)/(c : ℝ))) := by
    rw [←ePhase_add]
    congr 1
    ring
  unfold arcCharacterMean
  simp_rw [hsplit]
  rw [←sum_mul,rationalArcCharacterSum hc z]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  split_ifs
  · field_simp
  · simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
arc character average is continuous, including all endpoint phases. -/
theorem arcCharacterMeanContinuous (c : ℕ) (z : ℤ) : Continuous (arcCharacterMean c z) := by
  unfold arcCharacterMean
  apply continuous_const.mul
  apply continuous_finset_sum
  intro j hj
  exact continuous_ePhase.comp
    (((continuous_const.add continuous_id).div_const _).mul continuous_const)

end LambertDigits.Additive
#print axioms LambertDigits.Additive.rationalArcCharacterSum
#print axioms LambertDigits.Additive.arcCharacterMeanEq
