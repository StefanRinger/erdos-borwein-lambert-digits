import LambertDigits.Arithmetic.Model.Assumptions

/-!
# From already restricted dilations to the analogous minus endpoint

The quantifier order remains η, then the scale threshold, then Y.
In particular, no one sided average over all D/2<d≤D is used.
-/

namespace LambertDigits.Arithmetic.Model

theorem empty_minus_dyadic_of_local_mean (h : localMeanMinusEmpty) : emptyMinusDyadic := by
  have hd := undilation_one_sided emptyMinusIndicator empty_minus_indicator_abs_le
    PaperParameter.D (fun Y _ => PaperParameter.D_pos Y) (Real.exp (-1)) h
  intro ε hε
  obtain ⟨Y0, hY0, hlast⟩ := hd ε hε
  refine ⟨Y0, hY0, ?_⟩
  intro Y hY
  have hYpos : 0 < Y := lt_of_lt_of_le (by linarith) hY
  have hh := hlast Y hY
  rw [dyadic_mean_empty_minus_indicator] at hh
  exact (le_div_iff₀ hYpos).mp hh

#print axioms empty_minus_dyadic_of_local_mean

end LambertDigits.Arithmetic.Model
