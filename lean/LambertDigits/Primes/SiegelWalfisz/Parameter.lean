import LambertDigits.Primes.SiegelWalfisz.Foundations

namespace LambertDigits.Primes.SiegelWalfisz

theorem log_pos_of_two_le {a : ℝ} (ha : 2 ≤ a) : 0 < Real.log a :=
  Real.log_pos (by linarith)

theorem sigma_boundary_antitone {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    sigmaBoundary b ≤ sigmaBoundary a := by
  have hloga := log_pos_of_two_le ha
  have hlogab := Real.log_le_log (by linarith : 0 < a) hab
  unfold sigmaBoundary
  have hdiv := div_le_div_of_nonneg_left zero_le_one hloga hlogab
  linarith

theorem one_lt_sigma_boundary {a : ℝ} (ha : 2 ≤ a) : 1 < sigmaBoundary a := by
  unfold sigmaBoundary
  exact lt_add_of_pos_right _ (one_div_pos.mpr (log_pos_of_two_le ha))

theorem sigma_boundary_le_two {a : ℝ} (ha : 1 ≤ Real.log a) : sigmaBoundary a ≤ 2 := by
  have hp : 0 < Real.log a := zero_lt_one.trans_le ha
  have hdiv : 1 / Real.log a ≤ 1 := (div_le_one hp).mpr ha
  unfold sigmaBoundary
  linarith

#print axioms log_pos_of_two_le
#print axioms sigma_boundary_antitone
#print axioms one_lt_sigma_boundary
#print axioms sigma_boundary_le_two

end LambertDigits.Primes.SiegelWalfisz
