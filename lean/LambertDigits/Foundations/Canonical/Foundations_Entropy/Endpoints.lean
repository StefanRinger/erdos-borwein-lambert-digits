import LambertDigits.Foundations.Canonical.Foundations_Entropy.FrameworkAssembly
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleArithmeticAssembly
import LambertDigits.Foundations.Canonical.Foundations_Entropy.PoissonExampleAssembly
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleScalesAssembly
import LambertDigits.Foundations.Canonical.Foundations_Entropy.RealRemainderSample

/-! The imported framework modules supply the declarations
and proofs of the theorems below. This file exports them
without duplicating their definitions. For each theorem,
the commands print its statement and the axioms
on which its proof depends.
-/

namespace LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print example_omega_normal
#print axioms example_omega_normal
set_option pp.proofs false in
#print prop_frame
#print axioms prop_frame
set_option pp.proofs false in
#print prop_frame_measurable
#print axioms prop_frame_measurable
set_option pp.proofs false in
#print normality_from_measurable_framework
#print axioms normality_from_measurable_framework
set_option pp.proofs false in
#print example_omega_normal_from_framework
#print axioms example_omega_normal_from_framework
#print axioms lem_tower_condexp
#print axioms lem_tower_subset
#print axioms finite_tower_periodic
#print axioms entropy_sequences_inequality
#print axioms entropy_sequences_uniform_shift
#print axioms lem_deficit
#print axioms entropy_bit_mul_log_two
#print axioms entropy_E1_finite
#print axioms lem_tower_discrete
#print axioms entropy_E2
#print axioms entropy_E1_countable
#print axioms entropy_E1_measure
#print axioms cross_entropy_with_remainder
#print axioms poisson_central_tower

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.entropy_sequences_inequality

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.ExampleParameters.framework_modulus_plus_d_div_n_tendsto
#print axioms LambertDigits.Foundations.Entropy.ExampleParameters.framework_modulus_plus_d_div_n_tendsto

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.ExampleParameters.framework_modulus_le_n_rpow
#print axioms LambertDigits.Foundations.Entropy.ExampleParameters.framework_modulus_le_n_rpow

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.ExampleParameters.mu_div_lambda_tendsto
#print axioms LambertDigits.Foundations.Entropy.ExampleParameters.mu_div_lambda_tendsto

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.ExampleParameters.pivot_gain_div_k_tendsto
#print axioms LambertDigits.Foundations.Entropy.ExampleParameters.pivot_gain_div_k_tendsto

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.ExampleParameters.block_count_k_div_ell_tendsto
#print axioms LambertDigits.Foundations.Entropy.ExampleParameters.block_count_k_div_ell_tendsto

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.ExampleParameters.pivot_numerics_eventually
#print axioms LambertDigits.Foundations.Entropy.ExampleParameters.pivot_numerics_eventually

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.Remainder.real_ap_mean_le_nat_mean
#print axioms LambertDigits.Foundations.Entropy.Remainder.real_ap_mean_le_nat_mean

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.candidates_offsets_expectation
#print axioms LambertDigits.Foundations.Entropy.candidates_offsets_expectation

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.candidates_read_coeff_at_candidate
#print axioms LambertDigits.Foundations.Entropy.candidates_read_coeff_at_candidate

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.candidates_model_index_injective
#print axioms LambertDigits.Foundations.Entropy.candidates_model_index_injective

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.retained_rows_list_distance
#print axioms LambertDigits.Foundations.Entropy.retained_rows_list_distance

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.read_mask_mean
#print axioms LambertDigits.Foundations.Entropy.read_mask_mean

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.averaged_remainder_record
#print axioms LambertDigits.Foundations.Entropy.averaged_remainder_record

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.Remainder.remainder_vector_mean_entropy_le
#print axioms LambertDigits.Foundations.Entropy.Remainder.remainder_vector_mean_entropy_le

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.Remainder.remainder_entropy_logarithmic
#print axioms LambertDigits.Foundations.Entropy.Remainder.remainder_entropy_logarithmic

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.divisor_density_remainder_budget_tendsto
#print axioms LambertDigits.Foundations.Entropy.divisor_density_remainder_budget_tendsto
