import LambertDigits.Applications
import LambertDigits.BinaryFields
import LambertDigits.BinaryMainComplete
import LambertDigits.CollisionCriteria
import LambertDigits.Counting
import LambertDigits.DivisorEffective
import LambertDigits.DivisorMoments
import LambertDigits.FieldDistanceComplete
import LambertDigits.FieldSpectrumComplete
import LambertDigits.FieldSplitSign
import LambertDigits.FieldWordPositivity
import LambertDigits.FullSupportAndGalois
import LambertDigits.ItineraryDigits
import LambertDigits.LargeDivisors
import LambertDigits.MainTheorems
import LambertDigits.MultiValue
import LambertDigits.MultiValuePisot
import LambertDigits.NumberFields
import LambertDigits.ParryMixing
import LambertDigits.PartialActivity
import LambertDigits.PartialIdeal
import LambertDigits.Pisot
import LambertDigits.Pisot.Effective.Extraction
import LambertDigits.PisotRateEffective
import LambertDigits.PisotWordRate
import LambertDigits.Profiles
import LambertDigits.RateEffective
import LambertDigits.RateEnumeration
import LambertDigits.RateLogLog
import LambertDigits.Representations
import LambertDigits.Resonance
import LambertDigits.Resonance.LatticeProfiles
import LambertDigits.ShiftedPrimeSieveReal
import LambertDigits.ShiftedPrimes
import LambertDigits.SourcePairs

/-! # The authoritative statement index for Appendix H

Each declaration below refers to one entry in Appendix H, using its
current paper label and number.
The witnesses for the two algebraic-input algorithms are included in
the combined audit alongside the original rate and mixing statements.
-/

noncomputable section
namespace LambertDigits.Paper

/-- `thm:main-binary`, number A. -/
abbrev mainBinary := (@LambertDigits.binary_word_frequencies_pos_not_simply_normal)

/-- `thm:main-missing`, number B. -/
abbrev mainMissing := (@LambertDigits.additive_shift_poisson_representations)

/-- `thm:main-multiplicative`, number C. -/
abbrev mainMultiplicative := (@LambertDigits.multiplicative_normality_and_positive_resonance)

/-- `thm:main-pisot`, number D. -/
abbrev mainPisot := (@LambertDigits.pisot_series_normality_classification)

/-- `thm:main-profile`, number E. -/
abbrev mainProfile := (@LambertDigits.profile_series_normality_criterion)

/-- `prop:arith-interface`, number 3.3. -/
abbrev arithInterface := (@LambertDigits.arithmetic_counting_interface)

/-- `prop:res-collision-upper`, number 3.4. -/
abbrev resCollisionUpper := (@LambertDigits.source_pair_limits)

/-- `thm:res-digits`, number 3.6. -/
abbrev resDigits := (@LambertDigits.pure_resonance_digit_laws)

/-- `lem:res-full-support`, number 3.7. -/
abbrev resFullSupport := (@LambertDigits.poisson_circle_full_support)

/-- `thm:binhit`, number 3.8. -/
abbrev binhit := (@LambertDigits.binary_height_poisson_laws)

/-- `cor:bindigits`, number 3.9. -/
abbrev bindigits := (@LambertDigits.binary_lambert_digit_laws)

/-- `cor:res-natural-conditional`, number 3.10. -/
abbrev resNaturalConditional := (@LambertDigits.collision_criteria_natural_frequencies)

/-- `thm:res-general`, number 3.11. -/
abbrev resGeneral := (@LambertDigits.general_resonance_digit_laws)

/-- `cor:res-general-natural-conditional`, number 3.12. -/
abbrev resGeneralNaturalConditional := (@LambertDigits.general_local_natural_frequencies)

/-- `cor:res-phase-diagram`, number 3.13. -/
abbrev resPhaseDiagram := (@LambertDigits.fully_active_base_classification)

/-- `cor:res-omega-powers`, number 3.14. -/
abbrev resOmegaPowers := (@LambertDigits.prime_factor_power_digit_laws)

/-- `cor:res-plus-lambert`, number 3.15. -/
abbrev resPlusLambert := (@LambertDigits.plus_lambert_positive_digit_laws)

/-- `cor:pisot-lambert-complete`, number 3.16. -/
abbrev pisotLambertComplete := (@LambertDigits.pisot_lambert_normal_iff)

/-- `cor:bailey-crandall`, number 3.18. -/
abbrev baileyCrandall := (@LambertDigits.bailey_crandall_limiting_law)

/-- `thm:res-partial`, number 3.19. -/
abbrev resPartial := (@LambertDigits.partial_activity_digit_laws)

/-- `thm:additive-shift`, number 4.1. -/
abbrev additiveShift := (@LambertDigits.additive_shift_poisson_laws)

/-- `cor:additive-shift-pairs`, number 4.4. -/
abbrev additiveShiftPairs := (@LambertDigits.additive_shift_repeated_sources)

/-- `cor:additive-shift-extensions`, number 4.5. -/
abbrev additiveShiftExtensions := (@LambertDigits.additive_shift_extensions)

/-- `cor:eps-almost-all`, number 4.6. -/
abbrev epsAlmostAll := (@LambertDigits.cumulative_equal_value_asymptotics)

/-- `cor:single-gap`, number 4.7. -/
abbrev singleGap := (@LambertDigits.fixed_gap_equal_value_laws)

/-- `thm:I`, number 5.1. -/
abbrev integerIndependent := (@LambertDigits.multi_value_series_normal_of_independent_mass)

/-- `thm:zero`, number 6.2. -/
abbrev zero := (@LambertDigits.multi_value_resonant_zero_blocks)

/-- `cor:dichotomy`, number 6.3. -/
abbrev dichotomy := (@LambertDigits.multi_value_series_normal_iff_independent)

/-- `thm:J`, number 7.1. -/
abbrev multiplicativePisot := (@LambertDigits.multi_value_pisot_orbit_uniform)

/-- `cor:pisot-lambert`, number 7.2. -/
abbrev pisotLambert := (And.intro (@LambertDigits.multi_value_pisot_series_normal)
    (@LambertDigits.multi_value_pisot_word_frequency))

/-- `thm:addpisot`, number 7.3. -/
abbrev addpisot := (@LambertDigits.additive_pisot_normal_iff_prime_divergence)

/-- `cor:thin`, number 7.4. -/
abbrev thin := (@LambertDigits.thin_perturbation_pisot_criterion)

/-- `thm:addpisot-twist`, number 7.5. -/
abbrev addpisotTwist := (@LambertDigits.periodic_factor_pisot_criterion)

/-- `thm:K`, number 8.1. -/
abbrev integerProfile := (@LambertDigits.profile_series_normal_iff_spread_diverges)

/-- `cor:sqrt`, number 8.3. -/
abbrev sqrt := (@LambertDigits.profile_normality_examples)

/-- `cor:EB`, number 9.1. -/
abbrev EB := (@LambertDigits.ordinary_lambert_normal_iff)

/-- `cor:qlog-dichotomy`, number 9.2. -/
abbrev qlogDichotomy := (@LambertDigits.signed_q_log_normal_iff)

/-- `cor:binary-support`, number 9.4. -/
abbrev binarySupport := (@LambertDigits.binary_support_filters_not_normal)

/-- `prop:badic`, number 9.5. -/
abbrev badic := (@LambertDigits.thin_lambert_approximation_and_irrationality)

/-- `cor:cothin`, number 9.8. -/
abbrev cothin := (@LambertDigits.thin_lambert_complements_irrational)

/-- `cor:galois`, number 9.13. -/
abbrev galois := (@LambertDigits.galois_lambert_normal_iff)

/-- `cor:gaussian`, number 9.15. -/
abbrev gaussian := (@LambertDigits.gaussian_and_cyclotomic_lambert_normal_iff)

/-- `cor:quadratic-reciprocals`, number 9.16. -/
abbrev quadraticReciprocals := (@LambertDigits.quadratic_reciprocal_digit_laws)

/-- `cor:golden`, number 9.17. -/
abbrev golden := (@LambertDigits.golden_reciprocal_digit_laws)

/-- `cor:prime-index`, number 9.18. -/
abbrev primeIndex := (@LambertDigits.prime_index_reciprocal_normal_iff)

/-- `cor:galois-binary-degree-one`, number G.2. -/
abbrev galoisBinaryDegreeOne := (@LambertDigits.degree_one_ideal_lambert_binary_laws)

/-- `cor:galois-binary`, number G.4. -/
abbrev galoisBinary := (@LambertDigits.galois_binary_digit_laws)

/-- `cor:galois-ternary`, number G.6. -/
abbrev galoisTernary := (@LambertDigits.quadratic_ideal_lambert_digit_laws)

/-- `cor:galois-pure-resonance`, number G.7. -/
abbrev galoisPureResonance := (@LambertDigits.pure_galois_lambert_digit_laws)

/-- `thm:fields`, number 9.12. -/
abbrev fields := (And.intro (@LambertDigits.number_field_lambert_normal_iff_all_bases)
    (@LambertDigits.number_field_pisot_lambert_normal))

/-- `lem:fields-spectrum`, number G.8. -/
abbrev fieldsSpectrum := (@LambertDigits.binary_field_spectrum_complete)

/-- `lem:fields-split-sign`, number G.9. -/
abbrev fieldsSplitSign := (@LambertDigits.split_prime_character_bound)

/-- `prop:fields-distance`, number G.10. -/
abbrev fieldsDistance := (@LambertDigits.binary_field_distance_complete)

/-- `thm:fields-binary`, number G.11. -/
abbrev fieldsBinary := (@LambertDigits.number_field_binary_positive_word_laws)

/-- `lem:divisor-effective`, number F.21. -/
abbrev divisorEffective := (And.intro (@LambertDigits.effective_divisor_density_bound_real)
    (@LambertDigits.real_divisor_density_limit))

/-- `thm:rate`, number F.19. -/
abbrev rate := (And.intro (@LambertDigits.quantitative_multiplicative_series_rate_complete)
    (And.intro (@LambertDigits.effective_multiplicative_series_rate_relative)
    (And.intro (@LambertDigits.effective_multiplicative_series_rate_full_primes)
    (@LambertDigits.effective_multiplicative_series_rate_from_enumeration))))

/-- `cor:rate-loglog`, number F.20. -/
abbrev rateLoglog := (And.intro (@LambertDigits.quantitative_active_mertens_series_loglog_rate)
    (And.intro (@LambertDigits.quantitative_mertens_class_series_loglog_rate)
    (And.intro (@LambertDigits.quantitative_multiplicative_series_loglog_rate)
    (@LambertDigits.effective_active_mertens_series_loglog_rate))))

/-- `thm:pisot-large-divisors`, number 9.6. -/
abbrev pisotLargeDivisors := (And.intro (@LambertDigits.pisot_large_divisors_uniform)
    (@LambertDigits.pisot_large_divisors_twisted_uniform))

/-- `cor:pisot-prime-shifts`, number 9.7. -/
abbrev pisotPrimeShifts := (@LambertDigits.pisot_prime_shifts)

/-- `lem:rate-to-moment`, number F.35. -/
abbrev rateToMoment := (@LambertDigits.divisor_tail_moment_of_multiples_rate)

/-- `lem:ew`, number F.36. -/
abbrev ew := (@LambertDigits.erdos_wagstaff_multiples_rate_real)

/-- `lem:shifted-omega`, number F.37. -/
abbrev shiftedOmega := (@LambertDigits.shifted_prime_factor_bounds_real)

/-- `thm:rate-pisot`, number F.27.
For the relative rate from the coded minimal polynomial, see also
`LambertDigits.Pisot.Rates.Effective.rate_from_code`. -/
abbrev ratePisot := (And.intro (@LambertDigits.pisot_word_rate)
    (And.intro (@LambertDigits.pisot_word_rate_has_common_threshold)
    (And.intro (@LambertDigits.pisot_word_rate_of_active_mertens)
    (And.intro (@LambertDigits.pisot_word_rate_mertens_class)
    (And.intro (@LambertDigits.pisot_word_rate_multiplicative_class)
    (And.intro (@LambertDigits.erdos_borwein_pisot_word_rate)
    (And.intro (@LambertDigits.erdos_borwein_pisot_common_threshold)
    (And.intro (@LambertDigits.effective_pisot_word_rate_relative)
    (And.intro (@LambertDigits.effective_pisot_word_rate_from_enumeration)
    (@LambertDigits.pisot_rate_finite_data_exists))))))))))

/-- `lem:itinerary-digits`, number F.28. -/
abbrev itineraryDigits := (@LambertDigits.itinerary_digits_entropy)

/-- `lem:parry-mixing`, number F.29.
For computable rational Gibbs and mixing constants, see also
`LambertDigits.Pisot.Rates.Effective.computable_parry_constants`. -/
abbrev parryMixing := (And.intro (@LambertDigits.parry_gibbs_mixing)
    (@LambertDigits.parry_reference_search_data))

/-- `prop:lattice-profile`, number F.38. -/
abbrev latticeProfile := (@LambertDigits.Resonance.profiles_on_lattice)

/-- `cor:lattice-lambert`, number F.39. -/
abbrev latticeLambert := (@LambertDigits.Resonance.lattice_lambert)

end LambertDigits.Paper

#print axioms LambertDigits.Paper.mainBinary
#print axioms LambertDigits.Paper.mainMissing
#print axioms LambertDigits.Paper.mainMultiplicative
#print axioms LambertDigits.Paper.mainPisot
#print axioms LambertDigits.Paper.mainProfile
#print axioms LambertDigits.Paper.arithInterface
#print axioms LambertDigits.Paper.resCollisionUpper
#print axioms LambertDigits.Paper.resDigits
#print axioms LambertDigits.Paper.resFullSupport
#print axioms LambertDigits.Paper.binhit
#print axioms LambertDigits.Paper.bindigits
#print axioms LambertDigits.Paper.resNaturalConditional
#print axioms LambertDigits.Paper.resGeneral
#print axioms LambertDigits.Paper.resGeneralNaturalConditional
#print axioms LambertDigits.Paper.resPhaseDiagram
#print axioms LambertDigits.Paper.resOmegaPowers
#print axioms LambertDigits.Paper.resPlusLambert
#print axioms LambertDigits.Paper.pisotLambertComplete
#print axioms LambertDigits.Paper.baileyCrandall
#print axioms LambertDigits.Paper.resPartial
#print axioms LambertDigits.Paper.additiveShift
#print axioms LambertDigits.Paper.additiveShiftPairs
#print axioms LambertDigits.Paper.additiveShiftExtensions
#print axioms LambertDigits.Paper.epsAlmostAll
#print axioms LambertDigits.Paper.singleGap
#print axioms LambertDigits.Paper.integerIndependent
#print axioms LambertDigits.Paper.zero
#print axioms LambertDigits.Paper.dichotomy
#print axioms LambertDigits.Paper.multiplicativePisot
#print axioms LambertDigits.Paper.pisotLambert
#print axioms LambertDigits.Paper.addpisot
#print axioms LambertDigits.Paper.thin
#print axioms LambertDigits.Paper.addpisotTwist
#print axioms LambertDigits.Paper.integerProfile
#print axioms LambertDigits.Paper.sqrt
#print axioms LambertDigits.Paper.EB
#print axioms LambertDigits.Paper.qlogDichotomy
#print axioms LambertDigits.Paper.binarySupport
#print axioms LambertDigits.Paper.badic
#print axioms LambertDigits.Paper.cothin
#print axioms LambertDigits.Paper.galois
#print axioms LambertDigits.Paper.gaussian
#print axioms LambertDigits.Paper.quadraticReciprocals
#print axioms LambertDigits.Paper.golden
#print axioms LambertDigits.Paper.primeIndex
#print axioms LambertDigits.Paper.galoisBinaryDegreeOne
#print axioms LambertDigits.Paper.galoisBinary
#print axioms LambertDigits.Paper.galoisTernary
#print axioms LambertDigits.Paper.galoisPureResonance
#print axioms LambertDigits.Paper.fields
#print axioms LambertDigits.Paper.fieldsSpectrum
#print axioms LambertDigits.Paper.fieldsSplitSign
#print axioms LambertDigits.Paper.fieldsDistance
#print axioms LambertDigits.Paper.fieldsBinary
#print axioms LambertDigits.Paper.divisorEffective
#print axioms LambertDigits.Paper.rate
#print axioms LambertDigits.Paper.rateLoglog
#print axioms LambertDigits.Paper.pisotLargeDivisors
#print axioms LambertDigits.Paper.pisotPrimeShifts
#print axioms LambertDigits.Paper.rateToMoment
#print axioms LambertDigits.Paper.ew
#print axioms LambertDigits.Paper.shiftedOmega
#print axioms LambertDigits.Paper.ratePisot
#print axioms LambertDigits.Paper.itineraryDigits
#print axioms LambertDigits.Paper.parryMixing
#print axioms LambertDigits.Paper.latticeProfile
#print axioms LambertDigits.Paper.latticeLambert
