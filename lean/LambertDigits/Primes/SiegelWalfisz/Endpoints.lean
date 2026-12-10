import LambertDigits.Primes.SiegelWalfisz.Blocks
import LambertDigits.Primes.SiegelWalfisz.Assembly
import LambertDigits.Foundations.Canonical.PrimeInputs.Endpoints
import LambertDigits.PrimeInputs.Transcendence.GRH

/-! All analytic input terms are established and inserted. SW and the prime-logarithm estimate are not parameters. GRH appears only in the second
Proposition statement.
-/

namespace LambertDigits.Primes.SiegelWalfisz

theorem prime_block_small_height : LambertDigits.PrimeInputs.primeBlockSmallHeight :=
  prime_block_small_height_from_quotient
    powers_block_transfer_without_additional_assumption small_l_quotient_bound

theorem prime_block_mean_height : LambertDigits.PrimeInputs.primeBlockMeanHeight :=
  prime_block_mean_height_from_zeta powers_block_transfer_without_additional_assumption
    zeta_far_quotient_bound zeta_pole_remainder_bound

theorem prime_distance_from_khale :
    LambertDigits.PrimeInputs.khaleZeroFree → LambertDigits.PrimeInputs.primeDistance := by
  intro hKhale
  exact LambertDigits.PrimeInputs.prime_distance_of_blocks
    prime_block_small_height
    (LambertDigits.PrimeInputs.prime_block_large_height_of_khale hKhale)
    prime_block_mean_height

theorem proposition319_from_tt_and_khale
    (hTT : LambertDigits.PrimeInputs.TaoTeraevainen31ii)
    (hKhale : LambertDigits.PrimeInputs.khaleZeroFree) : LambertDigits.Collision.correlationImport :=
  LambertDigits.PrimeInputs.proposition319_from_prime_distance hTT
    (prime_distance_from_khale hKhale)

theorem proposition319_from_tt_and_grh
    (hTT : LambertDigits.PrimeInputs.TaoTeraevainen31ii)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) : LambertDigits.Collision.correlationImport :=
  proposition319_from_tt_and_khale hTT
    (LambertDigits.PrimeInputs.Transcendence.khale_from_grh hGRH)

#check (prime_block_small_height : LambertDigits.PrimeInputs.primeBlockSmallHeight)
#check (prime_block_mean_height : LambertDigits.PrimeInputs.primeBlockMeanHeight)
#check (prime_distance_from_khale : LambertDigits.PrimeInputs.khaleZeroFree → LambertDigits.PrimeInputs.primeDistance)
#check (proposition319_from_tt_and_khale : LambertDigits.PrimeInputs.TaoTeraevainen31ii →
  LambertDigits.PrimeInputs.khaleZeroFree → LambertDigits.Collision.correlationImport)
#check (proposition319_from_tt_and_grh : LambertDigits.PrimeInputs.TaoTeraevainen31ii →
  LambertDigits.PrimeInputs.Transcendence.GRHDirichlet → LambertDigits.Collision.correlationImport)

#check @prime_block_small_height
#check @prime_block_mean_height
#check @prime_distance_from_khale
#check @proposition319_from_tt_and_khale
#check @proposition319_from_tt_and_grh
#print axioms prime_block_small_height
#print axioms prime_block_mean_height
#print axioms prime_distance_from_khale
#print axioms proposition319_from_tt_and_khale
#print axioms proposition319_from_tt_and_grh

end LambertDigits.Primes.SiegelWalfisz
