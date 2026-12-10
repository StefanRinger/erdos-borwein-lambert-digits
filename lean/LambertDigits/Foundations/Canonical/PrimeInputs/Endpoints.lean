import LambertDigits.Foundations.Canonical.PrimeInputs.Reduction
import LambertDigits.Foundations.Canonical.PrimeInputs.PrimeDistance
import LambertDigits.Foundations.Canonical.PrimeInputs.PrimeBlockSmallHeight
import LambertDigits.Foundations.Canonical.PrimeInputs.MeanHeightClosure
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightClosure

/-! # Proposition with its full dependency list visible
-/
namespace LambertDigits.PrimeInputs

/-- The complete passage from the stated prime inputs to the correlation import. -/
theorem proposition319_from_prime_distance
    (hTT : TaoTeraevainen31ii) (hPrim : primeDistance) :
    LambertDigits.Collision.correlationImport :=
  correlation_import_from_tt_and_prime_distance hTT hPrim

/-- Small and medium heights are established from the cited progression
form of Siegel–Walfisz. Only the large block remains an input here. -/
theorem prime_distance_from_sw_and_large_height
    (hSW : SiegelWalfisz) (hGross : primeBlockLargeHeight) : primeDistance :=
  prime_distance_of_blocks (prime_block_small_height_of_siegel_walfisz hSW)
    hGross (prime_block_mean_height_of_siegel_walfisz hSW)

/-- Modular intermediate conclusion with the large-block bound as input.
The following literature-based conclusion discharges this input using Khale. -/
theorem proposition319_from_tt_sw_and_large_height
    (hTT : TaoTeraevainen31ii) (hSW : SiegelWalfisz)
    (hGross : primeBlockLargeHeight) : LambertDigits.Collision.correlationImport :=
  correlation_import_from_tt_and_prime_distance hTT
    (prime_distance_from_sw_and_large_height hSW hGross)

/-- The full uniform prime-distance bound (3.58) follows from the two
named standard theorems; all three height cases are established. -/
theorem prime_distance_from_sw_and_khale
    (hSW : SiegelWalfisz) (hKhale : khaleZeroFree) : primeDistance :=
  prime_distance_from_sw_and_large_height hSW (prime_block_large_height_of_khale hKhale)

/-- Only TT 3.1(ii), the progression form of Siegel–Walfisz and Khale's
zero-free region remain as literature assumptions.
-/
theorem proposition319_from_literature
    (hTT : TaoTeraevainen31ii) (hSW : SiegelWalfisz)
    (hKhale : khaleZeroFree) : LambertDigits.Collision.correlationImport :=
  correlation_import_from_tt_and_prime_distance hTT
    (prime_distance_from_sw_and_khale hSW hKhale)

#check @proposition319_from_prime_distance
#check @prime_distance_from_sw_and_large_height
#check @proposition319_from_tt_sw_and_large_height
#check @prime_block_large_height_of_khale
#check @prime_distance_from_sw_and_khale
#check @proposition319_from_literature
#check @prime_log_siegel_walfisz_of_siegel_walfisz
#check @prime_block_small_height_of_siegel_walfisz
#check @prime_block_mean_height_of_siegel_walfisz
#print axioms proposition319_from_prime_distance
#print axioms prime_distance_from_sw_and_large_height
#print axioms proposition319_from_tt_sw_and_large_height
#print axioms prime_block_large_height_of_khale
#print axioms prime_distance_from_sw_and_khale
#print axioms proposition319_from_literature
#print axioms prime_log_siegel_walfisz_of_siegel_walfisz
#print axioms prime_block_small_height_of_siegel_walfisz
#print axioms prime_block_mean_height_of_siegel_walfisz

end LambertDigits.PrimeInputs
