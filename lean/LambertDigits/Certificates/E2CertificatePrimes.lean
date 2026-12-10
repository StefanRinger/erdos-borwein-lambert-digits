import LambertDigits.Certificates.E2CertificatePrimesList
import LambertDigits.Certificates.E2CalculationMarks
import LambertDigits.Certificates.E2CalculationMarksTable

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

def e2GridScale : ℕ := 2^28

theorem e2GridScale_pos : 0 < e2GridScale := by decide +kernel

private def e2OddMarkFast : Fin 64 → ℕ := fun i => (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then 1 else (if i.val < 3 then 3 else 1)) else (if i.val < 6 then (if i.val < 5 then 5 else 3) else (if i.val < 7 then 7 else 1))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 9 else 5) else (if i.val < 11 then 11 else 3)) else (if i.val < 14 then (if i.val < 13 then 13 else 7) else (if i.val < 15 then 15 else 1)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 17 else 9) else (if i.val < 19 then 19 else 5)) else (if i.val < 22 then (if i.val < 21 then 21 else 11) else (if i.val < 23 then 23 else 3))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 25 else 13) else (if i.val < 27 then 27 else 7)) else (if i.val < 30 then (if i.val < 29 then 29 else 15) else (if i.val < 31 then 31 else 1))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 33 else 17) else (if i.val < 35 then 35 else 9)) else (if i.val < 38 then (if i.val < 37 then 37 else 19) else (if i.val < 39 then 39 else 5))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 41 else 21) else (if i.val < 43 then 43 else 11)) else (if i.val < 46 then (if i.val < 45 then 45 else 23) else (if i.val < 47 then 47 else 3)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 49 else 25) else (if i.val < 51 then 51 else 13)) else (if i.val < 54 then (if i.val < 53 then 53 else 27) else (if i.val < 55 then 55 else 7))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 57 else 29) else (if i.val < 59 then 59 else 15)) else (if i.val < 62 then (if i.val < 61 then 61 else 31) else (if i.val < 63 then 63 else 1))))))

private theorem e2OddMarkFast_eq : e2OddMarkTable = e2OddMarkFast := by decide +kernel

private def e2PrimePrefix000 : List ℕ := []

private def e2MarkRow000 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435456 else 0)) else 0) else 0) else 0) else 0)

private theorem e2MarkRow000_exact : e2PrimeGridFold e2GridScale 47 e2PrimePrefix000 = e2MarkRow000 := by decide +kernel

private def e2PrimePrefix001 : List ℕ := 2 :: e2PrimePrefix000

private def e2LocalRow001 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 219156480 else 0)) else (if i.val < 4 then 37814288 else (if i.val < 5 then 0 else 8651008))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 2113537 else 0)) else (if i.val < 10 then 525312 else (if i.val < 11 then 0 else 131136)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 32772 else 0)) else (if i.val < 16 then 8192 else (if i.val < 17 then 0 else 2048))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 512 else 0)) else (if i.val < 22 then 128 else (if i.val < 23 then 0 else 32))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 8 else 0)) else (if i.val < 28 then 2 else 0)) else 0) else 0))

private theorem e2LocalRow001_checked : e2LocalRoundedPrime e2GridScale 47 2 64 = e2LocalRow001 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow001 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 219156480 else 0)) else (if i.val < 4 then 37814288 else (if i.val < 5 then 0 else 8651008))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 2113537 else 0)) else (if i.val < 10 then 525312 else (if i.val < 11 then 0 else 131136)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 32772 else 0)) else (if i.val < 16 then 8192 else (if i.val < 17 then 0 else 2048))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 512 else 0)) else (if i.val < 22 then 128 else (if i.val < 23 then 0 else 32))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 8 else 0)) else (if i.val < 28 then 2 else 0)) else 0) else 0))

private theorem e2MarkRow001_checked : e2RoundedMul e2GridScale 47 e2LocalRow001 e2MarkRow000 = e2MarkRow001 := by decide +kernel

private theorem e2MarkRow001_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix001 = e2MarkRow001 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 2 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix000) = _
  rw [e2MarkRow000_exact, e2LocalRow001_checked, e2MarkRow001_checked]

private def e2PrimePrefix002 : List ℕ := 3 :: e2PrimePrefix001

private def e2LocalRow002 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 245319167 else 0)) else (if i.val < 4 then 20621565 else (if i.val < 5 then 0 else 2218436))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 245594 else 0)) else (if i.val < 10 then 27276 else (if i.val < 11 then 0 else 3030)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 336 else 0)) else (if i.val < 16 then 37 else (if i.val < 17 then 0 else 4))) else 0)) else 0)

private theorem e2LocalRow002_checked : e2LocalRoundedPrime e2GridScale 47 3 64 = e2LocalRow002 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow002 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 200283844 else 0)) else (if i.val < 4 then 51393804 else (if i.val < 5 then 0 else 9717206))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 2132038 else 0)) else (if i.val < 10 then 3407286 else (if i.val < 11 then 0 else 122316)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 30224 else 0)) else (if i.val < 16 then 984607 else (if i.val < 17 then 0 else 1874))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 467 else 0)) else (if i.val < 22 then 197078 else (if i.val < 23 then 0 else 29))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 71501 else 0)) else (if i.val < 28 then 44199 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 10500 else (if i.val < 35 then 0 else 25381)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 2564 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 5854 else 0)))))

private theorem e2MarkRow002_checked : e2RoundedMul e2GridScale 47 e2LocalRow002 e2MarkRow001 = e2MarkRow002 := by decide +kernel

private theorem e2MarkRow002_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix002 = e2MarkRow002 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 3 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix001) = _
  rw [e2MarkRow001_exact, e2LocalRow002_checked, e2MarkRow002_checked]

private def e2PrimePrefix003 : List ℕ := 5 :: e2PrimePrefix002

private def e2LocalRow003 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 259418770 else 0)) else (if i.val < 4 then 8658657 else (if i.val < 5 then 0 else 343706))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 13743 else 0)) else (if i.val < 10 then 549 else (if i.val < 11 then 0 else 21)))) else 0) else 0)

private theorem e2LocalRow003_checked : e2LocalRoundedPrime e2GridScale 47 5 64 = e2LocalRow003 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow003 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 193556355 else 0)) else (if i.val < 4 then 56127855 else (if i.val < 5 then 0 else 9647251))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 2070677 else 0)) else (if i.val < 10 then 4951004 else (if i.val < 11 then 0 else 118223)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 29208 else 0)) else (if i.val < 16 then 1330777 else (if i.val < 17 then 0 else 1811))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 451 else 0)) else (if i.val < 22 then 261860 else (if i.val < 23 then 0 else 28))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 81541 else 0)) else (if i.val < 28 then 152724 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 14096 else (if i.val < 35 then 0 else 27755)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 3452 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 41799 else 0)))))

private theorem e2MarkRow003_checked : e2RoundedMul e2GridScale 47 e2LocalRow003 e2MarkRow002 = e2MarkRow003 := by decide +kernel

private theorem e2MarkRow003_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix003 = e2MarkRow003 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 5 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix002) = _
  rw [e2MarkRow002_exact, e2LocalRow003_checked, e2MarkRow003_checked]

private def e2PrimePrefix004 : List ℕ := 7 :: e2PrimePrefix003

private def e2LocalRow004 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 263628268 else 0)) else (if i.val < 4 then 4709352 else (if i.val < 5 then 0 else 95834))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1955 else 0)) else (if i.val < 10 then 39 else 0))) else 0) else 0)

private theorem e2LocalRow004_checked : e2LocalRoundedPrime e2GridScale 47 7 64 = e2LocalRow004 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow004 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 190090114 else 0)) else (if i.val < 4 then 58518403 else (if i.val < 5 then 0 else 9543587))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 2035004 else 0)) else (if i.val < 10 then 5847059 else (if i.val < 11 then 0 else 116105)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 28684 else 0)) else (if i.val < 16 then 1496231 else (if i.val < 17 then 0 else 1778))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 442 else 0)) else (if i.val < 22 then 293906 else (if i.val < 23 then 0 else 27))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 83524 else 0)) else (if i.val < 28 then 236856 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 15917 else (if i.val < 35 then 0 else 28067)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 3902 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 66166 else 0)))))

private theorem e2MarkRow004_checked : e2RoundedMul e2GridScale 47 e2LocalRow004 e2MarkRow003 = e2MarkRow004 := by decide +kernel

private theorem e2MarkRow004_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix004 = e2MarkRow004 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 7 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix003) = _
  rw [e2MarkRow003_exact, e2LocalRow004_checked, e2MarkRow004_checked]

private def e2PrimePrefix005 : List ℕ := 11 :: e2PrimePrefix004

private def e2LocalRow005 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 266400337 else 0)) else (if i.val < 4 then 2018310 else (if i.val < 5 then 0 else 16667))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 137 else 0)) else (if i.val < 10 then 1 else 0))) else 0) else 0)

private theorem e2LocalRow005_checked : e2LocalRoundedPrime e2GridScale 47 11 64 = e2LocalRow005 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow005 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 188648963 else 0)) else (if i.val < 4 then 59503998 else (if i.val < 5 then 0 else 9483035))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 2019672 else 0)) else (if i.val < 10 then 6242718 else (if i.val < 11 then 0 else 115224)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 28466 else 0)) else (if i.val < 16 then 1560277 else (if i.val < 17 then 0 else 1764))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 438 else 0)) else (if i.val < 22 then 307008 else (if i.val < 23 then 0 else 26))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 83483 else 0)) else (if i.val < 28 then 279023 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 16669 else (if i.val < 35 then 0 else 27985)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4088 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 77277 else 0)))))

private theorem e2MarkRow005_checked : e2RoundedMul e2GridScale 47 e2LocalRow005 e2MarkRow004 = e2MarkRow005 := by decide +kernel

private theorem e2MarkRow005_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix005 = e2MarkRow005 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 11 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix004) = _
  rw [e2MarkRow004_exact, e2LocalRow005_checked, e2MarkRow005_checked]

private def e2PrimePrefix006 : List ℕ := 13 :: e2PrimePrefix005

private def e2LocalRow006 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 266959866 else 0)) else (if i.val < 4 then 1466859 else (if i.val < 5 then 0 else 8675))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 51 else 0)) else 0)) else 0) else 0)

private theorem e2LocalRow006_checked : e2LocalRoundedPrime e2GridScale 47 13 64 = e2LocalRow006 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow006 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 187611959 else 0)) else (if i.val < 4 then 60207772 else (if i.val < 5 then 0 else 9437003))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 2008605 else 0)) else (if i.val < 10 then 6533559 else (if i.val < 11 then 0 else 114590)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 28309 else 0)) else (if i.val < 16 then 1605442 else (if i.val < 17 then 0 else 1754))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 435 else 0)) else (if i.val < 22 then 316368 else (if i.val < 23 then 0 else 25))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 83330 else 0)) else (if i.val < 28 then 311602 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 17207 else (if i.val < 35 then 0 else 27898)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4221 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 85580 else 0)))))

private theorem e2MarkRow006_checked : e2RoundedMul e2GridScale 47 e2LocalRow006 e2MarkRow005 = e2MarkRow006 := by decide +kernel

private theorem e2MarkRow006_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix006 = e2MarkRow006 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 13 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix005) = _
  rw [e2MarkRow005_exact, e2LocalRow006_checked, e2MarkRow006_checked]

private def e2PrimePrefix007 : List ℕ := 17 :: e2PrimePrefix006

private def e2LocalRow007 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 267558036 else 0)) else (if i.val < 4 then 874381 else (if i.val < 5 then 0 else 3024))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 10 else 0)) else 0)) else 0) else 0)

private theorem e2LocalRow007_checked : e2LocalRoundedPrime e2GridScale 47 17 64 = e2LocalRow007 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow007 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 186998722 else 0)) else (if i.val < 4 then 60622086 else (if i.val < 5 then 0 else 9408270))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 2002046 else 0)) else (if i.val < 10 then 6708319 else (if i.val < 11 then 0 else 114215)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 28216 else 0)) else (if i.val < 16 then 1631612 else (if i.val < 17 then 0 else 1748))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 433 else 0)) else (if i.val < 22 then 321878 else (if i.val < 23 then 0 else 24))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 83163 else 0)) else (if i.val < 28 then 331865 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 17524 else (if i.val < 35 then 0 else 27829)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4299 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 90603 else 0)))))

private theorem e2MarkRow007_checked : e2RoundedMul e2GridScale 47 e2LocalRow007 e2MarkRow006 = e2MarkRow007 := by decide +kernel

private theorem e2MarkRow007_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix007 = e2MarkRow007 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 17 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix006) = _
  rw [e2MarkRow006_exact, e2LocalRow007_checked, e2MarkRow007_checked]

private def e2PrimePrefix008 : List ℕ := 19 :: e2PrimePrefix007

private def e2LocalRow008 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 267728943 else 0)) else (if i.val < 4 then 704554 else (if i.val < 5 then 0 else 1951))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 5 else 0)) else 0)) else 0) else 0)

private theorem e2LocalRow008_checked : e2LocalRoundedPrime e2GridScale 47 19 64 = e2LocalRow008 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow008 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 186506547 else 0)) else (if i.val < 4 then 60953340 else (if i.val < 5 then 0 else 9384866))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1996780 else 0)) else (if i.val < 10 then 6849775 else (if i.val < 11 then 0 else 113914)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 28141 else 0)) else (if i.val < 16 then 1652451 else (if i.val < 17 then 0 else 1743))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 431 else 0)) else (if i.val < 22 then 326286 else (if i.val < 23 then 0 else 23))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 83012 else 0)) else (if i.val < 28 then 348598 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 17777 else (if i.val < 35 then 0 else 27770)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4361 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 94695 else 0)))))

private theorem e2MarkRow008_checked : e2RoundedMul e2GridScale 47 e2LocalRow008 e2MarkRow007 = e2MarkRow008 := by decide +kernel

private theorem e2MarkRow008_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix008 = e2MarkRow008 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 19 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix007) = _
  rw [e2MarkRow007_exact, e2LocalRow008_checked, e2MarkRow008_checked]

private def e2PrimePrefix009 : List ℕ := 23 :: e2PrimePrefix008

private def e2LocalRow009 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 267949119 else 0)) else (if i.val < 4 then 485415 else (if i.val < 5 then 0 else 917))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1 else 0)) else 0)) else 0) else 0)

private theorem e2LocalRow009_checked : e2LocalRoundedPrime e2GridScale 47 23 64 = e2LocalRow009 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow009 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 186168644 else 0)) else (if i.val < 4 then 61180169 else (if i.val < 5 then 0 else 9368500))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1993163 else 0)) else (if i.val < 10 then 6947587 else (if i.val < 11 then 0 else 113707)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 28090 else 0)) else (if i.val < 16 then 1666636 else (if i.val < 17 then 0 else 1739))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 430 else 0)) else (if i.val < 22 then 329305 else (if i.val < 23 then 0 else 22))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82893 else 0)) else (if i.val < 28 then 360352 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 17950 else (if i.val < 35 then 0 else 27726)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4403 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 97534 else 0)))))

private theorem e2MarkRow009_checked : e2RoundedMul e2GridScale 47 e2LocalRow009 e2MarkRow008 = e2MarkRow009 := by decide +kernel

private theorem e2MarkRow009_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix009 = e2MarkRow009 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 23 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix008) = _
  rw [e2MarkRow008_exact, e2LocalRow009_checked, e2MarkRow009_checked]

private def e2PrimePrefix010 : List ℕ := 29 :: e2PrimePrefix009

private def e2LocalRow010 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268126894 else 0)) else (if i.val < 4 then 308191 else (if i.val < 5 then 0 else 366))) else 0) else 0) else 0)

private theorem e2LocalRow010_checked : e2LocalRoundedPrime e2GridScale 47 29 64 = e2LocalRow010 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow010 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185954646 else 0)) else (if i.val < 4 then 61323583 else (if i.val < 5 then 0 else 9357984))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1990871 else 0)) else (if i.val < 10 then 7009841 else (if i.val < 11 then 0 else 113576)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 28057 else 0)) else (if i.val < 16 then 1675559 else (if i.val < 17 then 0 else 1737))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 429 else 0)) else (if i.val < 22 then 331214 else (if i.val < 23 then 0 else 21))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82810 else 0)) else (if i.val < 28 then 367914 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18059 else (if i.val < 35 then 0 else 27696)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4430 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 99344 else 0)))))

private theorem e2MarkRow010_checked : e2RoundedMul e2GridScale 47 e2LocalRow010 e2MarkRow009 = e2MarkRow010 := by decide +kernel

private theorem e2MarkRow010_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix010 = e2MarkRow010 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 29 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix009) = _
  rw [e2MarkRow009_exact, e2LocalRow010_checked, e2MarkRow010_checked]

private def e2PrimePrefix011 : List ℕ := 31 :: e2PrimePrefix010

private def e2LocalRow011 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268164844 else 0)) else (if i.val < 4 then 270327 else (if i.val < 5 then 0 else 281))) else 0) else 0) else 0)

private theorem e2LocalRow011_checked : e2LocalRoundedPrime e2GridScale 47 31 64 = e2LocalRow011 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow011 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185767183 else 0)) else (if i.val < 4 then 61449027 else (if i.val < 5 then 0 else 9348744))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1988863 else 0)) else (if i.val < 10 then 7064530 else (if i.val < 11 then 0 else 113461)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 28028 else 0)) else (if i.val < 16 then 1683357 else (if i.val < 17 then 0 else 1735))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 428 else 0)) else (if i.val < 22 then 332885 else (if i.val < 23 then 0 else 20))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82736 else 0)) else (if i.val < 28 then 374602 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18155 else (if i.val < 35 then 0 else 27670)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4453 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 100938 else 0)))))

private theorem e2MarkRow011_checked : e2RoundedMul e2GridScale 47 e2LocalRow011 e2MarkRow010 = e2MarkRow011 := by decide +kernel

private theorem e2MarkRow011_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix011 = e2MarkRow011 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 31 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix010) = _
  rw [e2MarkRow010_exact, e2LocalRow011_checked, e2MarkRow011_checked]

private def e2PrimePrefix012 : List ℕ := 37 :: e2PrimePrefix011

private def e2LocalRow012 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268244529 else 0)) else (if i.val < 4 then 190784 else (if i.val < 5 then 0 else 139))) else 0) else 0) else 0)

private theorem e2LocalRow012_checked : e2LocalRoundedPrime e2GridScale 47 37 64 = e2LocalRow012 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow012 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185635054 else 0)) else (if i.val < 4 then 61537350 else (if i.val < 5 then 0 else 9342190))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1987448 else 0)) else (if i.val < 10 then 7103178 else (if i.val < 11 then 0 else 113380)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 28008 else 0)) else (if i.val < 16 then 1688835 else (if i.val < 17 then 0 else 1733))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 427 else 0)) else (if i.val < 22 then 334061 else (if i.val < 23 then 0 else 19))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82681 else 0)) else (if i.val < 28 then 379356 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18222 else (if i.val < 35 then 0 else 27651)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4469 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 102066 else 0)))))

private theorem e2MarkRow012_checked : e2RoundedMul e2GridScale 47 e2LocalRow012 e2MarkRow011 = e2MarkRow012 := by decide +kernel

private theorem e2MarkRow012_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix012 = e2MarkRow012 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 37 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix011) = _
  rw [e2MarkRow011_exact, e2LocalRow012_checked, e2MarkRow012_checked]

private def e2PrimePrefix013 : List ℕ := 41 :: e2PrimePrefix012

private def e2LocalRow013 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268279566 else 0)) else (if i.val < 4 then 155795 else (if i.val < 5 then 0 else 92))) else 0) else 0) else 0)

private theorem e2LocalRow013_checked : e2LocalRoundedPrime e2GridScale 47 41 64 = e2LocalRow013 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow013 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185527249 else 0)) else (if i.val < 4 then 61609352 else (if i.val < 5 then 0 else 9336828))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1986293 else 0)) else (if i.val < 10 then 7134768 else (if i.val < 11 then 0 else 113314)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27991 else 0)) else (if i.val < 16 then 1693297 else (if i.val < 17 then 0 else 1731))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 426 else 0)) else (if i.val < 22 then 335020 else (if i.val < 23 then 0 else 18))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82636 else 0)) else (if i.val < 28 then 383258 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18277 else (if i.val < 35 then 0 else 27635)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4482 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 102989 else 0)))))

private theorem e2MarkRow013_checked : e2RoundedMul e2GridScale 47 e2LocalRow013 e2MarkRow012 = e2MarkRow013 := by decide +kernel

private theorem e2MarkRow013_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix013 = e2MarkRow013 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 41 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix012) = _
  rw [e2MarkRow012_exact, e2LocalRow013_checked, e2MarkRow013_checked]

private def e2PrimePrefix014 : List ℕ := 43 :: e2PrimePrefix013

private def e2LocalRow014 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268293573 else 0)) else (if i.val < 4 then 141803 else (if i.val < 5 then 0 else 76))) else 0) else 0) else 0)

private theorem e2LocalRow014_checked : e2LocalRoundedPrime e2GridScale 47 43 64 = e2LocalRow014 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow014 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185429187 else 0)) else (if i.val < 4 then 61674794 else (if i.val < 5 then 0 else 9331945))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1985243 else 0)) else (if i.val < 10 then 7163542 else (if i.val < 11 then 0 else 113254)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27976 else 0)) else (if i.val < 16 then 1697351 else (if i.val < 17 then 0 else 1730))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 425 else 0)) else (if i.val < 22 then 335892 else (if i.val < 23 then 0 else 17))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82594 else 0)) else (if i.val < 28 then 386824 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18327 else (if i.val < 35 then 0 else 27620)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4494 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 103831 else 0)))))

private theorem e2MarkRow014_checked : e2RoundedMul e2GridScale 47 e2LocalRow014 e2MarkRow013 = e2MarkRow014 := by decide +kernel

private theorem e2MarkRow014_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix014 = e2MarkRow014 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 43 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix013) = _
  rw [e2MarkRow013_exact, e2LocalRow014_checked, e2MarkRow014_checked]

private def e2PrimePrefix015 : List ℕ := 47 :: e2PrimePrefix014

private def e2LocalRow015 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268316466 else 0)) else (if i.val < 4 then 118934 else (if i.val < 5 then 0 else 53))) else 0) else 0) else 0)

private theorem e2LocalRow015_checked : e2LocalRoundedPrime e2GridScale 47 47 64 = e2LocalRow015 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow015 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185346991 else 0)) else (if i.val < 4 then 61729612 else (if i.val < 5 then 0 else 9327845))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1984362 else 0)) else (if i.val < 10 then 7187692 else (if i.val < 11 then 0 else 113203)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27963 else 0)) else (if i.val < 16 then 1700745 else (if i.val < 17 then 0 else 1729))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 424 else 0)) else (if i.val < 22 then 336622 else (if i.val < 23 then 0 else 16))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82559 else 0)) else (if i.val < 28 then 389826 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18369 else (if i.val < 35 then 0 else 27608)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4504 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 104538 else 0)))))

private theorem e2MarkRow015_checked : e2RoundedMul e2GridScale 47 e2LocalRow015 e2MarkRow014 = e2MarkRow015 := by decide +kernel

private theorem e2MarkRow015_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix015 = e2MarkRow015 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 47 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix014) = _
  rw [e2MarkRow014_exact, e2LocalRow015_checked, e2MarkRow015_checked]

private def e2PrimePrefix016 : List ℕ := 53 :: e2PrimePrefix015

private def e2LocalRow016 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268341662 else 0)) else (if i.val < 4 then 93759 else (if i.val < 5 then 0 else 33))) else 0) else 0) else 0)

private theorem e2LocalRow016_checked : e2LocalRoundedPrime e2GridScale 47 53 64 = e2LocalRow016 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow016 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185282228 else 0)) else (if i.val < 4 then 61772780 else (if i.val < 5 then 0 else 9324608))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1983668 else 0)) else (if i.val < 10 then 7206741 else (if i.val < 11 then 0 else 113163)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27953 else 0)) else (if i.val < 16 then 1703416 else (if i.val < 17 then 0 else 1728))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 423 else 0)) else (if i.val < 22 then 337197 else (if i.val < 23 then 0 else 15))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82531 else 0)) else (if i.val < 28 then 392200 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18402 else (if i.val < 35 then 0 else 27598)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4512 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 105096 else 0)))))

private theorem e2MarkRow016_checked : e2RoundedMul e2GridScale 47 e2LocalRow016 e2MarkRow015 = e2MarkRow016 := by decide +kernel

private theorem e2MarkRow016_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix016 = e2MarkRow016 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 53 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix015) = _
  rw [e2MarkRow015_exact, e2LocalRow016_checked, e2MarkRow016_checked]

private def e2PrimePrefix017 : List ℕ := 59 :: e2PrimePrefix016

private def e2LocalRow017 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268359625 else 0)) else (if i.val < 4 then 75807 else (if i.val < 5 then 0 else 21))) else 0) else 0) else 0)

private theorem e2LocalRow017_checked : e2LocalRoundedPrime e2GridScale 47 59 64 = e2LocalRow017 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow017 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185229887 else 0)) else (if i.val < 4 then 61807653 else (if i.val < 5 then 0 else 9321988))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1983107 else 0)) else (if i.val < 10 then 7222149 else (if i.val < 11 then 0 else 113131)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27945 else 0)) else (if i.val < 16 then 1705572 else (if i.val < 17 then 0 else 1727))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 422 else 0)) else (if i.val < 22 then 337661 else (if i.val < 23 then 0 else 14))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82508 else 0)) else (if i.val < 28 then 394124 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18428 else (if i.val < 35 then 0 else 27590)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4518 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 105547 else 0)))))

private theorem e2MarkRow017_checked : e2RoundedMul e2GridScale 47 e2LocalRow017 e2MarkRow016 = e2MarkRow017 := by decide +kernel

private theorem e2MarkRow017_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix017 = e2MarkRow017 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 59 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix016) = _
  rw [e2MarkRow016_exact, e2LocalRow017_checked, e2MarkRow017_checked]

private def e2PrimePrefix018 : List ℕ := 61 :: e2PrimePrefix017

private def e2LocalRow018 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268364477 else 0)) else (if i.val < 4 then 70958 else (if i.val < 5 then 0 else 19))) else 0) else 0) else 0)

private theorem e2LocalRow018_checked : e2LocalRoundedPrime e2GridScale 47 61 64 = e2LocalRow018 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 64) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 64 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow018 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185180908 else 0)) else (if i.val < 4 then 61840273 else (if i.val < 5 then 0 else 9319536))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1982582 else 0)) else (if i.val < 10 then 7236577 else (if i.val < 11 then 0 else 113101)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27937 else 0)) else (if i.val < 16 then 1707589 else (if i.val < 17 then 0 else 1726))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 421 else 0)) else (if i.val < 22 then 338095 else (if i.val < 23 then 0 else 13))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82486 else 0)) else (if i.val < 28 then 395928 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18453 else (if i.val < 35 then 0 else 27582)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4524 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 105970 else 0)))))

private theorem e2MarkRow018_checked : e2RoundedMul e2GridScale 47 e2LocalRow018 e2MarkRow017 = e2MarkRow018 := by decide +kernel

private theorem e2MarkRow018_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix018 = e2MarkRow018 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 61 64) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix017) = _
  rw [e2MarkRow017_exact, e2LocalRow018_checked, e2MarkRow018_checked]

private def e2PrimePrefix019 : List ℕ := 67 :: e2PrimePrefix018

private def e2LocalRow019 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268375656 else 0)) else (if i.val < 4 then 58905 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow019_checked : e2LocalRoundedPrime e2GridScale 47 67 3 = e2LocalRow019 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow019 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185139654 else 0)) else (if i.val < 4 then 61867132 else (if i.val < 5 then 0 else 9317459))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1982140 else 0)) else (if i.val < 10 then 7248535 else (if i.val < 11 then 0 else 113075)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27930 else 0)) else (if i.val < 16 then 1709253 else (if i.val < 17 then 0 else 1725))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 420 else 0)) else (if i.val < 22 then 338454 else (if i.val < 23 then 0 else 12))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82467 else 0)) else (if i.val < 28 then 397427 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18473 else (if i.val < 35 then 0 else 27575)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4529 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 106321 else 0)))))

private theorem e2MarkRow019_checked : e2RoundedMul e2GridScale 47 e2LocalRow019 e2MarkRow018 = e2MarkRow019 := by decide +kernel

private theorem e2MarkRow019_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix019 = e2MarkRow019 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 67 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix018) = _
  rw [e2MarkRow018_exact, e2LocalRow019_checked, e2MarkRow019_checked]

private def e2PrimePrefix020 : List ℕ := 71 :: e2PrimePrefix019

private def e2LocalRow020 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268382204 else 0)) else (if i.val < 4 then 52500 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow020_checked : e2LocalRoundedPrime e2GridScale 47 71 3 = e2LocalRow020 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow020 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185102926 else 0)) else (if i.val < 4 then 61891068 else (if i.val < 5 then 0 else 9315610))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1981746 else 0)) else (if i.val < 10 then 7259196 else (if i.val < 11 then 0 else 113052)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27924 else 0)) else (if i.val < 16 then 1710736 else (if i.val < 17 then 0 else 1724))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 419 else 0)) else (if i.val < 22 then 338774 else (if i.val < 23 then 0 else 11))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82450 else 0)) else (if i.val < 28 then 398765 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18491 else (if i.val < 35 then 0 else 27569)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4533 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 106634 else 0)))))

private theorem e2MarkRow020_checked : e2RoundedMul e2GridScale 47 e2LocalRow020 e2MarkRow019 = e2MarkRow020 := by decide +kernel

private theorem e2MarkRow020_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix020 = e2MarkRow020 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 71 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix019) = _
  rw [e2MarkRow019_exact, e2LocalRow020_checked, e2MarkRow020_checked]

private def e2PrimePrefix021 : List ℕ := 73 :: e2PrimePrefix020

private def e2LocalRow021 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268385082 else 0)) else (if i.val < 4 then 49682 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow021_checked : e2LocalRoundedPrime e2GridScale 47 73 3 = e2LocalRow021 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow021 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185068189 else 0)) else (if i.val < 4 then 61913712 else (if i.val < 5 then 0 else 9313861))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1981374 else 0)) else (if i.val < 10 then 7269288 else (if i.val < 11 then 0 else 113030)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27918 else 0)) else (if i.val < 16 then 1712139 else (if i.val < 17 then 0 else 1723))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 418 else 0)) else (if i.val < 22 then 339077 else (if i.val < 23 then 0 else 10))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82434 else 0)) else (if i.val < 28 then 400033 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18508 else (if i.val < 35 then 0 else 27563)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4537 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 106930 else 0)))))

private theorem e2MarkRow021_checked : e2RoundedMul e2GridScale 47 e2LocalRow021 e2MarkRow020 = e2MarkRow021 := by decide +kernel

private theorem e2MarkRow021_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix021 = e2MarkRow021 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 73 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix020) = _
  rw [e2MarkRow020_exact, e2LocalRow021_checked, e2MarkRow021_checked]

private def e2PrimePrefix022 : List ℕ := 79 :: e2PrimePrefix021

private def e2LocalRow022 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268392443 else 0)) else (if i.val < 4 then 42467 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow022_checked : e2LocalRoundedPrime e2GridScale 47 79 3 = e2LocalRow022 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow022 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185038534 else 0)) else (if i.val < 4 then 61933069 else (if i.val < 5 then 0 else 9312368))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1981056 else 0)) else (if i.val < 10 then 7277918 else (if i.val < 11 then 0 else 113011)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27913 else 0)) else (if i.val < 16 then 1713338 else (if i.val < 17 then 0 else 1722))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 417 else 0)) else (if i.val < 22 then 339336 else (if i.val < 23 then 0 else 9))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82420 else 0)) else (if i.val < 28 then 401118 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18522 else (if i.val < 35 then 0 else 27558)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4540 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 107183 else 0)))))

private theorem e2MarkRow022_checked : e2RoundedMul e2GridScale 47 e2LocalRow022 e2MarkRow021 = e2MarkRow022 := by decide +kernel

private theorem e2MarkRow022_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix022 = e2MarkRow022 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 79 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix021) = _
  rw [e2MarkRow021_exact, e2LocalRow022_checked, e2MarkRow022_checked]

private def e2PrimePrefix023 : List ℕ := 83 :: e2PrimePrefix022

private def e2LocalRow023 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268396489 else 0)) else (if i.val < 4 then 38496 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow023_checked : e2LocalRoundedPrime e2GridScale 47 83 3 = e2LocalRow023 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow023 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 185011673 else 0)) else (if i.val < 4 then 61950614 else (if i.val < 5 then 0 else 9311016))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1980768 else 0)) else (if i.val < 10 then 7285743 else (if i.val < 11 then 0 else 112994)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27908 else 0)) else (if i.val < 16 then 1714424 else (if i.val < 17 then 0 else 1721))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 416 else 0)) else (if i.val < 22 then 339570 else (if i.val < 23 then 0 else 8))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82408 else 0)) else (if i.val < 28 then 402103 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18535 else (if i.val < 35 then 0 else 27553)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4543 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 107413 else 0)))))

private theorem e2MarkRow023_checked : e2RoundedMul e2GridScale 47 e2LocalRow023 e2MarkRow022 = e2MarkRow023 := by decide +kernel

private theorem e2MarkRow023_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix023 = e2MarkRow023 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 83 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix022) = _
  rw [e2MarkRow022_exact, e2LocalRow023_checked, e2MarkRow023_checked]

private def e2PrimePrefix024 : List ℕ := 89 :: e2PrimePrefix023

private def e2LocalRow024 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268401566 else 0)) else (if i.val < 4 then 33508 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow024_checked : e2LocalRoundedPrime e2GridScale 47 89 3 = e2LocalRow024 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow024 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184988315 else 0)) else (if i.val < 4 then 61965887 else (if i.val < 5 then 0 else 9309840))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1980517 else 0)) else (if i.val < 10 then 7292556 else (if i.val < 11 then 0 else 112979)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27904 else 0)) else (if i.val < 16 then 1715369 else (if i.val < 17 then 0 else 1720))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 415 else 0)) else (if i.val < 22 then 339774 else (if i.val < 23 then 0 else 7))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82397 else 0)) else (if i.val < 28 then 402961 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18546 else (if i.val < 35 then 0 else 27549)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4545 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 107613 else 0)))))

private theorem e2MarkRow024_checked : e2RoundedMul e2GridScale 47 e2LocalRow024 e2MarkRow023 = e2MarkRow024 := by decide +kernel

private theorem e2MarkRow024_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix024 = e2MarkRow024 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 89 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix023) = _
  rw [e2MarkRow023_exact, e2LocalRow024_checked, e2MarkRow024_checked]

private def e2PrimePrefix025 : List ℕ := 97 :: e2PrimePrefix024

private def e2LocalRow025 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268406926 else 0)) else (if i.val < 4 then 28235 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow025_checked : e2LocalRoundedPrime e2GridScale 47 97 3 = e2LocalRow025 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow025 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184968653 else 0)) else (if i.val < 4 then 61978758 else (if i.val < 5 then 0 else 9308850))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1980306 else 0)) else (if i.val < 10 then 7298298 else (if i.val < 11 then 0 else 112966)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27901 else 0)) else (if i.val < 16 then 1716165 else (if i.val < 17 then 0 else 1719))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 414 else 0)) else (if i.val < 22 then 339946 else (if i.val < 23 then 0 else 6))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82388 else 0)) else (if i.val < 28 then 403685 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18555 else (if i.val < 35 then 0 else 27546)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4547 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 107781 else 0)))))

private theorem e2MarkRow025_checked : e2RoundedMul e2GridScale 47 e2LocalRow025 e2MarkRow024 = e2MarkRow025 := by decide +kernel

private theorem e2MarkRow025_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix025 = e2MarkRow025 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 97 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix024) = _
  rw [e2MarkRow024_exact, e2LocalRow025_checked, e2MarkRow025_checked]

private def e2PrimePrefix026 : List ℕ := 101 :: e2PrimePrefix025

private def e2LocalRow026 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268409141 else 0)) else (if i.val < 4 then 26054 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow026_checked : e2LocalRoundedPrime e2GridScale 47 101 3 = e2LocalRow026 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow026 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184950520 else 0)) else (if i.val < 4 then 61990634 else (if i.val < 5 then 0 else 9307937))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1980111 else 0)) else (if i.val < 10 then 7303598 else (if i.val < 11 then 0 else 112954)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27898 else 0)) else (if i.val < 16 then 1716900 else (if i.val < 17 then 0 else 1718))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 413 else 0)) else (if i.val < 22 then 340104 else (if i.val < 23 then 0 else 5))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82379 else 0)) else (if i.val < 28 then 404353 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18564 else (if i.val < 35 then 0 else 27543)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4549 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 107937 else 0)))))

private theorem e2MarkRow026_checked : e2RoundedMul e2GridScale 47 e2LocalRow026 e2MarkRow025 = e2MarkRow026 := by decide +kernel

private theorem e2MarkRow026_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix026 = e2MarkRow026 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 101 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix025) = _
  rw [e2MarkRow025_exact, e2LocalRow026_checked, e2MarkRow026_checked]

private def e2PrimePrefix027 : List ℕ := 103 :: e2PrimePrefix026

private def e2LocalRow027 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268410152 else 0)) else (if i.val < 4 then 25056 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow027_checked : e2LocalRoundedPrime e2GridScale 47 103 3 = e2LocalRow027 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow027 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184933085 else 0)) else (if i.val < 4 then 62002053 else (if i.val < 5 then 0 else 9307059))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1979924 else 0)) else (if i.val < 10 then 7308695 else (if i.val < 11 then 0 else 112943)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27895 else 0)) else (if i.val < 16 then 1717606 else (if i.val < 17 then 0 else 1717))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 412 else 0)) else (if i.val < 22 then 340256 else (if i.val < 23 then 0 else 4))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82371 else 0)) else (if i.val < 28 then 404996 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18572 else (if i.val < 35 then 0 else 27540)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4551 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 108087 else 0)))))

private theorem e2MarkRow027_checked : e2RoundedMul e2GridScale 47 e2LocalRow027 e2MarkRow026 = e2MarkRow027 := by decide +kernel

private theorem e2MarkRow027_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix027 = e2MarkRow027 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 103 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix026) = _
  rw [e2MarkRow026_exact, e2LocalRow027_checked, e2MarkRow027_checked]

private def e2PrimePrefix028 : List ℕ := 107 :: e2PrimePrefix027

private def e2LocalRow028 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268412009 else 0)) else (if i.val < 4 then 23227 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow028_checked : e2LocalRoundedPrime e2GridScale 47 107 3 = e2LocalRow028 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow028 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184916931 else 0)) else (if i.val < 4 then 62012639 else (if i.val < 5 then 0 else 9306246))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1979751 else 0)) else (if i.val < 10 then 7313421 else (if i.val < 11 then 0 else 112933)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27892 else 0)) else (if i.val < 16 then 1718261 else (if i.val < 17 then 0 else 1716))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 411 else 0)) else (if i.val < 22 then 340397 else (if i.val < 23 then 0 else 3))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82363 else 0)) else (if i.val < 28 then 405593 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18580 else (if i.val < 35 then 0 else 27537)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4553 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 108226 else 0)))))

private theorem e2MarkRow028_checked : e2RoundedMul e2GridScale 47 e2LocalRow028 e2MarkRow027 = e2MarkRow028 := by decide +kernel

private theorem e2MarkRow028_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix028 = e2MarkRow028 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 107 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix027) = _
  rw [e2MarkRow027_exact, e2LocalRow028_checked, e2MarkRow028_checked]

private def e2PrimePrefix029 : List ℕ := 109 :: e2PrimePrefix028

private def e2LocalRow029 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268412861 else 0)) else (if i.val < 4 then 22386 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow029_checked : e2LocalRoundedPrime e2GridScale 47 109 3 = e2LocalRow029 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow029 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184901365 else 0)) else (if i.val < 4 then 62022840 else (if i.val < 5 then 0 else 9305462))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1979584 else 0)) else (if i.val < 10 then 7317976 else (if i.val < 11 then 0 else 112923)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27889 else 0)) else (if i.val < 16 then 1718892 else (if i.val < 17 then 0 else 1715))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 410 else 0)) else (if i.val < 22 then 340533 else (if i.val < 23 then 0 else 2))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82356 else 0)) else (if i.val < 28 then 406168 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18587 else (if i.val < 35 then 0 else 27534)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4554 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 108360 else 0)))))

private theorem e2MarkRow029_checked : e2RoundedMul e2GridScale 47 e2LocalRow029 e2MarkRow028 = e2MarkRow029 := by decide +kernel

private theorem e2MarkRow029_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix029 = e2MarkRow029 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 109 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix028) = _
  rw [e2MarkRow028_exact, e2LocalRow029_checked, e2MarkRow029_checked]

private def e2PrimePrefix030 : List ℕ := 113 :: e2PrimePrefix029

private def e2LocalRow030 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268414432 else 0)) else (if i.val < 4 then 20836 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow030_checked : e2LocalRoundedPrime e2GridScale 47 113 3 = e2LocalRow030 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow030 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184886883 else 0)) else (if i.val < 4 then 62032334 else (if i.val < 5 then 0 else 9304733))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1979428 else 0)) else (if i.val < 10 then 7322217 else (if i.val < 11 then 0 else 112914)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27886 else 0)) else (if i.val < 16 then 1719479 else (if i.val < 17 then 0 else 1714))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 409 else 0)) else (if i.val < 22 then 340659 else (if i.val < 23 then 0 else 1))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82349 else 0)) else (if i.val < 28 then 406704 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18594 else (if i.val < 35 then 0 else 27531)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4555 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 108484 else 0)))))

private theorem e2MarkRow030_checked : e2RoundedMul e2GridScale 47 e2LocalRow030 e2MarkRow029 = e2MarkRow030 := by decide +kernel

private theorem e2MarkRow030_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix030 = e2MarkRow030 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 113 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix029) = _
  rw [e2MarkRow029_exact, e2LocalRow030_checked, e2MarkRow030_checked]

private def e2PrimePrefix031 : List ℕ := 127 :: e2PrimePrefix030

private def e2LocalRow031 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268418811 else 0)) else (if i.val < 4 then 16511 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow031_checked : e2LocalRoundedPrime e2GridScale 47 127 3 = e2LocalRow031 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow031 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184875418 else 0)) else (if i.val < 4 then 62039859 else (if i.val < 5 then 0 else 9304156))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1979305 else 0)) else (if i.val < 10 then 7325578 else (if i.val < 11 then 0 else 112906)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27884 else 0)) else (if i.val < 16 then 1719944 else (if i.val < 17 then 0 else 1713))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 408 else 0)) else (if i.val < 22 then 340759 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82343 else 0)) else (if i.val < 28 then 407129 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18599 else (if i.val < 35 then 0 else 27529)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4556 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 108583 else 0)))))

private theorem e2MarkRow031_checked : e2RoundedMul e2GridScale 47 e2LocalRow031 e2MarkRow030 = e2MarkRow031 := by decide +kernel

private theorem e2MarkRow031_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix031 = e2MarkRow031 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 127 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix030) = _
  rw [e2MarkRow030_exact, e2LocalRow031_checked, e2MarkRow031_checked]

private def e2PrimePrefix032 : List ℕ := 131 :: e2PrimePrefix031

private def e2LocalRow032 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268419813 else 0)) else (if i.val < 4 then 15522 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow032_checked : e2LocalRoundedPrime e2GridScale 47 131 3 = e2LocalRow032 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow032 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184864644 else 0)) else (if i.val < 4 then 62046933 else (if i.val < 5 then 0 else 9303613))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1979189 else 0)) else (if i.val < 10 then 7328738 else (if i.val < 11 then 0 else 112899)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27882 else 0)) else (if i.val < 16 then 1720381 else (if i.val < 17 then 0 else 1712))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 407 else 0)) else (if i.val < 22 then 340853 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82338 else 0)) else (if i.val < 28 then 407528 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18604 else (if i.val < 35 then 0 else 27527)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4557 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 108676 else 0)))))

private theorem e2MarkRow032_checked : e2RoundedMul e2GridScale 47 e2LocalRow032 e2MarkRow031 = e2MarkRow032 := by decide +kernel

private theorem e2MarkRow032_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix032 = e2MarkRow032 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 131 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix031) = _
  rw [e2MarkRow031_exact, e2LocalRow032_checked, e2MarkRow032_checked]

private def e2PrimePrefix033 : List ℕ := 137 :: e2PrimePrefix032

private def e2LocalRow033 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268421153 else 0)) else (if i.val < 4 then 14197 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow033_checked : e2LocalRoundedPrime e2GridScale 47 137 3 = e2LocalRow033 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow033 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184854793 else 0)) else (if i.val < 4 then 62053404 else (if i.val < 5 then 0 else 9303117))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1979083 else 0)) else (if i.val < 10 then 7331629 else (if i.val < 11 then 0 else 112892)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27880 else 0)) else (if i.val < 16 then 1720781 else (if i.val < 17 then 0 else 1711))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 406 else 0)) else (if i.val < 22 then 340939 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82333 else 0)) else (if i.val < 28 then 407893 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18608 else (if i.val < 35 then 0 else 27525)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4558 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 108761 else 0)))))

private theorem e2MarkRow033_checked : e2RoundedMul e2GridScale 47 e2LocalRow033 e2MarkRow032 = e2MarkRow033 := by decide +kernel

private theorem e2MarkRow033_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix033 = e2MarkRow033 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 137 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix032) = _
  rw [e2MarkRow032_exact, e2LocalRow033_checked, e2MarkRow033_checked]

private def e2PrimePrefix034 : List ℕ := 139 :: e2PrimePrefix033

private def e2LocalRow034 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268421561 else 0)) else (if i.val < 4 then 13793 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow034_checked : e2LocalRoundedPrime e2GridScale 47 139 3 = e2LocalRow034 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow034 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184845224 else 0)) else (if i.val < 4 then 62059690 else (if i.val < 5 then 0 else 9302635))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978980 else 0)) else (if i.val < 10 then 7334437 else (if i.val < 11 then 0 else 112886)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27878 else 0)) else (if i.val < 16 then 1721169 else (if i.val < 17 then 0 else 1710))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 405 else 0)) else (if i.val < 22 then 341023 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82328 else 0)) else (if i.val < 28 then 408248 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18612 else (if i.val < 35 then 0 else 27523)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4559 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 108843 else 0)))))

private theorem e2MarkRow034_checked : e2RoundedMul e2GridScale 47 e2LocalRow034 e2MarkRow033 = e2MarkRow034 := by decide +kernel

private theorem e2MarkRow034_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix034 = e2MarkRow034 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 139 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix033) = _
  rw [e2MarkRow033_exact, e2LocalRow034_checked, e2MarkRow034_checked]

private def e2PrimePrefix035 : List ℕ := 149 :: e2PrimePrefix034

private def e2LocalRow035 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268423364 else 0)) else (if i.val < 4 then 12009 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow035_checked : e2LocalRoundedPrime e2GridScale 47 149 3 = e2LocalRow035 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow035 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184836897 else 0)) else (if i.val < 4 then 62065163 else (if i.val < 5 then 0 else 9302215))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978890 else 0)) else (if i.val < 10 then 7336882 else (if i.val < 11 then 0 else 112880)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27876 else 0)) else (if i.val < 16 then 1721507 else (if i.val < 17 then 0 else 1709))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 404 else 0)) else (if i.val < 22 then 341096 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82324 else 0)) else (if i.val < 28 then 408557 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18616 else (if i.val < 35 then 0 else 27521)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4560 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 108915 else 0)))))

private theorem e2MarkRow035_checked : e2RoundedMul e2GridScale 47 e2LocalRow035 e2MarkRow034 = e2MarkRow035 := by decide +kernel

private theorem e2MarkRow035_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix035 = e2MarkRow035 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 149 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix034) = _
  rw [e2MarkRow034_exact, e2LocalRow035_checked, e2MarkRow035_checked]

private def e2PrimePrefix036 : List ℕ := 151 :: e2PrimePrefix035

private def e2LocalRow036 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268423682 else 0)) else (if i.val < 4 then 11695 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow036_checked : e2LocalRoundedPrime e2GridScale 47 151 3 = e2LocalRow036 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow036 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184828789 else 0)) else (if i.val < 4 then 62070493 else (if i.val < 5 then 0 else 9301806))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978803 else 0)) else (if i.val < 10 then 7339264 else (if i.val < 11 then 0 else 112875)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27874 else 0)) else (if i.val < 16 then 1721836 else (if i.val < 17 then 0 else 1708))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 403 else 0)) else (if i.val < 22 then 341167 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82320 else 0)) else (if i.val < 28 then 408858 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18620 else (if i.val < 35 then 0 else 27519)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 108985 else 0)))))

private theorem e2MarkRow036_checked : e2RoundedMul e2GridScale 47 e2LocalRow036 e2MarkRow035 = e2MarkRow036 := by decide +kernel

private theorem e2MarkRow036_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix036 = e2MarkRow036 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 151 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix035) = _
  rw [e2MarkRow035_exact, e2LocalRow036_checked, e2MarkRow036_checked]

private def e2PrimePrefix037 : List ℕ := 157 :: e2PrimePrefix036

private def e2LocalRow037 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268424565 else 0)) else (if i.val < 4 then 10820 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow037_checked : e2LocalRoundedPrime e2GridScale 47 157 3 = e2LocalRow037 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow037 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184821290 else 0)) else (if i.val < 4 then 62075424 else (if i.val < 5 then 0 else 9301428))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978722 else 0)) else (if i.val < 10 then 7341468 else (if i.val < 11 then 0 else 112870)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27872 else 0)) else (if i.val < 16 then 1722141 else (if i.val < 17 then 0 else 1707))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 402 else 0)) else (if i.val < 22 then 341232 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82316 else 0)) else (if i.val < 28 then 409137 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18623 else (if i.val < 35 then 0 else 27517)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109049 else 0)))))

private theorem e2MarkRow037_checked : e2RoundedMul e2GridScale 47 e2LocalRow037 e2MarkRow036 = e2MarkRow037 := by decide +kernel

private theorem e2MarkRow037_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix037 = e2MarkRow037 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 157 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix036) = _
  rw [e2MarkRow036_exact, e2LocalRow037_checked, e2MarkRow037_checked]

private def e2PrimePrefix038 : List ℕ := 163 :: e2PrimePrefix037

private def e2LocalRow038 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268425351 else 0)) else (if i.val < 4 then 10041 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow038_checked : e2LocalRoundedPrime e2GridScale 47 163 3 = e2LocalRow038 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow038 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184814332 else 0)) else (if i.val < 4 then 62080000 else (if i.val < 5 then 0 else 9301077))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978647 else 0)) else (if i.val < 10 then 7343513 else (if i.val < 11 then 0 else 112865)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27870 else 0)) else (if i.val < 16 then 1722424 else (if i.val < 17 then 0 else 1706))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 401 else 0)) else (if i.val < 22 then 341293 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82312 else 0)) else (if i.val < 28 then 409396 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18626 else (if i.val < 35 then 0 else 27515)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109109 else 0)))))

private theorem e2MarkRow038_checked : e2RoundedMul e2GridScale 47 e2LocalRow038 e2MarkRow037 = e2MarkRow038 := by decide +kernel

private theorem e2MarkRow038_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix038 = e2MarkRow038 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 163 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix037) = _
  rw [e2MarkRow037_exact, e2LocalRow038_checked, e2MarkRow038_checked]

private def e2PrimePrefix039 : List ℕ := 167 :: e2PrimePrefix038

private def e2LocalRow039 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268425830 else 0)) else (if i.val < 4 then 9567 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow039_checked : e2LocalRoundedPrime e2GridScale 47 167 3 = e2LocalRow039 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow039 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184807704 else 0)) else (if i.val < 4 then 62084360 else (if i.val < 5 then 0 else 9300743))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978576 else 0)) else (if i.val < 10 then 7345462 else (if i.val < 11 then 0 else 112860)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27869 else 0)) else (if i.val < 16 then 1722693 else (if i.val < 17 then 0 else 1705))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 400 else 0)) else (if i.val < 22 then 341351 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82309 else 0)) else (if i.val < 28 then 409643 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18629 else (if i.val < 35 then 0 else 27514)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109166 else 0)))))

private theorem e2MarkRow039_checked : e2RoundedMul e2GridScale 47 e2LocalRow039 e2MarkRow038 = e2MarkRow039 := by decide +kernel

private theorem e2MarkRow039_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix039 = e2MarkRow039 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 167 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix038) = _
  rw [e2MarkRow038_exact, e2LocalRow039_checked, e2MarkRow039_checked]

private def e2PrimePrefix040 : List ℕ := 173 :: e2PrimePrefix039

private def e2LocalRow040 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268426485 else 0)) else (if i.val < 4 then 8917 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow040_checked : e2LocalRoundedPrime e2GridScale 47 173 3 = e2LocalRow040 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow040 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184801527 else 0)) else (if i.val < 4 then 62088424 else (if i.val < 5 then 0 else 9300432))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978509 else 0)) else (if i.val < 10 then 7347278 else (if i.val < 11 then 0 else 112856)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27868 else 0)) else (if i.val < 16 then 1722944 else (if i.val < 17 then 0 else 1704))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 399 else 0)) else (if i.val < 22 then 341405 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82306 else 0)) else (if i.val < 28 then 409873 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18632 else (if i.val < 35 then 0 else 27513)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109219 else 0)))))

private theorem e2MarkRow040_checked : e2RoundedMul e2GridScale 47 e2LocalRow040 e2MarkRow039 = e2MarkRow040 := by decide +kernel

private theorem e2MarkRow040_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix040 = e2MarkRow040 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 173 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix039) = _
  rw [e2MarkRow039_exact, e2LocalRow040_checked, e2MarkRow040_checked]

private def e2PrimePrefix041 : List ℕ := 179 :: e2PrimePrefix040

private def e2LocalRow041 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268427077 else 0)) else (if i.val < 4 then 8331 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow041_checked : e2LocalRoundedPrime e2GridScale 47 179 3 = e2LocalRow041 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow041 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184795758 else 0)) else (if i.val < 4 then 62092221 else (if i.val < 5 then 0 else 9300141))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978447 else 0)) else (if i.val < 10 then 7348975 else (if i.val < 11 then 0 else 112852)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27867 else 0)) else (if i.val < 16 then 1723178 else (if i.val < 17 then 0 else 1703))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 398 else 0)) else (if i.val < 22 then 341455 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82303 else 0)) else (if i.val < 28 then 410088 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18634 else (if i.val < 35 then 0 else 27512)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109269 else 0)))))

private theorem e2MarkRow041_checked : e2RoundedMul e2GridScale 47 e2LocalRow041 e2MarkRow040 = e2MarkRow041 := by decide +kernel

private theorem e2MarkRow041_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix041 = e2MarkRow041 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 179 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix040) = _
  rw [e2MarkRow040_exact, e2LocalRow041_checked, e2MarkRow041_checked]

private def e2PrimePrefix042 : List ℕ := 181 :: e2PrimePrefix041

private def e2LocalRow042 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268427262 else 0)) else (if i.val < 4 then 8148 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow042_checked : e2LocalRoundedPrime e2GridScale 47 181 3 = e2LocalRow042 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow042 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184790117 else 0)) else (if i.val < 4 then 62095934 else (if i.val < 5 then 0 else 9299857))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978386 else 0)) else (if i.val < 10 then 7350635 else (if i.val < 11 then 0 else 112848)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27866 else 0)) else (if i.val < 16 then 1723407 else (if i.val < 17 then 0 else 1702))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 397 else 0)) else (if i.val < 22 then 341504 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82300 else 0)) else (if i.val < 28 then 410298 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18636 else (if i.val < 35 then 0 else 27511)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109317 else 0)))))

private theorem e2MarkRow042_checked : e2RoundedMul e2GridScale 47 e2LocalRow042 e2MarkRow041 = e2MarkRow042 := by decide +kernel

private theorem e2MarkRow042_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix042 = e2MarkRow042 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 181 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix041) = _
  rw [e2MarkRow041_exact, e2LocalRow042_checked, e2MarkRow042_checked]

private def e2PrimePrefix043 : List ℕ := 191 :: e2PrimePrefix042

private def e2LocalRow043 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268428097 else 0)) else (if i.val < 4 then 7319 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow043_checked : e2LocalRoundedPrime e2GridScale 47 191 3 = e2LocalRow043 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow043 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184785051 else 0)) else (if i.val < 4 then 62099270 else (if i.val < 5 then 0 else 9299602))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978331 else 0)) else (if i.val < 10 then 7352126 else (if i.val < 11 then 0 else 112844)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27865 else 0)) else (if i.val < 16 then 1723613 else (if i.val < 17 then 0 else 1701))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 396 else 0)) else (if i.val < 22 then 341548 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82297 else 0)) else (if i.val < 28 then 410487 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18638 else (if i.val < 35 then 0 else 27510)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109360 else 0)))))

private theorem e2MarkRow043_checked : e2RoundedMul e2GridScale 47 e2LocalRow043 e2MarkRow042 = e2MarkRow043 := by decide +kernel

private theorem e2MarkRow043_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix043 = e2MarkRow043 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 191 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix042) = _
  rw [e2MarkRow042_exact, e2LocalRow043_checked, e2MarkRow043_checked]

private def e2PrimePrefix044 : List ℕ := 193 :: e2PrimePrefix043

private def e2LocalRow044 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268428248 else 0)) else (if i.val < 4 then 7169 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow044_checked : e2LocalRoundedPrime e2GridScale 47 193 3 = e2LocalRow044 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow044 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184780089 else 0)) else (if i.val < 4 then 62102537 else (if i.val < 5 then 0 else 9299352))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978277 else 0)) else (if i.val < 10 then 7353587 else (if i.val < 11 then 0 else 112840)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27864 else 0)) else (if i.val < 16 then 1723815 else (if i.val < 17 then 0 else 1700))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 395 else 0)) else (if i.val < 22 then 341591 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82294 else 0)) else (if i.val < 28 then 410672 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18640 else (if i.val < 35 then 0 else 27509)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109403 else 0)))))

private theorem e2MarkRow044_checked : e2RoundedMul e2GridScale 47 e2LocalRow044 e2MarkRow043 = e2MarkRow044 := by decide +kernel

private theorem e2MarkRow044_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix044 = e2MarkRow044 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 193 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix043) = _
  rw [e2MarkRow043_exact, e2LocalRow044_checked, e2MarkRow044_checked]

private def e2PrimePrefix045 : List ℕ := 197 :: e2PrimePrefix044

private def e2LocalRow045 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268428538 else 0)) else (if i.val < 4 then 6881 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow045_checked : e2LocalRoundedPrime e2GridScale 47 197 3 = e2LocalRow045 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow045 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184775326 else 0)) else (if i.val < 4 then 62105673 else (if i.val < 5 then 0 else 9299112))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978226 else 0)) else (if i.val < 10 then 7354989 else (if i.val < 11 then 0 else 112837)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27863 else 0)) else (if i.val < 16 then 1724008 else (if i.val < 17 then 0 else 1699))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 394 else 0)) else (if i.val < 22 then 341632 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82291 else 0)) else (if i.val < 28 then 410849 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18642 else (if i.val < 35 then 0 else 27508)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109444 else 0)))))

private theorem e2MarkRow045_checked : e2RoundedMul e2GridScale 47 e2LocalRow045 e2MarkRow044 = e2MarkRow045 := by decide +kernel

private theorem e2MarkRow045_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix045 = e2MarkRow045 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 197 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix044) = _
  rw [e2MarkRow044_exact, e2LocalRow045_checked, e2MarkRow045_checked]

private def e2PrimePrefix046 : List ℕ := 199 :: e2PrimePrefix045

private def e2LocalRow046 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268428677 else 0)) else (if i.val < 4 then 6744 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow046_checked : e2LocalRoundedPrime e2GridScale 47 199 3 = e2LocalRow046 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow046 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184770659 else 0)) else (if i.val < 4 then 62108746 else (if i.val < 5 then 0 else 9298877))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978176 else 0)) else (if i.val < 10 then 7356363 else (if i.val < 11 then 0 else 112834)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27862 else 0)) else (if i.val < 16 then 1724198 else (if i.val < 17 then 0 else 1698))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 393 else 0)) else (if i.val < 22 then 341673 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82288 else 0)) else (if i.val < 28 then 411023 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18644 else (if i.val < 35 then 0 else 27507)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109484 else 0)))))

private theorem e2MarkRow046_checked : e2RoundedMul e2GridScale 47 e2LocalRow046 e2MarkRow045 = e2MarkRow046 := by decide +kernel

private theorem e2MarkRow046_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix046 = e2MarkRow046 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 199 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix045) = _
  rw [e2MarkRow045_exact, e2LocalRow046_checked, e2MarkRow046_checked]

private def e2PrimePrefix047 : List ℕ := 211 :: e2PrimePrefix046

private def e2LocalRow047 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268429426 else 0)) else (if i.val < 4 then 6000 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow047_checked : e2LocalRoundedPrime e2GridScale 47 211 3 = e2LocalRow047 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow047 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184766508 else 0)) else (if i.val < 4 then 62111480 else (if i.val < 5 then 0 else 9298668))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978131 else 0)) else (if i.val < 10 then 7357585 else (if i.val < 11 then 0 else 112831)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27861 else 0)) else (if i.val < 16 then 1724367 else (if i.val < 17 then 0 else 1697))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 392 else 0)) else (if i.val < 22 then 341709 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82286 else 0)) else (if i.val < 28 then 411178 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18646 else (if i.val < 35 then 0 else 27506)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109520 else 0)))))

private theorem e2MarkRow047_checked : e2RoundedMul e2GridScale 47 e2LocalRow047 e2MarkRow046 = e2MarkRow047 := by decide +kernel

private theorem e2MarkRow047_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix047 = e2MarkRow047 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 211 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix046) = _
  rw [e2MarkRow046_exact, e2LocalRow047_checked, e2MarkRow047_checked]

private def e2PrimePrefix048 : List ℕ := 223 :: e2PrimePrefix047

private def e2LocalRow048 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268430057 else 0)) else (if i.val < 4 then 5373 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow048_checked : e2LocalRoundedPrime e2GridScale 47 223 3 = e2LocalRow048 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow048 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184762791 else 0)) else (if i.val < 4 then 62113929 else (if i.val < 5 then 0 else 9298480))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978091 else 0)) else (if i.val < 10 then 7358680 else (if i.val < 11 then 0 else 112828)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27860 else 0)) else (if i.val < 16 then 1724518 else (if i.val < 17 then 0 else 1696))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 391 else 0)) else (if i.val < 22 then 341741 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82284 else 0)) else (if i.val < 28 then 411316 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18647 else (if i.val < 35 then 0 else 27505)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109552 else 0)))))

private theorem e2MarkRow048_checked : e2RoundedMul e2GridScale 47 e2LocalRow048 e2MarkRow047 = e2MarkRow048 := by decide +kernel

private theorem e2MarkRow048_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix048 = e2MarkRow048 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 223 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix047) = _
  rw [e2MarkRow047_exact, e2LocalRow048_checked, e2MarkRow048_checked]

private def e2PrimePrefix049 : List ℕ := 227 :: e2PrimePrefix048

private def e2LocalRow049 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268430245 else 0)) else (if i.val < 4 then 5186 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow049_checked : e2LocalRoundedPrime e2GridScale 47 227 3 = e2LocalRow049 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow049 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184759204 else 0)) else (if i.val < 4 then 62116292 else (if i.val < 5 then 0 else 9298299))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978052 else 0)) else (if i.val < 10 then 7359737 else (if i.val < 11 then 0 else 112825)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27859 else 0)) else (if i.val < 16 then 1724664 else (if i.val < 17 then 0 else 1695))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 390 else 0)) else (if i.val < 22 then 341772 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82282 else 0)) else (if i.val < 28 then 411450 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18648 else (if i.val < 35 then 0 else 27504)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109583 else 0)))))

private theorem e2MarkRow049_checked : e2RoundedMul e2GridScale 47 e2LocalRow049 e2MarkRow048 = e2MarkRow049 := by decide +kernel

private theorem e2MarkRow049_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix049 = e2MarkRow049 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 227 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix048) = _
  rw [e2MarkRow048_exact, e2LocalRow049_checked, e2MarkRow049_checked]

private def e2PrimePrefix050 : List ℕ := 229 :: e2PrimePrefix049

private def e2LocalRow050 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268430336 else 0)) else (if i.val < 4 then 5096 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow050_checked : e2LocalRoundedPrime e2GridScale 47 229 3 = e2LocalRow050 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow050 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184755679 else 0)) else (if i.val < 4 then 62118614 else (if i.val < 5 then 0 else 9298121))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1978014 else 0)) else (if i.val < 10 then 7360775 else (if i.val < 11 then 0 else 112822)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27858 else 0)) else (if i.val < 16 then 1724807 else (if i.val < 17 then 0 else 1694))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 389 else 0)) else (if i.val < 22 then 341803 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82280 else 0)) else (if i.val < 28 then 411581 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18649 else (if i.val < 35 then 0 else 27503)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109613 else 0)))))

private theorem e2MarkRow050_checked : e2RoundedMul e2GridScale 47 e2LocalRow050 e2MarkRow049 = e2MarkRow050 := by decide +kernel

private theorem e2MarkRow050_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix050 = e2MarkRow050 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 229 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix049) = _
  rw [e2MarkRow049_exact, e2LocalRow050_checked, e2MarkRow050_checked]

#check e2MarkRow050_exact

private def e2PrimePrefix051 : List ℕ := 233 :: e2PrimePrefix050

private def e2LocalRow051 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268430510 else 0)) else (if i.val < 4 then 4923 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow051_checked : e2LocalRoundedPrime e2GridScale 47 233 3 = e2LocalRow051 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow051 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184752274 else 0)) else (if i.val < 4 then 62120857 else (if i.val < 5 then 0 else 9297949))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977977 else 0)) else (if i.val < 10 then 7361778 else (if i.val < 11 then 0 else 112819)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27857 else 0)) else (if i.val < 16 then 1724945 else (if i.val < 17 then 0 else 1693))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 388 else 0)) else (if i.val < 22 then 341832 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82278 else 0)) else (if i.val < 28 then 411708 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18650 else (if i.val < 35 then 0 else 27502)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109642 else 0)))))

private theorem e2MarkRow051_checked : e2RoundedMul e2GridScale 47 e2LocalRow051 e2MarkRow050 = e2MarkRow051 := by decide +kernel

private theorem e2MarkRow051_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix051 = e2MarkRow051 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 233 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix050) = _
  rw [e2MarkRow050_exact, e2LocalRow051_checked, e2MarkRow051_checked]

private def e2PrimePrefix052 : List ℕ := 239 :: e2PrimePrefix051

private def e2LocalRow052 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268430756 else 0)) else (if i.val < 4 then 4679 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow052_checked : e2LocalRoundedPrime e2GridScale 47 239 3 = e2LocalRow052 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow052 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184749039 else 0)) else (if i.val < 4 then 62122989 else (if i.val < 5 then 0 else 9297786))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977942 else 0)) else (if i.val < 10 then 7362731 else (if i.val < 11 then 0 else 112817)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27856 else 0)) else (if i.val < 16 then 1725076 else (if i.val < 17 then 0 else 1692))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 387 else 0)) else (if i.val < 22 then 341860 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82276 else 0)) else (if i.val < 28 then 411829 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18651 else (if i.val < 35 then 0 else 27501)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109670 else 0)))))

private theorem e2MarkRow052_checked : e2RoundedMul e2GridScale 47 e2LocalRow052 e2MarkRow051 = e2MarkRow052 := by decide +kernel

private theorem e2MarkRow052_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix052 = e2MarkRow052 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 239 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix051) = _
  rw [e2MarkRow051_exact, e2LocalRow052_checked, e2MarkRow052_checked]

private def e2PrimePrefix053 : List ℕ := 241 :: e2PrimePrefix052

private def e2LocalRow053 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268430833 else 0)) else (if i.val < 4 then 4602 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow053_checked : e2LocalRoundedPrime e2GridScale 47 241 3 = e2LocalRow053 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow053 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184745857 else 0)) else (if i.val < 4 then 62125086 else (if i.val < 5 then 0 else 9297625))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977907 else 0)) else (if i.val < 10 then 7363669 else (if i.val < 11 then 0 else 112815)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27855 else 0)) else (if i.val < 16 then 1725205 else (if i.val < 17 then 0 else 1691))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 386 else 0)) else (if i.val < 22 then 341888 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82274 else 0)) else (if i.val < 28 then 411948 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18652 else (if i.val < 35 then 0 else 27500)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109697 else 0)))))

private theorem e2MarkRow053_checked : e2RoundedMul e2GridScale 47 e2LocalRow053 e2MarkRow052 = e2MarkRow053 := by decide +kernel

private theorem e2MarkRow053_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix053 = e2MarkRow053 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 241 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix052) = _
  rw [e2MarkRow052_exact, e2LocalRow053_checked, e2MarkRow053_checked]

private def e2PrimePrefix054 : List ℕ := 251 :: e2PrimePrefix053

private def e2LocalRow054 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268431195 else 0)) else (if i.val < 4 then 4243 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow054_checked : e2LocalRoundedPrime e2GridScale 47 251 3 = e2LocalRow054 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow054 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184742924 else 0)) else (if i.val < 4 then 62127020 else (if i.val < 5 then 0 else 9297477))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977875 else 0)) else (if i.val < 10 then 7364534 else (if i.val < 11 then 0 else 112813)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27854 else 0)) else (if i.val < 16 then 1725324 else (if i.val < 17 then 0 else 1690))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 385 else 0)) else (if i.val < 22 then 341913 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82272 else 0)) else (if i.val < 28 then 412057 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18653 else (if i.val < 35 then 0 else 27499)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109722 else 0)))))

private theorem e2MarkRow054_checked : e2RoundedMul e2GridScale 47 e2LocalRow054 e2MarkRow053 = e2MarkRow054 := by decide +kernel

private theorem e2MarkRow054_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix054 = e2MarkRow054 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 251 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix053) = _
  rw [e2MarkRow053_exact, e2LocalRow054_checked, e2MarkRow054_checked]

private def e2PrimePrefix055 : List ℕ := 257 :: e2PrimePrefix054

private def e2LocalRow055 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268431391 else 0)) else (if i.val < 4 then 4048 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow055_checked : e2LocalRoundedPrime e2GridScale 47 257 3 = e2LocalRow055 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow055 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184740126 else 0)) else (if i.val < 4 then 62128865 else (if i.val < 5 then 0 else 9297336))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977845 else 0)) else (if i.val < 10 then 7365359 else (if i.val < 11 then 0 else 112811)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27853 else 0)) else (if i.val < 16 then 1725438 else (if i.val < 17 then 0 else 1689))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 384 else 0)) else (if i.val < 22 then 341937 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82270 else 0)) else (if i.val < 28 then 412161 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18654 else (if i.val < 35 then 0 else 27498)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109746 else 0)))))

private theorem e2MarkRow055_checked : e2RoundedMul e2GridScale 47 e2LocalRow055 e2MarkRow054 = e2MarkRow055 := by decide +kernel

private theorem e2MarkRow055_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix055 = e2MarkRow055 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 257 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix054) = _
  rw [e2MarkRow054_exact, e2LocalRow055_checked, e2MarkRow055_checked]

private def e2PrimePrefix056 : List ℕ := 263 :: e2PrimePrefix055

private def e2LocalRow056 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268431574 else 0)) else (if i.val < 4 then 3866 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow056_checked : e2LocalRoundedPrime e2GridScale 47 263 3 = e2LocalRow056 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow056 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184737454 else 0)) else (if i.val < 4 then 62130627 else (if i.val < 5 then 0 else 9297201))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977816 else 0)) else (if i.val < 10 then 7366147 else (if i.val < 11 then 0 else 112809)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27852 else 0)) else (if i.val < 16 then 1725546 else (if i.val < 17 then 0 else 1688))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 383 else 0)) else (if i.val < 22 then 341960 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82268 else 0)) else (if i.val < 28 then 412261 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18655 else (if i.val < 35 then 0 else 27497)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109769 else 0)))))

private theorem e2MarkRow056_checked : e2RoundedMul e2GridScale 47 e2LocalRow056 e2MarkRow055 = e2MarkRow056 := by decide +kernel

private theorem e2MarkRow056_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix056 = e2MarkRow056 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 263 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix055) = _
  rw [e2MarkRow055_exact, e2LocalRow056_checked, e2MarkRow056_checked]

private def e2PrimePrefix057 : List ℕ := 269 :: e2PrimePrefix056

private def e2LocalRow057 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268431745 else 0)) else (if i.val < 4 then 3695 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow057_checked : e2LocalRoundedPrime e2GridScale 47 269 3 = e2LocalRow057 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow057 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184734900 else 0)) else (if i.val < 4 then 62132310 else (if i.val < 5 then 0 else 9297072))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977788 else 0)) else (if i.val < 10 then 7366900 else (if i.val < 11 then 0 else 112807)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27851 else 0)) else (if i.val < 16 then 1725650 else (if i.val < 17 then 0 else 1687))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 382 else 0)) else (if i.val < 22 then 341982 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82266 else 0)) else (if i.val < 28 then 412356 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18656 else (if i.val < 35 then 0 else 27496)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109791 else 0)))))

private theorem e2MarkRow057_checked : e2RoundedMul e2GridScale 47 e2LocalRow057 e2MarkRow056 = e2MarkRow057 := by decide +kernel

private theorem e2MarkRow057_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix057 = e2MarkRow057 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 269 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix056) = _
  rw [e2MarkRow056_exact, e2LocalRow057_checked, e2MarkRow057_checked]

private def e2PrimePrefix058 : List ℕ := 271 :: e2PrimePrefix057

private def e2LocalRow058 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268431800 else 0)) else (if i.val < 4 then 3641 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow058_checked : e2LocalRoundedPrime e2GridScale 47 271 3 = e2LocalRow058 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow058 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184732383 else 0)) else (if i.val < 4 then 62133969 else (if i.val < 5 then 0 else 9296945))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977761 else 0)) else (if i.val < 10 then 7367642 else (if i.val < 11 then 0 else 112805)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27850 else 0)) else (if i.val < 16 then 1725752 else (if i.val < 17 then 0 else 1686))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 381 else 0)) else (if i.val < 22 then 342004 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82264 else 0)) else (if i.val < 28 then 412450 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18657 else (if i.val < 35 then 0 else 27495)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109812 else 0)))))

private theorem e2MarkRow058_checked : e2RoundedMul e2GridScale 47 e2LocalRow058 e2MarkRow057 = e2MarkRow058 := by decide +kernel

private theorem e2MarkRow058_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix058 = e2MarkRow058 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 271 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix057) = _
  rw [e2MarkRow057_exact, e2LocalRow058_checked, e2MarkRow058_checked]

private def e2PrimePrefix059 : List ℕ := 277 :: e2PrimePrefix058

private def e2LocalRow059 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268431956 else 0)) else (if i.val < 4 then 3485 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow059_checked : e2LocalRoundedPrime e2GridScale 47 277 3 = e2LocalRow059 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow059 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184729974 else 0)) else (if i.val < 4 then 62135557 else (if i.val < 5 then 0 else 9296823))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977735 else 0)) else (if i.val < 10 then 7368352 else (if i.val < 11 then 0 else 112803)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27849 else 0)) else (if i.val < 16 then 1725850 else (if i.val < 17 then 0 else 1685))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 380 else 0)) else (if i.val < 22 then 342025 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82262 else 0)) else (if i.val < 28 then 412540 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18658 else (if i.val < 35 then 0 else 27494)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109832 else 0)))))

private theorem e2MarkRow059_checked : e2RoundedMul e2GridScale 47 e2LocalRow059 e2MarkRow058 = e2MarkRow059 := by decide +kernel

private theorem e2MarkRow059_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix059 = e2MarkRow059 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 277 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix058) = _
  rw [e2MarkRow058_exact, e2LocalRow059_checked, e2MarkRow059_checked]

private def e2PrimePrefix060 : List ℕ := 281 :: e2PrimePrefix059

private def e2LocalRow060 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268432055 else 0)) else (if i.val < 4 then 3387 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow060_checked : e2LocalRoundedPrime e2GridScale 47 281 3 = e2LocalRow060 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow060 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184727633 else 0)) else (if i.val < 4 then 62137100 else (if i.val < 5 then 0 else 9296705))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977709 else 0)) else (if i.val < 10 then 7369042 else (if i.val < 11 then 0 else 112801)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27848 else 0)) else (if i.val < 16 then 1725945 else (if i.val < 17 then 0 else 1684))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 379 else 0)) else (if i.val < 22 then 342045 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82260 else 0)) else (if i.val < 28 then 412627 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18659 else (if i.val < 35 then 0 else 27493)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109852 else 0)))))

private theorem e2MarkRow060_checked : e2RoundedMul e2GridScale 47 e2LocalRow060 e2MarkRow059 = e2MarkRow060 := by decide +kernel

private theorem e2MarkRow060_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix060 = e2MarkRow060 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 281 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix059) = _
  rw [e2MarkRow059_exact, e2LocalRow060_checked, e2MarkRow060_checked]

private def e2PrimePrefix061 : List ℕ := 283 :: e2PrimePrefix060

private def e2LocalRow061 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268432103 else 0)) else (if i.val < 4 then 3339 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow061_checked : e2LocalRoundedPrime e2GridScale 47 283 3 = e2LocalRow061 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow061 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184725325 else 0)) else (if i.val < 4 then 62138621 else (if i.val < 5 then 0 else 9296588))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977684 else 0)) else (if i.val < 10 then 7369722 else (if i.val < 11 then 0 else 112799)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27847 else 0)) else (if i.val < 16 then 1726039 else (if i.val < 17 then 0 else 1683))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 378 else 0)) else (if i.val < 22 then 342065 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82258 else 0)) else (if i.val < 28 then 412713 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18660 else (if i.val < 35 then 0 else 27492)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109872 else 0)))))

private theorem e2MarkRow061_checked : e2RoundedMul e2GridScale 47 e2LocalRow061 e2MarkRow060 = e2MarkRow061 := by decide +kernel

private theorem e2MarkRow061_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix061 = e2MarkRow061 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 283 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix060) = _
  rw [e2MarkRow060_exact, e2LocalRow061_checked, e2MarkRow061_checked]

private def e2PrimePrefix062 : List ℕ := 293 :: e2PrimePrefix061

private def e2LocalRow062 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268432329 else 0)) else (if i.val < 4 then 3116 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow062_checked : e2LocalRoundedPrime e2GridScale 47 293 3 = e2LocalRow062 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow062 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184723173 else 0)) else (if i.val < 4 then 62140041 else (if i.val < 5 then 0 else 9296479))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977660 else 0)) else (if i.val < 10 then 7370357 else (if i.val < 11 then 0 else 112797)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27846 else 0)) else (if i.val < 16 then 1726126 else (if i.val < 17 then 0 else 1682))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 377 else 0)) else (if i.val < 22 then 342083 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82257 else 0)) else (if i.val < 28 then 412793 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27491)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109890 else 0)))))

private theorem e2MarkRow062_checked : e2RoundedMul e2GridScale 47 e2LocalRow062 e2MarkRow061 = e2MarkRow062 := by decide +kernel

private theorem e2MarkRow062_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix062 = e2MarkRow062 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 293 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix061) = _
  rw [e2MarkRow061_exact, e2LocalRow062_checked, e2MarkRow062_checked]

private def e2PrimePrefix063 : List ℕ := 307 :: e2PrimePrefix062

private def e2LocalRow063 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268432607 else 0)) else (if i.val < 4 then 2838 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow063_checked : e2LocalRoundedPrime e2GridScale 47 307 3 = e2LocalRow063 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow063 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184721212 else 0)) else (if i.val < 4 then 62141334 else (if i.val < 5 then 0 else 9296380))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977639 else 0)) else (if i.val < 10 then 7370935 else (if i.val < 11 then 0 else 112795)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27845 else 0)) else (if i.val < 16 then 1726205 else (if i.val < 17 then 0 else 1681))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 376 else 0)) else (if i.val < 22 then 342100 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82256 else 0)) else (if i.val < 28 then 412866 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27490)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109907 else 0)))))

private theorem e2MarkRow063_checked : e2RoundedMul e2GridScale 47 e2LocalRow063 e2MarkRow062 = e2MarkRow063 := by decide +kernel

private theorem e2MarkRow063_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix063 = e2MarkRow063 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 307 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix062) = _
  rw [e2MarkRow062_exact, e2LocalRow063_checked, e2MarkRow063_checked]

private def e2PrimePrefix064 : List ℕ := 311 :: e2PrimePrefix063

private def e2LocalRow064 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268432680 else 0)) else (if i.val < 4 then 2766 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow064_checked : e2LocalRoundedPrime e2GridScale 47 311 3 = e2LocalRow064 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow064 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184719301 else 0)) else (if i.val < 4 then 62142594 else (if i.val < 5 then 0 else 9296283))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977618 else 0)) else (if i.val < 10 then 7371499 else (if i.val < 11 then 0 else 112793)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27844 else 0)) else (if i.val < 16 then 1726282 else (if i.val < 17 then 0 else 1680))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 375 else 0)) else (if i.val < 22 then 342116 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82255 else 0)) else (if i.val < 28 then 412937 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27489)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109923 else 0)))))

private theorem e2MarkRow064_checked : e2RoundedMul e2GridScale 47 e2LocalRow064 e2MarkRow063 = e2MarkRow064 := by decide +kernel

private theorem e2MarkRow064_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix064 = e2MarkRow064 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 311 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix063) = _
  rw [e2MarkRow063_exact, e2LocalRow064_checked, e2MarkRow064_checked]

private def e2PrimePrefix065 : List ℕ := 313 :: e2PrimePrefix064

private def e2LocalRow065 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268432715 else 0)) else (if i.val < 4 then 2731 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow065_checked : e2LocalRoundedPrime e2GridScale 47 313 3 = e2LocalRow065 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow065 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184717414 else 0)) else (if i.val < 4 then 62143838 else (if i.val < 5 then 0 else 9296188))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977597 else 0)) else (if i.val < 10 then 7372055 else (if i.val < 11 then 0 else 112791)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27843 else 0)) else (if i.val < 16 then 1726358 else (if i.val < 17 then 0 else 1679))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 374 else 0)) else (if i.val < 22 then 342132 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82254 else 0)) else (if i.val < 28 then 413007 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27488)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109939 else 0)))))

private theorem e2MarkRow065_checked : e2RoundedMul e2GridScale 47 e2LocalRow065 e2MarkRow064 = e2MarkRow065 := by decide +kernel

private theorem e2MarkRow065_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix065 = e2MarkRow065 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 313 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix064) = _
  rw [e2MarkRow064_exact, e2LocalRow065_checked, e2MarkRow065_checked]

private def e2PrimePrefix066 : List ℕ := 317 :: e2PrimePrefix065

private def e2LocalRow066 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268432784 else 0)) else (if i.val < 4 then 2662 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow066_checked : e2LocalRoundedPrime e2GridScale 47 317 3 = e2LocalRow066 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow066 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184715575 else 0)) else (if i.val < 4 then 62145051 else (if i.val < 5 then 0 else 9296095))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977577 else 0)) else (if i.val < 10 then 7372597 else (if i.val < 11 then 0 else 112789)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27842 else 0)) else (if i.val < 16 then 1726433 else (if i.val < 17 then 0 else 1678))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 373 else 0)) else (if i.val < 22 then 342148 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82253 else 0)) else (if i.val < 28 then 413075 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27487)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109955 else 0)))))

private theorem e2MarkRow066_checked : e2RoundedMul e2GridScale 47 e2LocalRow066 e2MarkRow065 = e2MarkRow066 := by decide +kernel

private theorem e2MarkRow066_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix066 = e2MarkRow066 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 317 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix065) = _
  rw [e2MarkRow065_exact, e2LocalRow066_checked, e2MarkRow066_checked]

private def e2PrimePrefix067 : List ℕ := 331 :: e2PrimePrefix066

private def e2LocalRow067 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433005 else 0)) else (if i.val < 4 then 2442 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow067_checked : e2LocalRoundedPrime e2GridScale 47 331 3 = e2LocalRow067 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow067 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184713888 else 0)) else (if i.val < 4 then 62146163 else (if i.val < 5 then 0 else 9296010))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977558 else 0)) else (if i.val < 10 then 7373095 else (if i.val < 11 then 0 else 112787)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27841 else 0)) else (if i.val < 16 then 1726501 else (if i.val < 17 then 0 else 1677))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 372 else 0)) else (if i.val < 22 then 342162 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82252 else 0)) else (if i.val < 28 then 413138 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27486)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109969 else 0)))))

private theorem e2MarkRow067_checked : e2RoundedMul e2GridScale 47 e2LocalRow067 e2MarkRow066 = e2MarkRow067 := by decide +kernel

private theorem e2MarkRow067_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix067 = e2MarkRow067 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 331 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix066) = _
  rw [e2MarkRow066_exact, e2LocalRow067_checked, e2MarkRow067_checked]

private def e2PrimePrefix068 : List ℕ := 337 :: e2PrimePrefix067

private def e2LocalRow068 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433091 else 0)) else (if i.val < 4 then 2356 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow068_checked : e2LocalRoundedPrime e2GridScale 47 337 3 = e2LocalRow068 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow068 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184712260 else 0)) else (if i.val < 4 then 62147236 else (if i.val < 5 then 0 else 9295928))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977540 else 0)) else (if i.val < 10 then 7373575 else (if i.val < 11 then 0 else 112786)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27840 else 0)) else (if i.val < 16 then 1726567 else (if i.val < 17 then 0 else 1676))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 371 else 0)) else (if i.val < 22 then 342176 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82251 else 0)) else (if i.val < 28 then 413199 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27485)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109983 else 0)))))

private theorem e2MarkRow068_checked : e2RoundedMul e2GridScale 47 e2LocalRow068 e2MarkRow067 = e2MarkRow068 := by decide +kernel

private theorem e2MarkRow068_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix068 = e2MarkRow068 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 337 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix067) = _
  rw [e2MarkRow067_exact, e2LocalRow068_checked, e2MarkRow068_checked]

private def e2PrimePrefix069 : List ℕ := 347 :: e2PrimePrefix068

private def e2LocalRow069 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433225 else 0)) else (if i.val < 4 then 2222 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow069_checked : e2LocalRoundedPrime e2GridScale 47 347 3 = e2LocalRow069 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow069 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184710724 else 0)) else (if i.val < 4 then 62148248 else (if i.val < 5 then 0 else 9295850))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977523 else 0)) else (if i.val < 10 then 7374028 else (if i.val < 11 then 0 else 112785)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27839 else 0)) else (if i.val < 16 then 1726629 else (if i.val < 17 then 0 else 1675))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 370 else 0)) else (if i.val < 22 then 342189 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82250 else 0)) else (if i.val < 28 then 413256 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27484)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 109996 else 0)))))

private theorem e2MarkRow069_checked : e2RoundedMul e2GridScale 47 e2LocalRow069 e2MarkRow068 = e2MarkRow069 := by decide +kernel

private theorem e2MarkRow069_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix069 = e2MarkRow069 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 347 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix068) = _
  rw [e2MarkRow068_exact, e2LocalRow069_checked, e2MarkRow069_checked]

private def e2PrimePrefix070 : List ℕ := 349 :: e2PrimePrefix069

private def e2LocalRow070 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433251 else 0)) else (if i.val < 4 then 2197 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow070_checked : e2LocalRoundedPrime e2GridScale 47 349 3 = e2LocalRow070 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow070 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184709206 else 0)) else (if i.val < 4 then 62149249 else (if i.val < 5 then 0 else 9295773))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977506 else 0)) else (if i.val < 10 then 7374476 else (if i.val < 11 then 0 else 112784)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27838 else 0)) else (if i.val < 16 then 1726690 else (if i.val < 17 then 0 else 1674))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 369 else 0)) else (if i.val < 22 then 342202 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82249 else 0)) else (if i.val < 28 then 413312 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27483)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110009 else 0)))))

private theorem e2MarkRow070_checked : e2RoundedMul e2GridScale 47 e2LocalRow070 e2MarkRow069 = e2MarkRow070 := by decide +kernel

private theorem e2MarkRow070_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix070 = e2MarkRow070 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 349 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix069) = _
  rw [e2MarkRow069_exact, e2LocalRow070_checked, e2MarkRow070_checked]

private def e2PrimePrefix071 : List ℕ := 353 :: e2PrimePrefix070

private def e2LocalRow071 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433301 else 0)) else (if i.val < 4 then 2148 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow071_checked : e2LocalRoundedPrime e2GridScale 47 353 3 = e2LocalRow071 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow071 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184707723 else 0)) else (if i.val < 4 then 62150228 else (if i.val < 5 then 0 else 9295698))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977490 else 0)) else (if i.val < 10 then 7374914 else (if i.val < 11 then 0 else 112783)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27837 else 0)) else (if i.val < 16 then 1726750 else (if i.val < 17 then 0 else 1673))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 368 else 0)) else (if i.val < 22 then 342215 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82248 else 0)) else (if i.val < 28 then 413367 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27482)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110021 else 0)))))

private theorem e2MarkRow071_checked : e2RoundedMul e2GridScale 47 e2LocalRow071 e2MarkRow070 = e2MarkRow071 := by decide +kernel

private theorem e2MarkRow071_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix071 = e2MarkRow071 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 353 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix070) = _
  rw [e2MarkRow070_exact, e2LocalRow071_checked, e2MarkRow071_checked]

private def e2PrimePrefix072 : List ℕ := 359 :: e2PrimePrefix071

private def e2LocalRow072 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433372 else 0)) else (if i.val < 4 then 2077 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow072_checked : e2LocalRoundedPrime e2GridScale 47 359 3 = e2LocalRow072 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow072 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184706289 else 0)) else (if i.val < 4 then 62151174 else (if i.val < 5 then 0 else 9295625))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977474 else 0)) else (if i.val < 10 then 7375337 else (if i.val < 11 then 0 else 112782)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27836 else 0)) else (if i.val < 16 then 1726808 else (if i.val < 17 then 0 else 1672))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 367 else 0)) else (if i.val < 22 then 342227 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82247 else 0)) else (if i.val < 28 then 413420 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27481)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110033 else 0)))))

private theorem e2MarkRow072_checked : e2RoundedMul e2GridScale 47 e2LocalRow072 e2MarkRow071 = e2MarkRow072 := by decide +kernel

private theorem e2MarkRow072_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix072 = e2MarkRow072 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 359 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix071) = _
  rw [e2MarkRow071_exact, e2LocalRow072_checked, e2MarkRow072_checked]

private def e2PrimePrefix073 : List ℕ := 367 :: e2PrimePrefix072

private def e2LocalRow073 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433462 else 0)) else (if i.val < 4 then 1987 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow073_checked : e2LocalRoundedPrime e2GridScale 47 367 3 = e2LocalRow073 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow073 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184704916 else 0)) else (if i.val < 4 then 62152079 else (if i.val < 5 then 0 else 9295555))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977459 else 0)) else (if i.val < 10 then 7375742 else (if i.val < 11 then 0 else 112781)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27835 else 0)) else (if i.val < 16 then 1726863 else (if i.val < 17 then 0 else 1671))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 366 else 0)) else (if i.val < 22 then 342239 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82246 else 0)) else (if i.val < 28 then 413471 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27480)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110044 else 0)))))

private theorem e2MarkRow073_checked : e2RoundedMul e2GridScale 47 e2LocalRow073 e2MarkRow072 = e2MarkRow073 := by decide +kernel

private theorem e2MarkRow073_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix073 = e2MarkRow073 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 367 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix072) = _
  rw [e2MarkRow072_exact, e2LocalRow073_checked, e2MarkRow073_checked]

private def e2PrimePrefix074 : List ℕ := 373 :: e2PrimePrefix073

private def e2LocalRow074 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433525 else 0)) else (if i.val < 4 then 1924 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow074_checked : e2LocalRoundedPrime e2GridScale 47 373 3 = e2LocalRow074 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow074 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184703587 else 0)) else (if i.val < 4 then 62152955 else (if i.val < 5 then 0 else 9295488))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977444 else 0)) else (if i.val < 10 then 7376134 else (if i.val < 11 then 0 else 112780)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27834 else 0)) else (if i.val < 16 then 1726917 else (if i.val < 17 then 0 else 1670))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 365 else 0)) else (if i.val < 22 then 342250 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82245 else 0)) else (if i.val < 28 then 413520 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27479)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110055 else 0)))))

private theorem e2MarkRow074_checked : e2RoundedMul e2GridScale 47 e2LocalRow074 e2MarkRow073 = e2MarkRow074 := by decide +kernel

private theorem e2MarkRow074_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix074 = e2MarkRow074 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 373 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix073) = _
  rw [e2MarkRow073_exact, e2LocalRow074_checked, e2MarkRow074_checked]

private def e2PrimePrefix075 : List ℕ := 379 :: e2PrimePrefix074

private def e2LocalRow075 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433587 else 0)) else (if i.val < 4 then 1863 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow075_checked : e2LocalRoundedPrime e2GridScale 47 379 3 = e2LocalRow075 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow075 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184702300 else 0)) else (if i.val < 4 then 62153804 else (if i.val < 5 then 0 else 9295423))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977430 else 0)) else (if i.val < 10 then 7376513 else (if i.val < 11 then 0 else 112779)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27833 else 0)) else (if i.val < 16 then 1726969 else (if i.val < 17 then 0 else 1669))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 364 else 0)) else (if i.val < 22 then 342261 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82244 else 0)) else (if i.val < 28 then 413568 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27478)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110066 else 0)))))

private theorem e2MarkRow075_checked : e2RoundedMul e2GridScale 47 e2LocalRow075 e2MarkRow074 = e2MarkRow075 := by decide +kernel

private theorem e2MarkRow075_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix075 = e2MarkRow075 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 379 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix074) = _
  rw [e2MarkRow074_exact, e2LocalRow075_checked, e2MarkRow075_checked]

private def e2PrimePrefix076 : List ℕ := 383 :: e2PrimePrefix075

private def e2LocalRow076 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433625 else 0)) else (if i.val < 4 then 1825 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow076_checked : e2LocalRoundedPrime e2GridScale 47 383 3 = e2LocalRow076 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow076 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184701040 else 0)) else (if i.val < 4 then 62154635 else (if i.val < 5 then 0 else 9295359))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977416 else 0)) else (if i.val < 10 then 7376885 else (if i.val < 11 then 0 else 112778)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27832 else 0)) else (if i.val < 16 then 1727020 else (if i.val < 17 then 0 else 1668))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 363 else 0)) else (if i.val < 22 then 342272 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82243 else 0)) else (if i.val < 28 then 413615 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27477)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110076 else 0)))))

private theorem e2MarkRow076_checked : e2RoundedMul e2GridScale 47 e2LocalRow076 e2MarkRow075 = e2MarkRow076 := by decide +kernel

private theorem e2MarkRow076_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix076 = e2MarkRow076 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 383 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix075) = _
  rw [e2MarkRow075_exact, e2LocalRow076_checked, e2MarkRow076_checked]

private def e2PrimePrefix077 : List ℕ := 389 :: e2PrimePrefix076

private def e2LocalRow077 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433681 else 0)) else (if i.val < 4 then 1769 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow077_checked : e2LocalRoundedPrime e2GridScale 47 389 3 = e2LocalRow077 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow077 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184699818 else 0)) else (if i.val < 4 then 62155441 else (if i.val < 5 then 0 else 9295297))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977402 else 0)) else (if i.val < 10 then 7377245 else (if i.val < 11 then 0 else 112777)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27831 else 0)) else (if i.val < 16 then 1727069 else (if i.val < 17 then 0 else 1667))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 362 else 0)) else (if i.val < 22 then 342282 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82242 else 0)) else (if i.val < 28 then 413660 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27476)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110086 else 0)))))

private theorem e2MarkRow077_checked : e2RoundedMul e2GridScale 47 e2LocalRow077 e2MarkRow076 = e2MarkRow077 := by decide +kernel

private theorem e2MarkRow077_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix077 = e2MarkRow077 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 389 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix076) = _
  rw [e2MarkRow076_exact, e2LocalRow077_checked, e2MarkRow077_checked]

private def e2PrimePrefix078 : List ℕ := 397 :: e2PrimePrefix077

private def e2LocalRow078 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433752 else 0)) else (if i.val < 4 then 1698 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow078_checked : e2LocalRoundedPrime e2GridScale 47 397 3 = e2LocalRow078 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow078 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184698645 else 0)) else (if i.val < 4 then 62156214 else (if i.val < 5 then 0 else 9295237))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977389 else 0)) else (if i.val < 10 then 7377591 else (if i.val < 11 then 0 else 112776)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27830 else 0)) else (if i.val < 16 then 1727116 else (if i.val < 17 then 0 else 1666))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 361 else 0)) else (if i.val < 22 then 342292 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82241 else 0)) else (if i.val < 28 then 413704 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27475)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110096 else 0)))))

private theorem e2MarkRow078_checked : e2RoundedMul e2GridScale 47 e2LocalRow078 e2MarkRow077 = e2MarkRow078 := by decide +kernel

private theorem e2MarkRow078_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix078 = e2MarkRow078 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 397 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix077) = _
  rw [e2MarkRow077_exact, e2LocalRow078_checked, e2MarkRow078_checked]

private def e2PrimePrefix079 : List ℕ := 401 :: e2PrimePrefix078

private def e2LocalRow079 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433785 else 0)) else (if i.val < 4 then 1665 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow079_checked : e2LocalRoundedPrime e2GridScale 47 401 3 = e2LocalRow079 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow079 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184697495 else 0)) else (if i.val < 4 then 62156972 else (if i.val < 5 then 0 else 9295179))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977376 else 0)) else (if i.val < 10 then 7377930 else (if i.val < 11 then 0 else 112775)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27829 else 0)) else (if i.val < 16 then 1727162 else (if i.val < 17 then 0 else 1665))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 360 else 0)) else (if i.val < 22 then 342302 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82240 else 0)) else (if i.val < 28 then 413747 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27474)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110106 else 0)))))

private theorem e2MarkRow079_checked : e2RoundedMul e2GridScale 47 e2LocalRow079 e2MarkRow078 = e2MarkRow079 := by decide +kernel

private theorem e2MarkRow079_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix079 = e2MarkRow079 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 401 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix078) = _
  rw [e2MarkRow078_exact, e2LocalRow079_checked, e2MarkRow079_checked]

private def e2PrimePrefix080 : List ℕ := 409 :: e2PrimePrefix079

private def e2LocalRow080 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433850 else 0)) else (if i.val < 4 then 1600 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow080_checked : e2LocalRoundedPrime e2GridScale 47 409 3 = e2LocalRow080 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow080 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184696389 else 0)) else (if i.val < 4 then 62157701 else (if i.val < 5 then 0 else 9295123))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977364 else 0)) else (if i.val < 10 then 7378256 else (if i.val < 11 then 0 else 112774)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27828 else 0)) else (if i.val < 16 then 1727207 else (if i.val < 17 then 0 else 1664))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 359 else 0)) else (if i.val < 22 then 342311 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82239 else 0)) else (if i.val < 28 then 413788 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27473)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110115 else 0)))))

private theorem e2MarkRow080_checked : e2RoundedMul e2GridScale 47 e2LocalRow080 e2MarkRow079 = e2MarkRow080 := by decide +kernel

private theorem e2MarkRow080_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix080 = e2MarkRow080 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 409 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix079) = _
  rw [e2MarkRow079_exact, e2LocalRow080_checked, e2MarkRow080_checked]

private def e2PrimePrefix081 : List ℕ := 419 :: e2PrimePrefix080

private def e2LocalRow081 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433926 else 0)) else (if i.val < 4 then 1525 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow081_checked : e2LocalRoundedPrime e2GridScale 47 419 3 = e2LocalRow081 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow081 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184695336 else 0)) else (if i.val < 4 then 62158395 else (if i.val < 5 then 0 else 9295070))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977352 else 0)) else (if i.val < 10 then 7378567 else (if i.val < 11 then 0 else 112773)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27827 else 0)) else (if i.val < 16 then 1727249 else (if i.val < 17 then 0 else 1663))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 358 else 0)) else (if i.val < 22 then 342320 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82238 else 0)) else (if i.val < 28 then 413827 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27472)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110124 else 0)))))

private theorem e2MarkRow081_checked : e2RoundedMul e2GridScale 47 e2LocalRow081 e2MarkRow080 = e2MarkRow081 := by decide +kernel

private theorem e2MarkRow081_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix081 = e2MarkRow081 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 419 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix080) = _
  rw [e2MarkRow080_exact, e2LocalRow081_checked, e2MarkRow081_checked]

private def e2PrimePrefix082 : List ℕ := 421 :: e2PrimePrefix081

private def e2LocalRow082 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268433941 else 0)) else (if i.val < 4 then 1510 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow082_checked : e2LocalRoundedPrime e2GridScale 47 421 3 = e2LocalRow082 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow082 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184694293 else 0)) else (if i.val < 4 then 62159083 else (if i.val < 5 then 0 else 9295017))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977340 else 0)) else (if i.val < 10 then 7378875 else (if i.val < 11 then 0 else 112772)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27826 else 0)) else (if i.val < 16 then 1727291 else (if i.val < 17 then 0 else 1662))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 357 else 0)) else (if i.val < 22 then 342329 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82237 else 0)) else (if i.val < 28 then 413866 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27471)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110133 else 0)))))

private theorem e2MarkRow082_checked : e2RoundedMul e2GridScale 47 e2LocalRow082 e2MarkRow081 = e2MarkRow082 := by decide +kernel

private theorem e2MarkRow082_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix082 = e2MarkRow082 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 421 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix081) = _
  rw [e2MarkRow081_exact, e2LocalRow082_checked, e2MarkRow082_checked]

private def e2PrimePrefix083 : List ℕ := 431 :: e2PrimePrefix082

private def e2LocalRow083 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434010 else 0)) else (if i.val < 4 then 1441 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow083_checked : e2LocalRoundedPrime e2GridScale 47 431 3 = e2LocalRow083 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow083 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184693298 else 0)) else (if i.val < 4 then 62159739 else (if i.val < 5 then 0 else 9294966))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977329 else 0)) else (if i.val < 10 then 7379168 else (if i.val < 11 then 0 else 112771)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27825 else 0)) else (if i.val < 16 then 1727331 else (if i.val < 17 then 0 else 1661))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 356 else 0)) else (if i.val < 22 then 342337 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82236 else 0)) else (if i.val < 28 then 413903 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27470)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110141 else 0)))))

private theorem e2MarkRow083_checked : e2RoundedMul e2GridScale 47 e2LocalRow083 e2MarkRow082 = e2MarkRow083 := by decide +kernel

private theorem e2MarkRow083_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix083 = e2MarkRow083 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 431 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix082) = _
  rw [e2MarkRow082_exact, e2LocalRow083_checked, e2MarkRow083_checked]

private def e2PrimePrefix084 : List ℕ := 433 :: e2PrimePrefix083

private def e2LocalRow084 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434023 else 0)) else (if i.val < 4 then 1428 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow084_checked : e2LocalRoundedPrime e2GridScale 47 433 3 = e2LocalRow084 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow084 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184692312 else 0)) else (if i.val < 4 then 62160389 else (if i.val < 5 then 0 else 9294916))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977318 else 0)) else (if i.val < 10 then 7379459 else (if i.val < 11 then 0 else 112770)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27824 else 0)) else (if i.val < 16 then 1727371 else (if i.val < 17 then 0 else 1660))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 355 else 0)) else (if i.val < 22 then 342345 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82235 else 0)) else (if i.val < 28 then 413940 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27469)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110149 else 0)))))

private theorem e2MarkRow084_checked : e2RoundedMul e2GridScale 47 e2LocalRow084 e2MarkRow083 = e2MarkRow084 := by decide +kernel

private theorem e2MarkRow084_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix084 = e2MarkRow084 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 433 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix083) = _
  rw [e2MarkRow083_exact, e2LocalRow084_checked, e2MarkRow084_checked]

private def e2PrimePrefix085 : List ℕ := 439 :: e2PrimePrefix084

private def e2LocalRow085 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434062 else 0)) else (if i.val < 4 then 1389 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow085_checked : e2LocalRoundedPrime e2GridScale 47 439 3 = e2LocalRow085 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow085 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184691352 else 0)) else (if i.val < 4 then 62161021 else (if i.val < 5 then 0 else 9294867))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977307 else 0)) else (if i.val < 10 then 7379742 else (if i.val < 11 then 0 else 112769)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27823 else 0)) else (if i.val < 16 then 1727410 else (if i.val < 17 then 0 else 1659))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 354 else 0)) else (if i.val < 22 then 342353 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82234 else 0)) else (if i.val < 28 then 413976 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27468)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110157 else 0)))))

private theorem e2MarkRow085_checked : e2RoundedMul e2GridScale 47 e2LocalRow085 e2MarkRow084 = e2MarkRow085 := by decide +kernel

private theorem e2MarkRow085_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix085 = e2MarkRow085 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 439 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix084) = _
  rw [e2MarkRow084_exact, e2LocalRow085_checked, e2MarkRow085_checked]

private def e2PrimePrefix086 : List ℕ := 443 :: e2PrimePrefix085

private def e2LocalRow086 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434087 else 0)) else (if i.val < 4 then 1364 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow086_checked : e2LocalRoundedPrime e2GridScale 47 443 3 = e2LocalRow086 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow086 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184690410 else 0)) else (if i.val < 4 then 62161642 else (if i.val < 5 then 0 else 9294819))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977296 else 0)) else (if i.val < 10 then 7380020 else (if i.val < 11 then 0 else 112768)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27822 else 0)) else (if i.val < 16 then 1727448 else (if i.val < 17 then 0 else 1658))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 353 else 0)) else (if i.val < 22 then 342361 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82233 else 0)) else (if i.val < 28 then 414011 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27467)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110165 else 0)))))

private theorem e2MarkRow086_checked : e2RoundedMul e2GridScale 47 e2LocalRow086 e2MarkRow085 = e2MarkRow086 := by decide +kernel

private theorem e2MarkRow086_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix086 = e2MarkRow086 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 443 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix085) = _
  rw [e2MarkRow085_exact, e2LocalRow086_checked, e2MarkRow086_checked]

private def e2PrimePrefix087 : List ℕ := 449 :: e2PrimePrefix086

private def e2LocalRow087 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434124 else 0)) else (if i.val < 4 then 1328 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow087_checked : e2LocalRoundedPrime e2GridScale 47 449 3 = e2LocalRow087 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow087 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184689493 else 0)) else (if i.val < 4 then 62162247 else (if i.val < 5 then 0 else 9294772))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977286 else 0)) else (if i.val < 10 then 7380290 else (if i.val < 11 then 0 else 112767)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27821 else 0)) else (if i.val < 16 then 1727485 else (if i.val < 17 then 0 else 1657))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 352 else 0)) else (if i.val < 22 then 342369 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82232 else 0)) else (if i.val < 28 then 414045 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27466)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110172 else 0)))))

private theorem e2MarkRow087_checked : e2RoundedMul e2GridScale 47 e2LocalRow087 e2MarkRow086 = e2MarkRow087 := by decide +kernel

private theorem e2MarkRow087_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix087 = e2MarkRow087 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 449 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix086) = _
  rw [e2MarkRow086_exact, e2LocalRow087_checked, e2MarkRow087_checked]

private def e2PrimePrefix088 : List ℕ := 457 :: e2PrimePrefix087

private def e2LocalRow088 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434169 else 0)) else (if i.val < 4 then 1282 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow088_checked : e2LocalRoundedPrime e2GridScale 47 457 3 = e2LocalRow088 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow088 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184688607 else 0)) else (if i.val < 4 then 62162831 else (if i.val < 5 then 0 else 9294727))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977276 else 0)) else (if i.val < 10 then 7380551 else (if i.val < 11 then 0 else 112766)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27820 else 0)) else (if i.val < 16 then 1727521 else (if i.val < 17 then 0 else 1656))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 351 else 0)) else (if i.val < 22 then 342376 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82231 else 0)) else (if i.val < 28 then 414078 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27465)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110179 else 0)))))

private theorem e2MarkRow088_checked : e2RoundedMul e2GridScale 47 e2LocalRow088 e2MarkRow087 = e2MarkRow088 := by decide +kernel

private theorem e2MarkRow088_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix088 = e2MarkRow088 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 457 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix087) = _
  rw [e2MarkRow087_exact, e2LocalRow088_checked, e2MarkRow088_checked]

private def e2PrimePrefix089 : List ℕ := 461 :: e2PrimePrefix088

private def e2LocalRow089 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434192 else 0)) else (if i.val < 4 then 1260 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow089_checked : e2LocalRoundedPrime e2GridScale 47 461 3 = e2LocalRow089 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow089 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184687737 else 0)) else (if i.val < 4 then 62163405 else (if i.val < 5 then 0 else 9294683))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977266 else 0)) else (if i.val < 10 then 7380808 else (if i.val < 11 then 0 else 112765)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27819 else 0)) else (if i.val < 16 then 1727556 else (if i.val < 17 then 0 else 1655))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 350 else 0)) else (if i.val < 22 then 342383 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82230 else 0)) else (if i.val < 28 then 414110 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27464)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110186 else 0)))))

private theorem e2MarkRow089_checked : e2RoundedMul e2GridScale 47 e2LocalRow089 e2MarkRow088 = e2MarkRow089 := by decide +kernel

private theorem e2MarkRow089_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix089 = e2MarkRow089 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 461 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix088) = _
  rw [e2MarkRow088_exact, e2LocalRow089_checked, e2MarkRow089_checked]

private def e2PrimePrefix090 : List ℕ := 463 :: e2PrimePrefix089

private def e2LocalRow090 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434202 else 0)) else (if i.val < 4 then 1249 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow090_checked : e2LocalRoundedPrime e2GridScale 47 463 3 = e2LocalRow090 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow090 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184686874 else 0)) else (if i.val < 4 then 62163973 else (if i.val < 5 then 0 else 9294639))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977256 else 0)) else (if i.val < 10 then 7381062 else (if i.val < 11 then 0 else 112764)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27818 else 0)) else (if i.val < 16 then 1727591 else (if i.val < 17 then 0 else 1654))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 349 else 0)) else (if i.val < 22 then 342390 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82229 else 0)) else (if i.val < 28 then 414142 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27463)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110193 else 0)))))

private theorem e2MarkRow090_checked : e2RoundedMul e2GridScale 47 e2LocalRow090 e2MarkRow089 = e2MarkRow090 := by decide +kernel

private theorem e2MarkRow090_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix090 = e2MarkRow090 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 463 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix089) = _
  rw [e2MarkRow089_exact, e2LocalRow090_checked, e2MarkRow090_checked]

private def e2PrimePrefix091 : List ℕ := 467 :: e2PrimePrefix090

private def e2LocalRow091 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434224 else 0)) else (if i.val < 4 then 1228 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow091_checked : e2LocalRoundedPrime e2GridScale 47 467 3 = e2LocalRow091 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow091 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184686026 else 0)) else (if i.val < 4 then 62164532 else (if i.val < 5 then 0 else 9294596))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977246 else 0)) else (if i.val < 10 then 7381312 else (if i.val < 11 then 0 else 112763)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27817 else 0)) else (if i.val < 16 then 1727625 else (if i.val < 17 then 0 else 1653))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 348 else 0)) else (if i.val < 22 then 342397 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82228 else 0)) else (if i.val < 28 then 414173 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27462)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110200 else 0)))))

private theorem e2MarkRow091_checked : e2RoundedMul e2GridScale 47 e2LocalRow091 e2MarkRow090 = e2MarkRow091 := by decide +kernel

private theorem e2MarkRow091_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix091 = e2MarkRow091 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 467 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix090) = _
  rw [e2MarkRow090_exact, e2LocalRow091_checked, e2MarkRow091_checked]

private def e2PrimePrefix092 : List ℕ := 479 :: e2PrimePrefix091

private def e2LocalRow092 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434285 else 0)) else (if i.val < 4 then 1167 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow092_checked : e2LocalRoundedPrime e2GridScale 47 479 3 = e2LocalRow092 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow092 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184685220 else 0)) else (if i.val < 4 then 62165063 else (if i.val < 5 then 0 else 9294555))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977237 else 0)) else (if i.val < 10 then 7381550 else (if i.val < 11 then 0 else 112762)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27816 else 0)) else (if i.val < 16 then 1727657 else (if i.val < 17 then 0 else 1652))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 347 else 0)) else (if i.val < 22 then 342404 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82227 else 0)) else (if i.val < 28 then 414203 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27461)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110207 else 0)))))

private theorem e2MarkRow092_checked : e2RoundedMul e2GridScale 47 e2LocalRow092 e2MarkRow091 = e2MarkRow092 := by decide +kernel

private theorem e2MarkRow092_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix092 = e2MarkRow092 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 479 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix091) = _
  rw [e2MarkRow091_exact, e2LocalRow092_checked, e2MarkRow092_checked]

private def e2PrimePrefix093 : List ℕ := 487 :: e2PrimePrefix092

private def e2LocalRow093 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434323 else 0)) else (if i.val < 4 then 1129 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow093_checked : e2LocalRoundedPrime e2GridScale 47 487 3 = e2LocalRow093 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow093 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184684440 else 0)) else (if i.val < 4 then 62165577 else (if i.val < 5 then 0 else 9294515))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977228 else 0)) else (if i.val < 10 then 7381780 else (if i.val < 11 then 0 else 112761)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27815 else 0)) else (if i.val < 16 then 1727688 else (if i.val < 17 then 0 else 1651))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 346 else 0)) else (if i.val < 22 then 342410 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82226 else 0)) else (if i.val < 28 then 414232 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27460)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110213 else 0)))))

private theorem e2MarkRow093_checked : e2RoundedMul e2GridScale 47 e2LocalRow093 e2MarkRow092 = e2MarkRow093 := by decide +kernel

private theorem e2MarkRow093_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix093 = e2MarkRow093 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 487 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix092) = _
  rw [e2MarkRow092_exact, e2LocalRow093_checked, e2MarkRow093_checked]

private def e2PrimePrefix094 : List ℕ := 491 :: e2PrimePrefix093

private def e2LocalRow094 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434342 else 0)) else (if i.val < 4 then 1111 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow094_checked : e2LocalRoundedPrime e2GridScale 47 491 3 = e2LocalRow094 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow094 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184683673 else 0)) else (if i.val < 4 then 62166083 else (if i.val < 5 then 0 else 9294476))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977219 else 0)) else (if i.val < 10 then 7382006 else (if i.val < 11 then 0 else 112760)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27814 else 0)) else (if i.val < 16 then 1727719 else (if i.val < 17 then 0 else 1650))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 345 else 0)) else (if i.val < 22 then 342416 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82225 else 0)) else (if i.val < 28 then 414260 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27459)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110219 else 0)))))

private theorem e2MarkRow094_checked : e2RoundedMul e2GridScale 47 e2LocalRow094 e2MarkRow093 = e2MarkRow094 := by decide +kernel

private theorem e2MarkRow094_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix094 = e2MarkRow094 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 491 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix093) = _
  rw [e2MarkRow093_exact, e2LocalRow094_checked, e2MarkRow094_checked]

private def e2PrimePrefix095 : List ℕ := 499 :: e2PrimePrefix094

private def e2LocalRow095 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434377 else 0)) else (if i.val < 4 then 1075 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow095_checked : e2LocalRoundedPrime e2GridScale 47 499 3 = e2LocalRow095 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow095 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184682930 else 0)) else (if i.val < 4 then 62166572 else (if i.val < 5 then 0 else 9294438))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977211 else 0)) else (if i.val < 10 then 7382225 else (if i.val < 11 then 0 else 112759)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27813 else 0)) else (if i.val < 16 then 1727749 else (if i.val < 17 then 0 else 1649))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 344 else 0)) else (if i.val < 22 then 342422 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82224 else 0)) else (if i.val < 28 then 414287 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27458)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110225 else 0)))))

private theorem e2MarkRow095_checked : e2RoundedMul e2GridScale 47 e2LocalRow095 e2MarkRow094 = e2MarkRow095 := by decide +kernel

private theorem e2MarkRow095_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix095 = e2MarkRow095 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 499 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix094) = _
  rw [e2MarkRow094_exact, e2LocalRow095_checked, e2MarkRow095_checked]

private def e2PrimePrefix096 : List ℕ := 503 :: e2PrimePrefix095

private def e2LocalRow096 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434394 else 0)) else (if i.val < 4 then 1058 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow096_checked : e2LocalRoundedPrime e2GridScale 47 503 3 = e2LocalRow096 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow096 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184682199 else 0)) else (if i.val < 4 then 62167053 else (if i.val < 5 then 0 else 9294401))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977203 else 0)) else (if i.val < 10 then 7382440 else (if i.val < 11 then 0 else 112758)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27812 else 0)) else (if i.val < 16 then 1727778 else (if i.val < 17 then 0 else 1648))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 343 else 0)) else (if i.val < 22 then 342428 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82223 else 0)) else (if i.val < 28 then 414314 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27457)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110231 else 0)))))

private theorem e2MarkRow096_checked : e2RoundedMul e2GridScale 47 e2LocalRow096 e2MarkRow095 = e2MarkRow096 := by decide +kernel

private theorem e2MarkRow096_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix096 = e2MarkRow096 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 503 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix095) = _
  rw [e2MarkRow095_exact, e2LocalRow096_checked, e2MarkRow096_checked]

private def e2PrimePrefix097 : List ℕ := 509 :: e2PrimePrefix096

private def e2LocalRow097 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434418 else 0)) else (if i.val < 4 then 1034 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow097_checked : e2LocalRoundedPrime e2GridScale 47 509 3 = e2LocalRow097 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow097 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184681484 else 0)) else (if i.val < 4 then 62167523 else (if i.val < 5 then 0 else 9294365))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977195 else 0)) else (if i.val < 10 then 7382650 else (if i.val < 11 then 0 else 112757)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27811 else 0)) else (if i.val < 16 then 1727807 else (if i.val < 17 then 0 else 1647))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 342 else 0)) else (if i.val < 22 then 342434 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82222 else 0)) else (if i.val < 28 then 414340 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27456)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110237 else 0)))))

private theorem e2MarkRow097_checked : e2RoundedMul e2GridScale 47 e2LocalRow097 e2MarkRow096 = e2MarkRow097 := by decide +kernel

private theorem e2MarkRow097_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix097 = e2MarkRow097 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 509 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix096) = _
  rw [e2MarkRow096_exact, e2LocalRow097_checked, e2MarkRow097_checked]

private def e2PrimePrefix098 : List ℕ := 521 :: e2PrimePrefix097

private def e2LocalRow098 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434466 else 0)) else (if i.val < 4 then 987 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow098_checked : e2LocalRoundedPrime e2GridScale 47 521 3 = e2LocalRow098 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow098 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184680802 else 0)) else (if i.val < 4 then 62167972 else (if i.val < 5 then 0 else 9294330))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977187 else 0)) else (if i.val < 10 then 7382851 else (if i.val < 11 then 0 else 112756)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27810 else 0)) else (if i.val < 16 then 1727834 else (if i.val < 17 then 0 else 1646))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 341 else 0)) else (if i.val < 22 then 342440 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82221 else 0)) else (if i.val < 28 then 414365 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27455)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110242 else 0)))))

private theorem e2MarkRow098_checked : e2RoundedMul e2GridScale 47 e2LocalRow098 e2MarkRow097 = e2MarkRow098 := by decide +kernel

private theorem e2MarkRow098_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix098 = e2MarkRow098 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 521 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix097) = _
  rw [e2MarkRow097_exact, e2LocalRow098_checked, e2MarkRow098_checked]

private def e2PrimePrefix099 : List ℕ := 523 :: e2PrimePrefix098

private def e2LocalRow099 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434474 else 0)) else (if i.val < 4 then 979 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow099_checked : e2LocalRoundedPrime e2GridScale 47 523 3 = e2LocalRow099 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow099 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184680126 else 0)) else (if i.val < 4 then 62168418 else (if i.val < 5 then 0 else 9294295))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977179 else 0)) else (if i.val < 10 then 7383050 else (if i.val < 11 then 0 else 112755)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27809 else 0)) else (if i.val < 16 then 1727861 else (if i.val < 17 then 0 else 1645))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 340 else 0)) else (if i.val < 22 then 342445 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82220 else 0)) else (if i.val < 28 then 414390 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27454)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110247 else 0)))))

private theorem e2MarkRow099_checked : e2RoundedMul e2GridScale 47 e2LocalRow099 e2MarkRow098 = e2MarkRow099 := by decide +kernel

private theorem e2MarkRow099_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix099 = e2MarkRow099 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 523 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix098) = _
  rw [e2MarkRow098_exact, e2LocalRow099_checked, e2MarkRow099_checked]

private def e2PrimePrefix100 : List ℕ := 541 :: e2PrimePrefix099

private def e2LocalRow100 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434538 else 0)) else (if i.val < 4 then 915 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow100_checked : e2LocalRoundedPrime e2GridScale 47 541 3 = e2LocalRow100 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow100 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184679494 else 0)) else (if i.val < 4 then 62168834 else (if i.val < 5 then 0 else 9294263))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977172 else 0)) else (if i.val < 10 then 7383236 else (if i.val < 11 then 0 else 112754)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27808 else 0)) else (if i.val < 16 then 1727886 else (if i.val < 17 then 0 else 1644))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 339 else 0)) else (if i.val < 22 then 342450 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82219 else 0)) else (if i.val < 28 then 414413 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27453)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110252 else 0)))))

private theorem e2MarkRow100_checked : e2RoundedMul e2GridScale 47 e2LocalRow100 e2MarkRow099 = e2MarkRow100 := by decide +kernel

private theorem e2MarkRow100_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix100 = e2MarkRow100 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 541 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix099) = _
  rw [e2MarkRow099_exact, e2LocalRow100_checked, e2MarkRow100_checked]

#check e2MarkRow100_exact

private def e2PrimePrefix101 : List ℕ := 547 :: e2PrimePrefix100

private def e2LocalRow101 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434558 else 0)) else (if i.val < 4 then 895 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow101_checked : e2LocalRoundedPrime e2GridScale 47 547 3 = e2LocalRow101 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow101 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184678876 else 0)) else (if i.val < 4 then 62169241 else (if i.val < 5 then 0 else 9294231))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977165 else 0)) else (if i.val < 10 then 7383418 else (if i.val < 11 then 0 else 112753)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27807 else 0)) else (if i.val < 16 then 1727911 else (if i.val < 17 then 0 else 1643))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 338 else 0)) else (if i.val < 22 then 342455 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82218 else 0)) else (if i.val < 28 then 414436 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27452)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110257 else 0)))))

private theorem e2MarkRow101_checked : e2RoundedMul e2GridScale 47 e2LocalRow101 e2MarkRow100 = e2MarkRow101 := by decide +kernel

private theorem e2MarkRow101_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix101 = e2MarkRow101 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 547 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix100) = _
  rw [e2MarkRow100_exact, e2LocalRow101_checked, e2MarkRow101_checked]

private def e2PrimePrefix102 : List ℕ := 557 :: e2PrimePrefix101

private def e2LocalRow102 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434590 else 0)) else (if i.val < 4 then 863 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow102_checked : e2LocalRoundedPrime e2GridScale 47 557 3 = e2LocalRow102 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow102 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184678280 else 0)) else (if i.val < 4 then 62169634 else (if i.val < 5 then 0 else 9294201))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977158 else 0)) else (if i.val < 10 then 7383594 else (if i.val < 11 then 0 else 112752)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27806 else 0)) else (if i.val < 16 then 1727935 else (if i.val < 17 then 0 else 1642))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 337 else 0)) else (if i.val < 22 then 342460 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82217 else 0)) else (if i.val < 28 then 414458 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27451)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110262 else 0)))))

private theorem e2MarkRow102_checked : e2RoundedMul e2GridScale 47 e2LocalRow102 e2MarkRow101 = e2MarkRow102 := by decide +kernel

private theorem e2MarkRow102_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix102 = e2MarkRow102 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 557 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix101) = _
  rw [e2MarkRow101_exact, e2LocalRow102_checked, e2MarkRow102_checked]

private def e2PrimePrefix103 : List ℕ := 563 :: e2PrimePrefix102

private def e2LocalRow103 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434608 else 0)) else (if i.val < 4 then 845 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow103_checked : e2LocalRoundedPrime e2GridScale 47 563 3 = e2LocalRow103 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow103 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184677696 else 0)) else (if i.val < 4 then 62170018 else (if i.val < 5 then 0 else 9294171))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977151 else 0)) else (if i.val < 10 then 7383766 else (if i.val < 11 then 0 else 112751)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27805 else 0)) else (if i.val < 16 then 1727958 else (if i.val < 17 then 0 else 1641))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 336 else 0)) else (if i.val < 22 then 342465 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82216 else 0)) else (if i.val < 28 then 414479 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27450)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110267 else 0)))))

private theorem e2MarkRow103_checked : e2RoundedMul e2GridScale 47 e2LocalRow103 e2MarkRow102 = e2MarkRow103 := by decide +kernel

private theorem e2MarkRow103_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix103 = e2MarkRow103 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 563 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix102) = _
  rw [e2MarkRow102_exact, e2LocalRow103_checked, e2MarkRow103_checked]

private def e2PrimePrefix104 : List ℕ := 569 :: e2PrimePrefix103

private def e2LocalRow104 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434625 else 0)) else (if i.val < 4 then 827 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow104_checked : e2LocalRoundedPrime e2GridScale 47 569 3 = e2LocalRow104 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow104 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184677124 else 0)) else (if i.val < 4 then 62170394 else (if i.val < 5 then 0 else 9294142))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977144 else 0)) else (if i.val < 10 then 7383934 else (if i.val < 11 then 0 else 112750)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27804 else 0)) else (if i.val < 16 then 1727981 else (if i.val < 17 then 0 else 1640))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 335 else 0)) else (if i.val < 22 then 342470 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82215 else 0)) else (if i.val < 28 then 414500 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27449)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110271 else 0)))))

private theorem e2MarkRow104_checked : e2RoundedMul e2GridScale 47 e2LocalRow104 e2MarkRow103 = e2MarkRow104 := by decide +kernel

private theorem e2MarkRow104_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix104 = e2MarkRow104 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 569 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix103) = _
  rw [e2MarkRow103_exact, e2LocalRow104_checked, e2MarkRow104_checked]

private def e2PrimePrefix105 : List ℕ := 571 :: e2PrimePrefix104

private def e2LocalRow105 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434632 else 0)) else (if i.val < 4 then 821 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow105_checked : e2LocalRoundedPrime e2GridScale 47 571 3 = e2LocalRow105 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow105 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184676557 else 0)) else (if i.val < 4 then 62170767 else (if i.val < 5 then 0 else 9294113))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977137 else 0)) else (if i.val < 10 then 7384101 else (if i.val < 11 then 0 else 112749)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27803 else 0)) else (if i.val < 16 then 1728004 else (if i.val < 17 then 0 else 1639))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 334 else 0)) else (if i.val < 22 then 342474 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82214 else 0)) else (if i.val < 28 then 414521 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27448)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110275 else 0)))))

private theorem e2MarkRow105_checked : e2RoundedMul e2GridScale 47 e2LocalRow105 e2MarkRow104 = e2MarkRow105 := by decide +kernel

private theorem e2MarkRow105_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix105 = e2MarkRow105 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 571 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix104) = _
  rw [e2MarkRow104_exact, e2LocalRow105_checked, e2MarkRow105_checked]

private def e2PrimePrefix106 : List ℕ := 577 :: e2PrimePrefix105

private def e2LocalRow106 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434648 else 0)) else (if i.val < 4 then 804 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow106_checked : e2LocalRoundedPrime e2GridScale 47 577 3 = e2LocalRow106 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow106 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184676001 else 0)) else (if i.val < 4 then 62171132 else (if i.val < 5 then 0 else 9294085))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977131 else 0)) else (if i.val < 10 then 7384264 else (if i.val < 11 then 0 else 112748)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27802 else 0)) else (if i.val < 16 then 1728026 else (if i.val < 17 then 0 else 1638))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 333 else 0)) else (if i.val < 22 then 342478 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82213 else 0)) else (if i.val < 28 then 414541 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27447)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110279 else 0)))))

private theorem e2MarkRow106_checked : e2RoundedMul e2GridScale 47 e2LocalRow106 e2MarkRow105 = e2MarkRow106 := by decide +kernel

private theorem e2MarkRow106_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix106 = e2MarkRow106 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 577 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix105) = _
  rw [e2MarkRow105_exact, e2LocalRow106_checked, e2MarkRow106_checked]

private def e2PrimePrefix107 : List ℕ := 587 :: e2PrimePrefix106

private def e2LocalRow107 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434676 else 0)) else (if i.val < 4 then 777 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow107_checked : e2LocalRoundedPrime e2GridScale 47 587 3 = e2LocalRow107 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow107 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184675464 else 0)) else (if i.val < 4 then 62171485 else (if i.val < 5 then 0 else 9294057))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977125 else 0)) else (if i.val < 10 then 7384422 else (if i.val < 11 then 0 else 112747)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27801 else 0)) else (if i.val < 16 then 1728047 else (if i.val < 17 then 0 else 1637))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 332 else 0)) else (if i.val < 22 then 342482 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82212 else 0)) else (if i.val < 28 then 414561 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27446)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110283 else 0)))))

private theorem e2MarkRow107_checked : e2RoundedMul e2GridScale 47 e2LocalRow107 e2MarkRow106 = e2MarkRow107 := by decide +kernel

private theorem e2MarkRow107_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix107 = e2MarkRow107 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 587 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix106) = _
  rw [e2MarkRow106_exact, e2LocalRow107_checked, e2MarkRow107_checked]

private def e2PrimePrefix108 : List ℕ := 593 :: e2PrimePrefix107

private def e2LocalRow108 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434692 else 0)) else (if i.val < 4 then 762 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow108_checked : e2LocalRoundedPrime e2GridScale 47 593 3 = e2LocalRow108 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow108 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184674938 else 0)) else (if i.val < 4 then 62171832 else (if i.val < 5 then 0 else 9294030))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977119 else 0)) else (if i.val < 10 then 7384577 else (if i.val < 11 then 0 else 112746)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27800 else 0)) else (if i.val < 16 then 1728068 else (if i.val < 17 then 0 else 1636))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 331 else 0)) else (if i.val < 22 then 342486 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82211 else 0)) else (if i.val < 28 then 414580 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27445)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110287 else 0)))))

private theorem e2MarkRow108_checked : e2RoundedMul e2GridScale 47 e2LocalRow108 e2MarkRow107 = e2MarkRow108 := by decide +kernel

private theorem e2MarkRow108_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix108 = e2MarkRow108 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 593 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix107) = _
  rw [e2MarkRow107_exact, e2LocalRow108_checked, e2MarkRow108_checked]

private def e2PrimePrefix109 : List ℕ := 599 :: e2PrimePrefix108

private def e2LocalRow109 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434707 else 0)) else (if i.val < 4 then 746 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow109_checked : e2LocalRoundedPrime e2GridScale 47 599 3 = e2LocalRow109 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow109 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184674422 else 0)) else (if i.val < 4 then 62172171 else (if i.val < 5 then 0 else 9294004))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977113 else 0)) else (if i.val < 10 then 7384729 else (if i.val < 11 then 0 else 112745)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27799 else 0)) else (if i.val < 16 then 1728089 else (if i.val < 17 then 0 else 1635))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 330 else 0)) else (if i.val < 22 then 342490 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82210 else 0)) else (if i.val < 28 then 414599 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27444)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110291 else 0)))))

private theorem e2MarkRow109_checked : e2RoundedMul e2GridScale 47 e2LocalRow109 e2MarkRow108 = e2MarkRow109 := by decide +kernel

private theorem e2MarkRow109_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix109 = e2MarkRow109 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 599 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix108) = _
  rw [e2MarkRow108_exact, e2LocalRow109_checked, e2MarkRow109_checked]

private def e2PrimePrefix110 : List ℕ := 601 :: e2PrimePrefix109

private def e2LocalRow110 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434711 else 0)) else (if i.val < 4 then 741 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow110_checked : e2LocalRoundedPrime e2GridScale 47 601 3 = e2LocalRow110 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow110 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184673909 else 0)) else (if i.val < 4 then 62172508 else (if i.val < 5 then 0 else 9293978))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977107 else 0)) else (if i.val < 10 then 7384880 else (if i.val < 11 then 0 else 112744)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27798 else 0)) else (if i.val < 16 then 1728109 else (if i.val < 17 then 0 else 1634))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 329 else 0)) else (if i.val < 22 then 342494 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82209 else 0)) else (if i.val < 28 then 414618 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27443)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110295 else 0)))))

private theorem e2MarkRow110_checked : e2RoundedMul e2GridScale 47 e2LocalRow110 e2MarkRow109 = e2MarkRow110 := by decide +kernel

private theorem e2MarkRow110_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix110 = e2MarkRow110 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 601 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix109) = _
  rw [e2MarkRow109_exact, e2LocalRow110_checked, e2MarkRow110_checked]

private def e2PrimePrefix111 : List ℕ := 607 :: e2PrimePrefix110

private def e2LocalRow111 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434726 else 0)) else (if i.val < 4 then 727 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow111_checked : e2LocalRoundedPrime e2GridScale 47 607 3 = e2LocalRow111 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow111 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184673406 else 0)) else (if i.val < 4 then 62172839 else (if i.val < 5 then 0 else 9293952))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977101 else 0)) else (if i.val < 10 then 7385028 else (if i.val < 11 then 0 else 112743)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27797 else 0)) else (if i.val < 16 then 1728129 else (if i.val < 17 then 0 else 1633))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 328 else 0)) else (if i.val < 22 then 342498 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82208 else 0)) else (if i.val < 28 then 414636 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27442)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110299 else 0)))))

private theorem e2MarkRow111_checked : e2RoundedMul e2GridScale 47 e2LocalRow111 e2MarkRow110 = e2MarkRow111 := by decide +kernel

private theorem e2MarkRow111_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix111 = e2MarkRow111 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 607 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix110) = _
  rw [e2MarkRow110_exact, e2LocalRow111_checked, e2MarkRow111_checked]

private def e2PrimePrefix112 : List ℕ := 613 :: e2PrimePrefix111

private def e2LocalRow112 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434741 else 0)) else (if i.val < 4 then 713 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow112_checked : e2LocalRoundedPrime e2GridScale 47 613 3 = e2LocalRow112 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow112 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184672914 else 0)) else (if i.val < 4 then 62173163 else (if i.val < 5 then 0 else 9293927))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977095 else 0)) else (if i.val < 10 then 7385173 else (if i.val < 11 then 0 else 112742)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27796 else 0)) else (if i.val < 16 then 1728149 else (if i.val < 17 then 0 else 1632))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 327 else 0)) else (if i.val < 22 then 342502 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82207 else 0)) else (if i.val < 28 then 414654 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27441)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110303 else 0)))))

private theorem e2MarkRow112_checked : e2RoundedMul e2GridScale 47 e2LocalRow112 e2MarkRow111 = e2MarkRow112 := by decide +kernel

private theorem e2MarkRow112_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix112 = e2MarkRow112 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 613 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix111) = _
  rw [e2MarkRow111_exact, e2LocalRow112_checked, e2MarkRow112_checked]

private def e2PrimePrefix113 : List ℕ := 617 :: e2PrimePrefix112

private def e2LocalRow113 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434750 else 0)) else (if i.val < 4 then 703 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow113_checked : e2LocalRoundedPrime e2GridScale 47 617 3 = e2LocalRow113 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow113 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184672428 else 0)) else (if i.val < 4 then 62173483 else (if i.val < 5 then 0 else 9293902))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977089 else 0)) else (if i.val < 10 then 7385316 else (if i.val < 11 then 0 else 112741)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27795 else 0)) else (if i.val < 16 then 1728168 else (if i.val < 17 then 0 else 1631))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 326 else 0)) else (if i.val < 22 then 342506 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82206 else 0)) else (if i.val < 28 then 414672 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27440)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110307 else 0)))))

private theorem e2MarkRow113_checked : e2RoundedMul e2GridScale 47 e2LocalRow113 e2MarkRow112 = e2MarkRow113 := by decide +kernel

private theorem e2MarkRow113_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix113 = e2MarkRow113 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 617 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix112) = _
  rw [e2MarkRow112_exact, e2LocalRow113_checked, e2MarkRow113_checked]

private def e2PrimePrefix114 : List ℕ := 619 :: e2PrimePrefix113

private def e2LocalRow114 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434755 else 0)) else (if i.val < 4 then 699 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow114_checked : e2LocalRoundedPrime e2GridScale 47 619 3 = e2LocalRow114 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow114 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184671945 else 0)) else (if i.val < 4 then 62173801 else (if i.val < 5 then 0 else 9293877))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977083 else 0)) else (if i.val < 10 then 7385458 else (if i.val < 11 then 0 else 112740)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27794 else 0)) else (if i.val < 16 then 1728187 else (if i.val < 17 then 0 else 1630))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 325 else 0)) else (if i.val < 22 then 342510 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82205 else 0)) else (if i.val < 28 then 414690 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27439)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110311 else 0)))))

private theorem e2MarkRow114_checked : e2RoundedMul e2GridScale 47 e2LocalRow114 e2MarkRow113 = e2MarkRow114 := by decide +kernel

private theorem e2MarkRow114_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix114 = e2MarkRow114 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 619 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix113) = _
  rw [e2MarkRow113_exact, e2LocalRow114_checked, e2MarkRow114_checked]

private def e2PrimePrefix115 : List ℕ := 631 :: e2PrimePrefix114

private def e2LocalRow115 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434781 else 0)) else (if i.val < 4 then 673 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow115_checked : e2LocalRoundedPrime e2GridScale 47 631 3 = e2LocalRow115 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow115 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184671480 else 0)) else (if i.val < 4 then 62174107 else (if i.val < 5 then 0 else 9293853))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977078 else 0)) else (if i.val < 10 then 7385595 else (if i.val < 11 then 0 else 112739)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27793 else 0)) else (if i.val < 16 then 1728205 else (if i.val < 17 then 0 else 1629))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 324 else 0)) else (if i.val < 22 then 342514 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82204 else 0)) else (if i.val < 28 then 414707 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27438)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110315 else 0)))))

private theorem e2MarkRow115_checked : e2RoundedMul e2GridScale 47 e2LocalRow115 e2MarkRow114 = e2MarkRow115 := by decide +kernel

private theorem e2MarkRow115_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix115 = e2MarkRow115 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 631 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix114) = _
  rw [e2MarkRow114_exact, e2LocalRow115_checked, e2MarkRow115_checked]

private def e2PrimePrefix116 : List ℕ := 641 :: e2PrimePrefix115

private def e2LocalRow116 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434801 else 0)) else (if i.val < 4 then 652 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow116_checked : e2LocalRoundedPrime e2GridScale 47 641 3 = e2LocalRow116 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow116 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184671029 else 0)) else (if i.val < 4 then 62174403 else (if i.val < 5 then 0 else 9293830))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977073 else 0)) else (if i.val < 10 then 7385727 else (if i.val < 11 then 0 else 112738)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27792 else 0)) else (if i.val < 16 then 1728223 else (if i.val < 17 then 0 else 1628))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 323 else 0)) else (if i.val < 22 then 342517 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82203 else 0)) else (if i.val < 28 then 414723 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27437)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110318 else 0)))))

private theorem e2MarkRow116_checked : e2RoundedMul e2GridScale 47 e2LocalRow116 e2MarkRow115 = e2MarkRow116 := by decide +kernel

private theorem e2MarkRow116_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix116 = e2MarkRow116 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 641 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix115) = _
  rw [e2MarkRow115_exact, e2LocalRow116_checked, e2MarkRow116_checked]

private def e2PrimePrefix117 : List ℕ := 643 :: e2PrimePrefix116

private def e2LocalRow117 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434806 else 0)) else (if i.val < 4 then 648 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow117_checked : e2LocalRoundedPrime e2GridScale 47 643 3 = e2LocalRow117 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow117 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184670581 else 0)) else (if i.val < 4 then 62174698 else (if i.val < 5 then 0 else 9293807))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977068 else 0)) else (if i.val < 10 then 7385859 else (if i.val < 11 then 0 else 112737)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27791 else 0)) else (if i.val < 16 then 1728241 else (if i.val < 17 then 0 else 1627))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 322 else 0)) else (if i.val < 22 then 342520 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82202 else 0)) else (if i.val < 28 then 414739 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27436)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110321 else 0)))))

private theorem e2MarkRow117_checked : e2RoundedMul e2GridScale 47 e2LocalRow117 e2MarkRow116 = e2MarkRow117 := by decide +kernel

private theorem e2MarkRow117_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix117 = e2MarkRow117 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 643 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix116) = _
  rw [e2MarkRow116_exact, e2LocalRow117_checked, e2MarkRow117_checked]

private def e2PrimePrefix118 : List ℕ := 647 :: e2PrimePrefix117

private def e2LocalRow118 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434814 else 0)) else (if i.val < 4 then 640 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow118_checked : e2LocalRoundedPrime e2GridScale 47 647 3 = e2LocalRow118 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow118 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184670139 else 0)) else (if i.val < 4 then 62174989 else (if i.val < 5 then 0 else 9293784))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977063 else 0)) else (if i.val < 10 then 7385989 else (if i.val < 11 then 0 else 112736)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27790 else 0)) else (if i.val < 16 then 1728259 else (if i.val < 17 then 0 else 1626))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 321 else 0)) else (if i.val < 22 then 342523 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82201 else 0)) else (if i.val < 28 then 414755 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27435)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110324 else 0)))))

private theorem e2MarkRow118_checked : e2RoundedMul e2GridScale 47 e2LocalRow118 e2MarkRow117 = e2MarkRow118 := by decide +kernel

private theorem e2MarkRow118_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix118 = e2MarkRow118 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 647 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix117) = _
  rw [e2MarkRow117_exact, e2LocalRow118_checked, e2MarkRow118_checked]

private def e2PrimePrefix119 : List ℕ := 653 :: e2PrimePrefix118

private def e2LocalRow119 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434825 else 0)) else (if i.val < 4 then 628 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow119_checked : e2LocalRoundedPrime e2GridScale 47 653 3 = e2LocalRow119 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow119 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184669704 else 0)) else (if i.val < 4 then 62175274 else (if i.val < 5 then 0 else 9293762))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977058 else 0)) else (if i.val < 10 then 7386117 else (if i.val < 11 then 0 else 112735)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27789 else 0)) else (if i.val < 16 then 1728276 else (if i.val < 17 then 0 else 1625))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 320 else 0)) else (if i.val < 22 then 342526 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82200 else 0)) else (if i.val < 28 then 414771 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27434)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110327 else 0)))))

private theorem e2MarkRow119_checked : e2RoundedMul e2GridScale 47 e2LocalRow119 e2MarkRow118 = e2MarkRow119 := by decide +kernel

private theorem e2MarkRow119_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix119 = e2MarkRow119 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 653 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix118) = _
  rw [e2MarkRow118_exact, e2LocalRow119_checked, e2MarkRow119_checked]

private def e2PrimePrefix120 : List ℕ := 659 :: e2PrimePrefix119

private def e2LocalRow120 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434837 else 0)) else (if i.val < 4 then 617 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow120_checked : e2LocalRoundedPrime e2GridScale 47 659 3 = e2LocalRow120 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow120 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184669278 else 0)) else (if i.val < 4 then 62175555 else (if i.val < 5 then 0 else 9293740))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977053 else 0)) else (if i.val < 10 then 7386242 else (if i.val < 11 then 0 else 112734)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27788 else 0)) else (if i.val < 16 then 1728293 else (if i.val < 17 then 0 else 1624))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 319 else 0)) else (if i.val < 22 then 342529 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82199 else 0)) else (if i.val < 28 then 414787 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27433)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110330 else 0)))))

private theorem e2MarkRow120_checked : e2RoundedMul e2GridScale 47 e2LocalRow120 e2MarkRow119 = e2MarkRow120 := by decide +kernel

private theorem e2MarkRow120_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix120 = e2MarkRow120 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 659 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix119) = _
  rw [e2MarkRow119_exact, e2LocalRow120_checked, e2MarkRow120_checked]

private def e2PrimePrefix121 : List ℕ := 661 :: e2PrimePrefix120

private def e2LocalRow121 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434840 else 0)) else (if i.val < 4 then 613 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow121_checked : e2LocalRoundedPrime e2GridScale 47 661 3 = e2LocalRow121 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow121 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184668854 else 0)) else (if i.val < 4 then 62175834 else (if i.val < 5 then 0 else 9293718))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977048 else 0)) else (if i.val < 10 then 7386367 else (if i.val < 11 then 0 else 112733)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27787 else 0)) else (if i.val < 16 then 1728310 else (if i.val < 17 then 0 else 1623))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 318 else 0)) else (if i.val < 22 then 342532 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82198 else 0)) else (if i.val < 28 then 414802 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27432)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110333 else 0)))))

private theorem e2MarkRow121_checked : e2RoundedMul e2GridScale 47 e2LocalRow121 e2MarkRow120 = e2MarkRow121 := by decide +kernel

private theorem e2MarkRow121_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix121 = e2MarkRow121 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 661 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix120) = _
  rw [e2MarkRow120_exact, e2LocalRow121_checked, e2MarkRow121_checked]

private def e2PrimePrefix122 : List ℕ := 673 :: e2PrimePrefix121

private def e2LocalRow122 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434863 else 0)) else (if i.val < 4 then 591 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow122_checked : e2LocalRoundedPrime e2GridScale 47 673 3 = e2LocalRow122 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow122 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184668446 else 0)) else (if i.val < 4 then 62176103 else (if i.val < 5 then 0 else 9293697))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977043 else 0)) else (if i.val < 10 then 7386487 else (if i.val < 11 then 0 else 112732)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27786 else 0)) else (if i.val < 16 then 1728326 else (if i.val < 17 then 0 else 1622))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 317 else 0)) else (if i.val < 22 then 342535 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82197 else 0)) else (if i.val < 28 then 414817 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27431)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110336 else 0)))))

private theorem e2MarkRow122_checked : e2RoundedMul e2GridScale 47 e2LocalRow122 e2MarkRow121 = e2MarkRow122 := by decide +kernel

private theorem e2MarkRow122_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix122 = e2MarkRow122 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 673 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix121) = _
  rw [e2MarkRow121_exact, e2LocalRow122_checked, e2MarkRow122_checked]

private def e2PrimePrefix123 : List ℕ := 677 :: e2PrimePrefix122

private def e2LocalRow123 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434869 else 0)) else (if i.val < 4 then 584 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow123_checked : e2LocalRoundedPrime e2GridScale 47 677 3 = e2LocalRow123 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow123 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184668042 else 0)) else (if i.val < 4 then 62176368 else (if i.val < 5 then 0 else 9293676))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977038 else 0)) else (if i.val < 10 then 7386606 else (if i.val < 11 then 0 else 112731)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27785 else 0)) else (if i.val < 16 then 1728342 else (if i.val < 17 then 0 else 1621))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 316 else 0)) else (if i.val < 22 then 342538 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82196 else 0)) else (if i.val < 28 then 414832 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27430)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110339 else 0)))))

private theorem e2MarkRow123_checked : e2RoundedMul e2GridScale 47 e2LocalRow123 e2MarkRow122 = e2MarkRow123 := by decide +kernel

private theorem e2MarkRow123_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix123 = e2MarkRow123 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 677 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix122) = _
  rw [e2MarkRow122_exact, e2LocalRow123_checked, e2MarkRow123_checked]

private def e2PrimePrefix124 : List ℕ := 683 :: e2PrimePrefix123

private def e2LocalRow124 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434879 else 0)) else (if i.val < 4 then 574 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow124_checked : e2LocalRoundedPrime e2GridScale 47 683 3 = e2LocalRow124 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow124 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184667645 else 0)) else (if i.val < 4 then 62176629 else (if i.val < 5 then 0 else 9293656))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977033 else 0)) else (if i.val < 10 then 7386723 else (if i.val < 11 then 0 else 112730)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27784 else 0)) else (if i.val < 16 then 1728358 else (if i.val < 17 then 0 else 1620))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 315 else 0)) else (if i.val < 22 then 342541 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82195 else 0)) else (if i.val < 28 then 414846 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27429)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110342 else 0)))))

private theorem e2MarkRow124_checked : e2RoundedMul e2GridScale 47 e2LocalRow124 e2MarkRow123 = e2MarkRow124 := by decide +kernel

private theorem e2MarkRow124_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix124 = e2MarkRow124 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 683 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix123) = _
  rw [e2MarkRow123_exact, e2LocalRow124_checked, e2MarkRow124_checked]

private def e2PrimePrefix125 : List ℕ := 691 :: e2PrimePrefix124

private def e2LocalRow125 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434893 else 0)) else (if i.val < 4 then 561 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow125_checked : e2LocalRoundedPrime e2GridScale 47 691 3 = e2LocalRow125 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow125 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184667257 else 0)) else (if i.val < 4 then 62176884 else (if i.val < 5 then 0 else 9293636))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977028 else 0)) else (if i.val < 10 then 7386837 else (if i.val < 11 then 0 else 112729)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27783 else 0)) else (if i.val < 16 then 1728373 else (if i.val < 17 then 0 else 1619))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 314 else 0)) else (if i.val < 22 then 342544 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82194 else 0)) else (if i.val < 28 then 414860 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27428)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110345 else 0)))))

private theorem e2MarkRow125_checked : e2RoundedMul e2GridScale 47 e2LocalRow125 e2MarkRow124 = e2MarkRow125 := by decide +kernel

private theorem e2MarkRow125_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix125 = e2MarkRow125 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 691 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix124) = _
  rw [e2MarkRow124_exact, e2LocalRow125_checked, e2MarkRow125_checked]

private def e2PrimePrefix126 : List ℕ := 701 :: e2PrimePrefix125

private def e2LocalRow126 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434908 else 0)) else (if i.val < 4 then 545 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow126_checked : e2LocalRoundedPrime e2GridScale 47 701 3 = e2LocalRow126 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow126 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184666880 else 0)) else (if i.val < 4 then 62177131 else (if i.val < 5 then 0 else 9293617))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977023 else 0)) else (if i.val < 10 then 7386948 else (if i.val < 11 then 0 else 112728)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27782 else 0)) else (if i.val < 16 then 1728388 else (if i.val < 17 then 0 else 1618))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 313 else 0)) else (if i.val < 22 then 342547 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82193 else 0)) else (if i.val < 28 then 414874 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27427)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110348 else 0)))))

private theorem e2MarkRow126_checked : e2RoundedMul e2GridScale 47 e2LocalRow126 e2MarkRow125 = e2MarkRow126 := by decide +kernel

private theorem e2MarkRow126_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix126 = e2MarkRow126 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 701 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix125) = _
  rw [e2MarkRow125_exact, e2LocalRow126_checked, e2MarkRow126_checked]

private def e2PrimePrefix127 : List ℕ := 709 :: e2PrimePrefix126

private def e2LocalRow127 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434921 else 0)) else (if i.val < 4 then 533 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow127_checked : e2LocalRoundedPrime e2GridScale 47 709 3 = e2LocalRow127 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow127 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184666511 else 0)) else (if i.val < 4 then 62177373 else (if i.val < 5 then 0 else 9293598))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977019 else 0)) else (if i.val < 10 then 7387056 else (if i.val < 11 then 0 else 112727)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27781 else 0)) else (if i.val < 16 then 1728403 else (if i.val < 17 then 0 else 1617))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 312 else 0)) else (if i.val < 22 then 342550 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82192 else 0)) else (if i.val < 28 then 414887 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27426)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110351 else 0)))))

private theorem e2MarkRow127_checked : e2RoundedMul e2GridScale 47 e2LocalRow127 e2MarkRow126 = e2MarkRow127 := by decide +kernel

private theorem e2MarkRow127_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix127 = e2MarkRow127 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 709 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix126) = _
  rw [e2MarkRow126_exact, e2LocalRow127_checked, e2MarkRow127_checked]

private def e2PrimePrefix128 : List ℕ := 719 :: e2PrimePrefix127

private def e2LocalRow128 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434936 else 0)) else (if i.val < 4 then 518 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow128_checked : e2LocalRoundedPrime e2GridScale 47 719 3 = e2LocalRow128 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow128 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184666153 else 0)) else (if i.val < 4 then 62177608 else (if i.val < 5 then 0 else 9293579))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977015 else 0)) else (if i.val < 10 then 7387161 else (if i.val < 11 then 0 else 112726)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27780 else 0)) else (if i.val < 16 then 1728417 else (if i.val < 17 then 0 else 1616))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 311 else 0)) else (if i.val < 22 then 342553 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82191 else 0)) else (if i.val < 28 then 414900 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27425)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110354 else 0)))))

private theorem e2MarkRow128_checked : e2RoundedMul e2GridScale 47 e2LocalRow128 e2MarkRow127 = e2MarkRow128 := by decide +kernel

private theorem e2MarkRow128_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix128 = e2MarkRow128 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 719 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix127) = _
  rw [e2MarkRow127_exact, e2LocalRow128_checked, e2MarkRow128_checked]

private def e2PrimePrefix129 : List ℕ := 727 :: e2PrimePrefix128

private def e2LocalRow129 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434947 else 0)) else (if i.val < 4 then 507 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow129_checked : e2LocalRoundedPrime e2GridScale 47 727 3 = e2LocalRow129 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow129 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184665802 else 0)) else (if i.val < 4 then 62177838 else (if i.val < 5 then 0 else 9293561))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977011 else 0)) else (if i.val < 10 then 7387264 else (if i.val < 11 then 0 else 112725)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27779 else 0)) else (if i.val < 16 then 1728431 else (if i.val < 17 then 0 else 1615))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 310 else 0)) else (if i.val < 22 then 342556 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82190 else 0)) else (if i.val < 28 then 414913 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27424)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110357 else 0)))))

private theorem e2MarkRow129_checked : e2RoundedMul e2GridScale 47 e2LocalRow129 e2MarkRow128 = e2MarkRow129 := by decide +kernel

private theorem e2MarkRow129_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix129 = e2MarkRow129 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 727 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix128) = _
  rw [e2MarkRow128_exact, e2LocalRow129_checked, e2MarkRow129_checked]

private def e2PrimePrefix130 : List ℕ := 733 :: e2PrimePrefix129

private def e2LocalRow130 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434956 else 0)) else (if i.val < 4 then 498 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow130_checked : e2LocalRoundedPrime e2GridScale 47 733 3 = e2LocalRow130 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow130 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184665458 else 0)) else (if i.val < 4 then 62178064 else (if i.val < 5 then 0 else 9293543))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977007 else 0)) else (if i.val < 10 then 7387365 else (if i.val < 11 then 0 else 112724)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27778 else 0)) else (if i.val < 16 then 1728445 else (if i.val < 17 then 0 else 1614))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 309 else 0)) else (if i.val < 22 then 342559 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82189 else 0)) else (if i.val < 28 then 414925 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27423)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110360 else 0)))))

private theorem e2MarkRow130_checked : e2RoundedMul e2GridScale 47 e2LocalRow130 e2MarkRow129 = e2MarkRow130 := by decide +kernel

private theorem e2MarkRow130_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix130 = e2MarkRow130 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 733 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix129) = _
  rw [e2MarkRow129_exact, e2LocalRow130_checked, e2MarkRow130_checked]

private def e2PrimePrefix131 : List ℕ := 739 :: e2PrimePrefix130

private def e2LocalRow131 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434963 else 0)) else (if i.val < 4 then 490 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow131_checked : e2LocalRoundedPrime e2GridScale 47 739 3 = e2LocalRow131 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow131 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184665118 else 0)) else (if i.val < 4 then 62178286 else (if i.val < 5 then 0 else 9293525))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1977003 else 0)) else (if i.val < 10 then 7387464 else (if i.val < 11 then 0 else 112723)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27777 else 0)) else (if i.val < 16 then 1728458 else (if i.val < 17 then 0 else 1613))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 308 else 0)) else (if i.val < 22 then 342561 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82188 else 0)) else (if i.val < 28 then 414937 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27422)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110362 else 0)))))

private theorem e2MarkRow131_checked : e2RoundedMul e2GridScale 47 e2LocalRow131 e2MarkRow130 = e2MarkRow131 := by decide +kernel

private theorem e2MarkRow131_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix131 = e2MarkRow131 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 739 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix130) = _
  rw [e2MarkRow130_exact, e2LocalRow131_checked, e2MarkRow131_checked]

private def e2PrimePrefix132 : List ℕ := 743 :: e2PrimePrefix131

private def e2LocalRow132 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434969 else 0)) else (if i.val < 4 then 485 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow132_checked : e2LocalRoundedPrime e2GridScale 47 743 3 = e2LocalRow132 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow132 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184664782 else 0)) else (if i.val < 4 then 62178506 else (if i.val < 5 then 0 else 9293508))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976999 else 0)) else (if i.val < 10 then 7387562 else (if i.val < 11 then 0 else 112722)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27776 else 0)) else (if i.val < 16 then 1728471 else (if i.val < 17 then 0 else 1612))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 307 else 0)) else (if i.val < 22 then 342563 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82187 else 0)) else (if i.val < 28 then 414949 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27421)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110364 else 0)))))

private theorem e2MarkRow132_checked : e2RoundedMul e2GridScale 47 e2LocalRow132 e2MarkRow131 = e2MarkRow132 := by decide +kernel

private theorem e2MarkRow132_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix132 = e2MarkRow132 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 743 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix131) = _
  rw [e2MarkRow131_exact, e2LocalRow132_checked, e2MarkRow132_checked]

private def e2PrimePrefix133 : List ℕ := 751 :: e2PrimePrefix132

private def e2LocalRow133 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434979 else 0)) else (if i.val < 4 then 475 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow133_checked : e2LocalRoundedPrime e2GridScale 47 751 3 = e2LocalRow133 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow133 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184664453 else 0)) else (if i.val < 4 then 62178722 else (if i.val < 5 then 0 else 9293491))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976995 else 0)) else (if i.val < 10 then 7387658 else (if i.val < 11 then 0 else 112721)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27775 else 0)) else (if i.val < 16 then 1728484 else (if i.val < 17 then 0 else 1611))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 306 else 0)) else (if i.val < 22 then 342565 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82186 else 0)) else (if i.val < 28 then 414961 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27420)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110366 else 0)))))

private theorem e2MarkRow133_checked : e2RoundedMul e2GridScale 47 e2LocalRow133 e2MarkRow132 = e2MarkRow133 := by decide +kernel

private theorem e2MarkRow133_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix133 = e2MarkRow133 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 751 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix132) = _
  rw [e2MarkRow132_exact, e2LocalRow133_checked, e2MarkRow133_checked]

private def e2PrimePrefix134 : List ℕ := 757 :: e2PrimePrefix133

private def e2LocalRow134 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434986 else 0)) else (if i.val < 4 then 467 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow134_checked : e2LocalRoundedPrime e2GridScale 47 757 3 = e2LocalRow134 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow134 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184664129 else 0)) else (if i.val < 4 then 62178934 else (if i.val < 5 then 0 else 9293474))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976991 else 0)) else (if i.val < 10 then 7387753 else (if i.val < 11 then 0 else 112720)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27774 else 0)) else (if i.val < 16 then 1728497 else (if i.val < 17 then 0 else 1610))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 305 else 0)) else (if i.val < 22 then 342567 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82185 else 0)) else (if i.val < 28 then 414973 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27419)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110368 else 0)))))

private theorem e2MarkRow134_checked : e2RoundedMul e2GridScale 47 e2LocalRow134 e2MarkRow133 = e2MarkRow134 := by decide +kernel

private theorem e2MarkRow134_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix134 = e2MarkRow134 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 757 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix133) = _
  rw [e2MarkRow133_exact, e2LocalRow134_checked, e2MarkRow134_checked]

private def e2PrimePrefix135 : List ℕ := 761 :: e2PrimePrefix134

private def e2LocalRow135 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268434991 else 0)) else (if i.val < 4 then 462 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow135_checked : e2LocalRoundedPrime e2GridScale 47 761 3 = e2LocalRow135 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow135 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184663809 else 0)) else (if i.val < 4 then 62179144 else (if i.val < 5 then 0 else 9293457))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976987 else 0)) else (if i.val < 10 then 7387847 else (if i.val < 11 then 0 else 112719)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27773 else 0)) else (if i.val < 16 then 1728510 else (if i.val < 17 then 0 else 1609))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 304 else 0)) else (if i.val < 22 then 342569 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82184 else 0)) else (if i.val < 28 then 414984 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27418)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110370 else 0)))))

private theorem e2MarkRow135_checked : e2RoundedMul e2GridScale 47 e2LocalRow135 e2MarkRow134 = e2MarkRow135 := by decide +kernel

private theorem e2MarkRow135_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix135 = e2MarkRow135 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 761 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix134) = _
  rw [e2MarkRow134_exact, e2LocalRow135_checked, e2MarkRow135_checked]

private def e2PrimePrefix136 : List ℕ := 769 :: e2PrimePrefix135

private def e2LocalRow136 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435001 else 0)) else (if i.val < 4 then 453 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow136_checked : e2LocalRoundedPrime e2GridScale 47 769 3 = e2LocalRow136 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow136 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184663495 else 0)) else (if i.val < 4 then 62179350 else (if i.val < 5 then 0 else 9293441))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976983 else 0)) else (if i.val < 10 then 7387939 else (if i.val < 11 then 0 else 112718)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27772 else 0)) else (if i.val < 16 then 1728522 else (if i.val < 17 then 0 else 1608))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 303 else 0)) else (if i.val < 22 then 342571 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82183 else 0)) else (if i.val < 28 then 414995 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27417)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110372 else 0)))))

private theorem e2MarkRow136_checked : e2RoundedMul e2GridScale 47 e2LocalRow136 e2MarkRow135 = e2MarkRow136 := by decide +kernel

private theorem e2MarkRow136_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix136 = e2MarkRow136 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 769 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix135) = _
  rw [e2MarkRow135_exact, e2LocalRow136_checked, e2MarkRow136_checked]

private def e2PrimePrefix137 : List ℕ := 773 :: e2PrimePrefix136

private def e2LocalRow137 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435006 else 0)) else (if i.val < 4 then 448 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow137_checked : e2LocalRoundedPrime e2GridScale 47 773 3 = e2LocalRow137 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow137 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184663185 else 0)) else (if i.val < 4 then 62179553 else (if i.val < 5 then 0 else 9293425))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976979 else 0)) else (if i.val < 10 then 7388030 else (if i.val < 11 then 0 else 112717)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27771 else 0)) else (if i.val < 16 then 1728534 else (if i.val < 17 then 0 else 1607))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 302 else 0)) else (if i.val < 22 then 342573 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82182 else 0)) else (if i.val < 28 then 415006 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27416)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110374 else 0)))))

private theorem e2MarkRow137_checked : e2RoundedMul e2GridScale 47 e2LocalRow137 e2MarkRow136 = e2MarkRow137 := by decide +kernel

private theorem e2MarkRow137_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix137 = e2MarkRow137 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 773 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix136) = _
  rw [e2MarkRow136_exact, e2LocalRow137_checked, e2MarkRow137_checked]

private def e2PrimePrefix138 : List ℕ := 787 :: e2PrimePrefix137

private def e2LocalRow138 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435022 else 0)) else (if i.val < 4 then 432 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow138_checked : e2LocalRoundedPrime e2GridScale 47 787 3 = e2LocalRow138 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow138 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184662886 else 0)) else (if i.val < 4 then 62179749 else (if i.val < 5 then 0 else 9293409))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976975 else 0)) else (if i.val < 10 then 7388118 else (if i.val < 11 then 0 else 112716)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27770 else 0)) else (if i.val < 16 then 1728546 else (if i.val < 17 then 0 else 1606))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 301 else 0)) else (if i.val < 22 then 342575 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82181 else 0)) else (if i.val < 28 then 415017 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27415)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110376 else 0)))))

private theorem e2MarkRow138_checked : e2RoundedMul e2GridScale 47 e2LocalRow138 e2MarkRow137 = e2MarkRow138 := by decide +kernel

private theorem e2MarkRow138_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix138 = e2MarkRow138 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 787 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix137) = _
  rw [e2MarkRow137_exact, e2LocalRow138_checked, e2MarkRow138_checked]

private def e2PrimePrefix139 : List ℕ := 797 :: e2PrimePrefix138

private def e2LocalRow139 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435032 else 0)) else (if i.val < 4 then 422 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow139_checked : e2LocalRoundedPrime e2GridScale 47 797 3 = e2LocalRow139 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow139 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184662594 else 0)) else (if i.val < 4 then 62179941 else (if i.val < 5 then 0 else 9293394))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976971 else 0)) else (if i.val < 10 then 7388204 else (if i.val < 11 then 0 else 112715)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27769 else 0)) else (if i.val < 16 then 1728557 else (if i.val < 17 then 0 else 1605))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 300 else 0)) else (if i.val < 22 then 342577 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82180 else 0)) else (if i.val < 28 then 415027 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27414)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110378 else 0)))))

private theorem e2MarkRow139_checked : e2RoundedMul e2GridScale 47 e2LocalRow139 e2MarkRow138 = e2MarkRow139 := by decide +kernel

private theorem e2MarkRow139_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix139 = e2MarkRow139 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 797 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix138) = _
  rw [e2MarkRow138_exact, e2LocalRow139_checked, e2MarkRow139_checked]

private def e2PrimePrefix140 : List ℕ := 809 :: e2PrimePrefix139

private def e2LocalRow140 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435045 else 0)) else (if i.val < 4 then 409 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow140_checked : e2LocalRoundedPrime e2GridScale 47 809 3 = e2LocalRow140 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow140 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184662311 else 0)) else (if i.val < 4 then 62180127 else (if i.val < 5 then 0 else 9293379))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976967 else 0)) else (if i.val < 10 then 7388287 else (if i.val < 11 then 0 else 112714)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27768 else 0)) else (if i.val < 16 then 1728568 else (if i.val < 17 then 0 else 1604))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 299 else 0)) else (if i.val < 22 then 342579 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82179 else 0)) else (if i.val < 28 then 415037 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27413)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110380 else 0)))))

private theorem e2MarkRow140_checked : e2RoundedMul e2GridScale 47 e2LocalRow140 e2MarkRow139 = e2MarkRow140 := by decide +kernel

private theorem e2MarkRow140_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix140 = e2MarkRow140 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 809 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix139) = _
  rw [e2MarkRow139_exact, e2LocalRow140_checked, e2MarkRow140_checked]

private def e2PrimePrefix141 : List ℕ := 811 :: e2PrimePrefix140

private def e2LocalRow141 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435047 else 0)) else (if i.val < 4 then 407 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow141_checked : e2LocalRoundedPrime e2GridScale 47 811 3 = e2LocalRow141 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow141 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184662029 else 0)) else (if i.val < 4 then 62180312 else (if i.val < 5 then 0 else 9293364))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976963 else 0)) else (if i.val < 10 then 7388370 else (if i.val < 11 then 0 else 112713)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27767 else 0)) else (if i.val < 16 then 1728579 else (if i.val < 17 then 0 else 1603))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 298 else 0)) else (if i.val < 22 then 342581 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82178 else 0)) else (if i.val < 28 then 415047 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27412)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110382 else 0)))))

private theorem e2MarkRow141_checked : e2RoundedMul e2GridScale 47 e2LocalRow141 e2MarkRow140 = e2MarkRow141 := by decide +kernel

private theorem e2MarkRow141_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix141 = e2MarkRow141 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 811 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix140) = _
  rw [e2MarkRow140_exact, e2LocalRow141_checked, e2MarkRow141_checked]

private def e2PrimePrefix142 : List ℕ := 821 :: e2PrimePrefix141

private def e2LocalRow142 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435057 else 0)) else (if i.val < 4 then 397 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow142_checked : e2LocalRoundedPrime e2GridScale 47 821 3 = e2LocalRow142 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow142 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184661754 else 0)) else (if i.val < 4 then 62180492 else (if i.val < 5 then 0 else 9293350))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976960 else 0)) else (if i.val < 10 then 7388450 else (if i.val < 11 then 0 else 112712)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27766 else 0)) else (if i.val < 16 then 1728590 else (if i.val < 17 then 0 else 1602))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 297 else 0)) else (if i.val < 22 then 342583 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82177 else 0)) else (if i.val < 28 then 415057 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27411)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110384 else 0)))))

private theorem e2MarkRow142_checked : e2RoundedMul e2GridScale 47 e2LocalRow142 e2MarkRow141 = e2MarkRow142 := by decide +kernel

private theorem e2MarkRow142_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix142 = e2MarkRow142 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 821 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix141) = _
  rw [e2MarkRow141_exact, e2LocalRow142_checked, e2MarkRow142_checked]

private def e2PrimePrefix143 : List ℕ := 823 :: e2PrimePrefix142

private def e2LocalRow143 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435058 else 0)) else (if i.val < 4 then 395 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow143_checked : e2LocalRoundedPrime e2GridScale 47 823 3 = e2LocalRow143 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow143 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184661480 else 0)) else (if i.val < 4 then 62180671 else (if i.val < 5 then 0 else 9293336))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976957 else 0)) else (if i.val < 10 then 7388530 else (if i.val < 11 then 0 else 112711)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27765 else 0)) else (if i.val < 16 then 1728601 else (if i.val < 17 then 0 else 1601))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 296 else 0)) else (if i.val < 22 then 342585 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82176 else 0)) else (if i.val < 28 then 415067 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27410)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110386 else 0)))))

private theorem e2MarkRow143_checked : e2RoundedMul e2GridScale 47 e2LocalRow143 e2MarkRow142 = e2MarkRow143 := by decide +kernel

private theorem e2MarkRow143_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix143 = e2MarkRow143 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 823 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix142) = _
  rw [e2MarkRow142_exact, e2LocalRow143_checked, e2MarkRow143_checked]

private def e2PrimePrefix144 : List ℕ := 827 :: e2PrimePrefix143

private def e2LocalRow144 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435062 else 0)) else (if i.val < 4 then 392 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow144_checked : e2LocalRoundedPrime e2GridScale 47 827 3 = e2LocalRow144 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow144 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184661208 else 0)) else (if i.val < 4 then 62180849 else (if i.val < 5 then 0 else 9293322))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976954 else 0)) else (if i.val < 10 then 7388609 else (if i.val < 11 then 0 else 112710)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27764 else 0)) else (if i.val < 16 then 1728612 else (if i.val < 17 then 0 else 1600))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 295 else 0)) else (if i.val < 22 then 342587 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82175 else 0)) else (if i.val < 28 then 415077 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27409)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110388 else 0)))))

private theorem e2MarkRow144_checked : e2RoundedMul e2GridScale 47 e2LocalRow144 e2MarkRow143 = e2MarkRow144 := by decide +kernel

private theorem e2MarkRow144_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix144 = e2MarkRow144 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 827 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix143) = _
  rw [e2MarkRow143_exact, e2LocalRow144_checked, e2MarkRow144_checked]

private def e2PrimePrefix145 : List ℕ := 829 :: e2PrimePrefix144

private def e2LocalRow145 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435064 else 0)) else (if i.val < 4 then 390 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow145_checked : e2LocalRoundedPrime e2GridScale 47 829 3 = e2LocalRow145 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow145 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184660938 else 0)) else (if i.val < 4 then 62181026 else (if i.val < 5 then 0 else 9293308))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976951 else 0)) else (if i.val < 10 then 7388688 else (if i.val < 11 then 0 else 112709)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27763 else 0)) else (if i.val < 16 then 1728622 else (if i.val < 17 then 0 else 1599))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 294 else 0)) else (if i.val < 22 then 342589 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82174 else 0)) else (if i.val < 28 then 415087 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27408)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110390 else 0)))))

private theorem e2MarkRow145_checked : e2RoundedMul e2GridScale 47 e2LocalRow145 e2MarkRow144 = e2MarkRow145 := by decide +kernel

private theorem e2MarkRow145_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix145 = e2MarkRow145 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 829 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix144) = _
  rw [e2MarkRow144_exact, e2LocalRow145_checked, e2MarkRow145_checked]

private def e2PrimePrefix146 : List ℕ := 839 :: e2PrimePrefix145

private def e2LocalRow146 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435074 else 0)) else (if i.val < 4 then 380 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow146_checked : e2LocalRoundedPrime e2GridScale 47 839 3 = e2LocalRow146 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow146 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184660675 else 0)) else (if i.val < 4 then 62181198 else (if i.val < 5 then 0 else 9293294))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976948 else 0)) else (if i.val < 10 then 7388765 else (if i.val < 11 then 0 else 112708)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27762 else 0)) else (if i.val < 16 then 1728632 else (if i.val < 17 then 0 else 1598))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 293 else 0)) else (if i.val < 22 then 342591 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82173 else 0)) else (if i.val < 28 then 415096 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27407)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110392 else 0)))))

private theorem e2MarkRow146_checked : e2RoundedMul e2GridScale 47 e2LocalRow146 e2MarkRow145 = e2MarkRow146 := by decide +kernel

private theorem e2MarkRow146_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix146 = e2MarkRow146 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 839 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix145) = _
  rw [e2MarkRow145_exact, e2LocalRow146_checked, e2MarkRow146_checked]

private def e2PrimePrefix147 : List ℕ := 853 :: e2PrimePrefix146

private def e2LocalRow147 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435086 else 0)) else (if i.val < 4 then 368 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow147_checked : e2LocalRoundedPrime e2GridScale 47 853 3 = e2LocalRow147 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow147 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184660420 else 0)) else (if i.val < 4 then 62181365 else (if i.val < 5 then 0 else 9293281))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976945 else 0)) else (if i.val < 10 then 7388840 else (if i.val < 11 then 0 else 112707)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27761 else 0)) else (if i.val < 16 then 1728642 else (if i.val < 17 then 0 else 1597))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 292 else 0)) else (if i.val < 22 then 342593 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82172 else 0)) else (if i.val < 28 then 415105 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27406)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110394 else 0)))))

private theorem e2MarkRow147_checked : e2RoundedMul e2GridScale 47 e2LocalRow147 e2MarkRow146 = e2MarkRow147 := by decide +kernel

private theorem e2MarkRow147_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix147 = e2MarkRow147 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 853 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix146) = _
  rw [e2MarkRow146_exact, e2LocalRow147_checked, e2MarkRow147_checked]

private def e2PrimePrefix148 : List ℕ := 857 :: e2PrimePrefix147

private def e2LocalRow148 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435090 else 0)) else (if i.val < 4 then 365 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow148_checked : e2LocalRoundedPrime e2GridScale 47 857 3 = e2LocalRow148 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow148 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184660168 else 0)) else (if i.val < 4 then 62181531 else (if i.val < 5 then 0 else 9293268))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976942 else 0)) else (if i.val < 10 then 7388914 else (if i.val < 11 then 0 else 112706)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27760 else 0)) else (if i.val < 16 then 1728652 else (if i.val < 17 then 0 else 1596))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 291 else 0)) else (if i.val < 22 then 342595 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82171 else 0)) else (if i.val < 28 then 415114 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27405)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110396 else 0)))))

private theorem e2MarkRow148_checked : e2RoundedMul e2GridScale 47 e2LocalRow148 e2MarkRow147 = e2MarkRow148 := by decide +kernel

private theorem e2MarkRow148_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix148 = e2MarkRow148 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 857 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix147) = _
  rw [e2MarkRow147_exact, e2LocalRow148_checked, e2MarkRow148_checked]

private def e2PrimePrefix149 : List ℕ := 859 :: e2PrimePrefix148

private def e2LocalRow149 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435091 else 0)) else (if i.val < 4 then 363 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow149_checked : e2LocalRoundedPrime e2GridScale 47 859 3 = e2LocalRow149 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow149 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184659916 else 0)) else (if i.val < 4 then 62181696 else (if i.val < 5 then 0 else 9293255))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976939 else 0)) else (if i.val < 10 then 7388988 else (if i.val < 11 then 0 else 112705)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27759 else 0)) else (if i.val < 16 then 1728662 else (if i.val < 17 then 0 else 1595))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 290 else 0)) else (if i.val < 22 then 342597 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82170 else 0)) else (if i.val < 28 then 415123 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27404)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110398 else 0)))))

private theorem e2MarkRow149_checked : e2RoundedMul e2GridScale 47 e2LocalRow149 e2MarkRow148 = e2MarkRow149 := by decide +kernel

private theorem e2MarkRow149_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix149 = e2MarkRow149 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 859 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix148) = _
  rw [e2MarkRow148_exact, e2LocalRow149_checked, e2MarkRow149_checked]

private def e2PrimePrefix150 : List ℕ := 863 :: e2PrimePrefix149

private def e2LocalRow150 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435094 else 0)) else (if i.val < 4 then 360 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow150_checked : e2LocalRoundedPrime e2GridScale 47 863 3 = e2LocalRow150 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow150 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184659666 else 0)) else (if i.val < 4 then 62181859 else (if i.val < 5 then 0 else 9293242))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976936 else 0)) else (if i.val < 10 then 7389061 else (if i.val < 11 then 0 else 112704)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27758 else 0)) else (if i.val < 16 then 1728672 else (if i.val < 17 then 0 else 1594))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 289 else 0)) else (if i.val < 22 then 342599 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82169 else 0)) else (if i.val < 28 then 415132 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27403)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110400 else 0)))))

private theorem e2MarkRow150_checked : e2RoundedMul e2GridScale 47 e2LocalRow150 e2MarkRow149 = e2MarkRow150 := by decide +kernel

private theorem e2MarkRow150_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix150 = e2MarkRow150 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 863 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix149) = _
  rw [e2MarkRow149_exact, e2LocalRow150_checked, e2MarkRow150_checked]

#check e2MarkRow150_exact

private def e2PrimePrefix151 : List ℕ := 877 :: e2PrimePrefix150

private def e2LocalRow151 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435106 else 0)) else (if i.val < 4 then 348 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow151_checked : e2LocalRoundedPrime e2GridScale 47 877 3 = e2LocalRow151 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow151 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184659425 else 0)) else (if i.val < 4 then 62182017 else (if i.val < 5 then 0 else 9293229))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976933 else 0)) else (if i.val < 10 then 7389131 else (if i.val < 11 then 0 else 112703)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27757 else 0)) else (if i.val < 16 then 1728681 else (if i.val < 17 then 0 else 1593))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 288 else 0)) else (if i.val < 22 then 342601 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82168 else 0)) else (if i.val < 28 then 415141 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27402)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110402 else 0)))))

private theorem e2MarkRow151_checked : e2RoundedMul e2GridScale 47 e2LocalRow151 e2MarkRow150 = e2MarkRow151 := by decide +kernel

private theorem e2MarkRow151_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix151 = e2MarkRow151 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 877 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix150) = _
  rw [e2MarkRow150_exact, e2LocalRow151_checked, e2MarkRow151_checked]

private def e2PrimePrefix152 : List ℕ := 881 :: e2PrimePrefix151

private def e2LocalRow152 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435109 else 0)) else (if i.val < 4 then 345 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow152_checked : e2LocalRoundedPrime e2GridScale 47 881 3 = e2LocalRow152 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow152 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184659186 else 0)) else (if i.val < 4 then 62182173 else (if i.val < 5 then 0 else 9293216))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976930 else 0)) else (if i.val < 10 then 7389201 else (if i.val < 11 then 0 else 112702)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27756 else 0)) else (if i.val < 16 then 1728690 else (if i.val < 17 then 0 else 1592))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 287 else 0)) else (if i.val < 22 then 342603 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82167 else 0)) else (if i.val < 28 then 415149 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27401)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110404 else 0)))))

private theorem e2MarkRow152_checked : e2RoundedMul e2GridScale 47 e2LocalRow152 e2MarkRow151 = e2MarkRow152 := by decide +kernel

private theorem e2MarkRow152_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix152 = e2MarkRow152 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 881 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix151) = _
  rw [e2MarkRow151_exact, e2LocalRow152_checked, e2MarkRow152_checked]

private def e2PrimePrefix153 : List ℕ := 883 :: e2PrimePrefix152

private def e2LocalRow153 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435111 else 0)) else (if i.val < 4 then 343 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow153_checked : e2LocalRoundedPrime e2GridScale 47 883 3 = e2LocalRow153 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow153 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184658948 else 0)) else (if i.val < 4 then 62182329 else (if i.val < 5 then 0 else 9293204))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976927 else 0)) else (if i.val < 10 then 7389270 else (if i.val < 11 then 0 else 112701)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27755 else 0)) else (if i.val < 16 then 1728699 else (if i.val < 17 then 0 else 1591))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 286 else 0)) else (if i.val < 22 then 342605 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82166 else 0)) else (if i.val < 28 then 415157 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27400)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110406 else 0)))))

private theorem e2MarkRow153_checked : e2RoundedMul e2GridScale 47 e2LocalRow153 e2MarkRow152 = e2MarkRow153 := by decide +kernel

private theorem e2MarkRow153_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix153 = e2MarkRow153 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 883 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix152) = _
  rw [e2MarkRow152_exact, e2LocalRow153_checked, e2MarkRow153_checked]

private def e2PrimePrefix154 : List ℕ := 887 :: e2PrimePrefix153

private def e2LocalRow154 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435114 else 0)) else (if i.val < 4 then 340 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow154_checked : e2LocalRoundedPrime e2GridScale 47 887 3 = e2LocalRow154 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow154 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184658712 else 0)) else (if i.val < 4 then 62182483 else (if i.val < 5 then 0 else 9293192))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976924 else 0)) else (if i.val < 10 then 7389339 else (if i.val < 11 then 0 else 112700)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27754 else 0)) else (if i.val < 16 then 1728708 else (if i.val < 17 then 0 else 1590))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 285 else 0)) else (if i.val < 22 then 342607 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82165 else 0)) else (if i.val < 28 then 415165 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27399)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110408 else 0)))))

private theorem e2MarkRow154_checked : e2RoundedMul e2GridScale 47 e2LocalRow154 e2MarkRow153 = e2MarkRow154 := by decide +kernel

private theorem e2MarkRow154_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix154 = e2MarkRow154 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 887 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix153) = _
  rw [e2MarkRow153_exact, e2LocalRow154_checked, e2MarkRow154_checked]

private def e2PrimePrefix155 : List ℕ := 907 :: e2PrimePrefix154

private def e2LocalRow155 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435129 else 0)) else (if i.val < 4 then 325 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow155_checked : e2LocalRoundedPrime e2GridScale 47 907 3 = e2LocalRow155 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow155 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184658487 else 0)) else (if i.val < 4 then 62182630 else (if i.val < 5 then 0 else 9293180))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976921 else 0)) else (if i.val < 10 then 7389405 else (if i.val < 11 then 0 else 112699)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27753 else 0)) else (if i.val < 16 then 1728717 else (if i.val < 17 then 0 else 1589))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 284 else 0)) else (if i.val < 22 then 342608 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82164 else 0)) else (if i.val < 28 then 415173 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27398)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110409 else 0)))))

private theorem e2MarkRow155_checked : e2RoundedMul e2GridScale 47 e2LocalRow155 e2MarkRow154 = e2MarkRow155 := by decide +kernel

private theorem e2MarkRow155_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix155 = e2MarkRow155 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 907 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix154) = _
  rw [e2MarkRow154_exact, e2LocalRow155_checked, e2MarkRow155_checked]

private def e2PrimePrefix156 : List ℕ := 911 :: e2PrimePrefix155

private def e2LocalRow156 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435131 else 0)) else (if i.val < 4 then 323 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow156_checked : e2LocalRoundedPrime e2GridScale 47 911 3 = e2LocalRow156 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow156 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184658263 else 0)) else (if i.val < 4 then 62182776 else (if i.val < 5 then 0 else 9293168))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976918 else 0)) else (if i.val < 10 then 7389470 else (if i.val < 11 then 0 else 112698)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27752 else 0)) else (if i.val < 16 then 1728726 else (if i.val < 17 then 0 else 1588))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 283 else 0)) else (if i.val < 22 then 342609 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82163 else 0)) else (if i.val < 28 then 415181 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27397)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110410 else 0)))))

private theorem e2MarkRow156_checked : e2RoundedMul e2GridScale 47 e2LocalRow156 e2MarkRow155 = e2MarkRow156 := by decide +kernel

private theorem e2MarkRow156_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix156 = e2MarkRow156 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 911 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix155) = _
  rw [e2MarkRow155_exact, e2LocalRow156_checked, e2MarkRow156_checked]

private def e2PrimePrefix157 : List ℕ := 919 :: e2PrimePrefix156

private def e2LocalRow157 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435137 else 0)) else (if i.val < 4 then 317 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow157_checked : e2LocalRoundedPrime e2GridScale 47 919 3 = e2LocalRow157 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow157 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184658043 else 0)) else (if i.val < 4 then 62182920 else (if i.val < 5 then 0 else 9293156))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976915 else 0)) else (if i.val < 10 then 7389534 else (if i.val < 11 then 0 else 112697)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27751 else 0)) else (if i.val < 16 then 1728734 else (if i.val < 17 then 0 else 1587))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 282 else 0)) else (if i.val < 22 then 342610 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82162 else 0)) else (if i.val < 28 then 415189 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27396)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110411 else 0)))))

private theorem e2MarkRow157_checked : e2RoundedMul e2GridScale 47 e2LocalRow157 e2MarkRow156 = e2MarkRow157 := by decide +kernel

private theorem e2MarkRow157_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix157 = e2MarkRow157 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 919 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix156) = _
  rw [e2MarkRow156_exact, e2LocalRow157_checked, e2MarkRow157_checked]

private def e2PrimePrefix158 : List ℕ := 929 :: e2PrimePrefix157

private def e2LocalRow158 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435144 else 0)) else (if i.val < 4 then 310 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow158_checked : e2LocalRoundedPrime e2GridScale 47 929 3 = e2LocalRow158 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow158 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184657828 else 0)) else (if i.val < 4 then 62183060 else (if i.val < 5 then 0 else 9293145))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976912 else 0)) else (if i.val < 10 then 7389597 else (if i.val < 11 then 0 else 112696)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27750 else 0)) else (if i.val < 16 then 1728742 else (if i.val < 17 then 0 else 1586))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 281 else 0)) else (if i.val < 22 then 342611 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82161 else 0)) else (if i.val < 28 then 415197 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27395)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110412 else 0)))))

private theorem e2MarkRow158_checked : e2RoundedMul e2GridScale 47 e2LocalRow158 e2MarkRow157 = e2MarkRow158 := by decide +kernel

private theorem e2MarkRow158_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix158 = e2MarkRow158 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 929 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix157) = _
  rw [e2MarkRow157_exact, e2LocalRow158_checked, e2MarkRow158_checked]

private def e2PrimePrefix159 : List ℕ := 937 :: e2PrimePrefix158

private def e2LocalRow159 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435150 else 0)) else (if i.val < 4 then 305 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow159_checked : e2LocalRoundedPrime e2GridScale 47 937 3 = e2LocalRow159 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow159 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184657617 else 0)) else (if i.val < 4 then 62183198 else (if i.val < 5 then 0 else 9293134))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976909 else 0)) else (if i.val < 10 then 7389659 else (if i.val < 11 then 0 else 112695)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27749 else 0)) else (if i.val < 16 then 1728750 else (if i.val < 17 then 0 else 1585))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 280 else 0)) else (if i.val < 22 then 342612 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82160 else 0)) else (if i.val < 28 then 415204 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27394)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110413 else 0)))))

private theorem e2MarkRow159_checked : e2RoundedMul e2GridScale 47 e2LocalRow159 e2MarkRow158 = e2MarkRow159 := by decide +kernel

private theorem e2MarkRow159_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix159 = e2MarkRow159 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 937 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix158) = _
  rw [e2MarkRow158_exact, e2LocalRow159_checked, e2MarkRow159_checked]

private def e2PrimePrefix160 : List ℕ := 941 :: e2PrimePrefix159

private def e2LocalRow160 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435152 else 0)) else (if i.val < 4 then 302 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow160_checked : e2LocalRoundedPrime e2GridScale 47 941 3 = e2LocalRow160 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow160 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184657407 else 0)) else (if i.val < 4 then 62183335 else (if i.val < 5 then 0 else 9293123))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976906 else 0)) else (if i.val < 10 then 7389720 else (if i.val < 11 then 0 else 112694)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27748 else 0)) else (if i.val < 16 then 1728758 else (if i.val < 17 then 0 else 1584))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 279 else 0)) else (if i.val < 22 then 342613 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82159 else 0)) else (if i.val < 28 then 415211 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27393)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110414 else 0)))))

private theorem e2MarkRow160_checked : e2RoundedMul e2GridScale 47 e2LocalRow160 e2MarkRow159 = e2MarkRow160 := by decide +kernel

private theorem e2MarkRow160_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix160 = e2MarkRow160 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 941 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix159) = _
  rw [e2MarkRow159_exact, e2LocalRow160_checked, e2MarkRow160_checked]

private def e2PrimePrefix161 : List ℕ := 947 :: e2PrimePrefix160

private def e2LocalRow161 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435156 else 0)) else (if i.val < 4 then 299 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow161_checked : e2LocalRoundedPrime e2GridScale 47 947 3 = e2LocalRow161 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow161 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184657200 else 0)) else (if i.val < 4 then 62183471 else (if i.val < 5 then 0 else 9293112))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976903 else 0)) else (if i.val < 10 then 7389781 else (if i.val < 11 then 0 else 112693)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27747 else 0)) else (if i.val < 16 then 1728766 else (if i.val < 17 then 0 else 1583))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 278 else 0)) else (if i.val < 22 then 342614 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82158 else 0)) else (if i.val < 28 then 415218 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27392)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110415 else 0)))))

private theorem e2MarkRow161_checked : e2RoundedMul e2GridScale 47 e2LocalRow161 e2MarkRow160 = e2MarkRow161 := by decide +kernel

private theorem e2MarkRow161_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix161 = e2MarkRow161 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 947 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix160) = _
  rw [e2MarkRow160_exact, e2LocalRow161_checked, e2MarkRow161_checked]

private def e2PrimePrefix162 : List ℕ := 953 :: e2PrimePrefix161

private def e2LocalRow162 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435159 else 0)) else (if i.val < 4 then 295 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow162_checked : e2LocalRoundedPrime e2GridScale 47 953 3 = e2LocalRow162 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow162 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184656995 else 0)) else (if i.val < 4 then 62183605 else (if i.val < 5 then 0 else 9293101))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976900 else 0)) else (if i.val < 10 then 7389841 else (if i.val < 11 then 0 else 112692)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27746 else 0)) else (if i.val < 16 then 1728774 else (if i.val < 17 then 0 else 1582))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 277 else 0)) else (if i.val < 22 then 342615 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82157 else 0)) else (if i.val < 28 then 415225 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27391)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110416 else 0)))))

private theorem e2MarkRow162_checked : e2RoundedMul e2GridScale 47 e2LocalRow162 e2MarkRow161 = e2MarkRow162 := by decide +kernel

private theorem e2MarkRow162_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix162 = e2MarkRow162 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 953 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix161) = _
  rw [e2MarkRow161_exact, e2LocalRow162_checked, e2MarkRow162_checked]

private def e2PrimePrefix163 : List ℕ := 967 :: e2PrimePrefix162

private def e2LocalRow163 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435168 else 0)) else (if i.val < 4 then 286 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow163_checked : e2LocalRoundedPrime e2GridScale 47 967 3 = e2LocalRow163 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow163 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184656796 else 0)) else (if i.val < 4 then 62183735 else (if i.val < 5 then 0 else 9293091))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976897 else 0)) else (if i.val < 10 then 7389899 else (if i.val < 11 then 0 else 112691)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27745 else 0)) else (if i.val < 16 then 1728782 else (if i.val < 17 then 0 else 1581))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 276 else 0)) else (if i.val < 22 then 342616 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82156 else 0)) else (if i.val < 28 then 415232 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27390)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110417 else 0)))))

private theorem e2MarkRow163_checked : e2RoundedMul e2GridScale 47 e2LocalRow163 e2MarkRow162 = e2MarkRow163 := by decide +kernel

private theorem e2MarkRow163_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix163 = e2MarkRow163 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 967 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix162) = _
  rw [e2MarkRow162_exact, e2LocalRow163_checked, e2MarkRow163_checked]

private def e2PrimePrefix164 : List ℕ := 971 :: e2PrimePrefix163

private def e2LocalRow164 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435170 else 0)) else (if i.val < 4 then 284 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow164_checked : e2LocalRoundedPrime e2GridScale 47 971 3 = e2LocalRow164 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow164 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184656599 else 0)) else (if i.val < 4 then 62183864 else (if i.val < 5 then 0 else 9293081))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976894 else 0)) else (if i.val < 10 then 7389956 else (if i.val < 11 then 0 else 112690)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27744 else 0)) else (if i.val < 16 then 1728789 else (if i.val < 17 then 0 else 1580))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 275 else 0)) else (if i.val < 22 then 342617 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82155 else 0)) else (if i.val < 28 then 415239 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27389)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110418 else 0)))))

private theorem e2MarkRow164_checked : e2RoundedMul e2GridScale 47 e2LocalRow164 e2MarkRow163 = e2MarkRow164 := by decide +kernel

private theorem e2MarkRow164_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix164 = e2MarkRow164 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 971 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix163) = _
  rw [e2MarkRow163_exact, e2LocalRow164_checked, e2MarkRow164_checked]

private def e2PrimePrefix165 : List ℕ := 977 :: e2PrimePrefix164

private def e2LocalRow165 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435174 else 0)) else (if i.val < 4 then 280 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow165_checked : e2LocalRoundedPrime e2GridScale 47 977 3 = e2LocalRow165 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow165 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184656405 else 0)) else (if i.val < 4 then 62183991 else (if i.val < 5 then 0 else 9293071))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976891 else 0)) else (if i.val < 10 then 7390013 else (if i.val < 11 then 0 else 112689)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27743 else 0)) else (if i.val < 16 then 1728796 else (if i.val < 17 then 0 else 1579))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 274 else 0)) else (if i.val < 22 then 342618 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82154 else 0)) else (if i.val < 28 then 415246 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27388)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110419 else 0)))))

private theorem e2MarkRow165_checked : e2RoundedMul e2GridScale 47 e2LocalRow165 e2MarkRow164 = e2MarkRow165 := by decide +kernel

private theorem e2MarkRow165_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix165 = e2MarkRow165 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 977 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix164) = _
  rw [e2MarkRow164_exact, e2LocalRow165_checked, e2MarkRow165_checked]

private def e2PrimePrefix166 : List ℕ := 983 :: e2PrimePrefix165

private def e2LocalRow166 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435177 else 0)) else (if i.val < 4 then 277 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow166_checked : e2LocalRoundedPrime e2GridScale 47 983 3 = e2LocalRow166 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow166 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184656213 else 0)) else (if i.val < 4 then 62184116 else (if i.val < 5 then 0 else 9293061))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976888 else 0)) else (if i.val < 10 then 7390069 else (if i.val < 11 then 0 else 112688)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27742 else 0)) else (if i.val < 16 then 1728803 else (if i.val < 17 then 0 else 1578))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 273 else 0)) else (if i.val < 22 then 342619 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82153 else 0)) else (if i.val < 28 then 415253 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27387)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110420 else 0)))))

private theorem e2MarkRow166_checked : e2RoundedMul e2GridScale 47 e2LocalRow166 e2MarkRow165 = e2MarkRow166 := by decide +kernel

private theorem e2MarkRow166_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix166 = e2MarkRow166 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 983 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix165) = _
  rw [e2MarkRow165_exact, e2LocalRow166_checked, e2MarkRow166_checked]

private def e2PrimePrefix167 : List ℕ := 991 :: e2PrimePrefix166

private def e2LocalRow167 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435181 else 0)) else (if i.val < 4 then 273 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow167_checked : e2LocalRoundedPrime e2GridScale 47 991 3 = e2LocalRow167 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow167 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184656023 else 0)) else (if i.val < 4 then 62184240 else (if i.val < 5 then 0 else 9293051))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976885 else 0)) else (if i.val < 10 then 7390124 else (if i.val < 11 then 0 else 112687)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27741 else 0)) else (if i.val < 16 then 1728810 else (if i.val < 17 then 0 else 1577))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 272 else 0)) else (if i.val < 22 then 342620 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82152 else 0)) else (if i.val < 28 then 415260 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27386)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110421 else 0)))))

private theorem e2MarkRow167_checked : e2RoundedMul e2GridScale 47 e2LocalRow167 e2MarkRow166 = e2MarkRow167 := by decide +kernel

private theorem e2MarkRow167_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix167 = e2MarkRow167 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 991 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix166) = _
  rw [e2MarkRow166_exact, e2LocalRow167_checked, e2MarkRow167_checked]

private def e2PrimePrefix168 : List ℕ := 997 :: e2PrimePrefix167

private def e2LocalRow168 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435185 else 0)) else (if i.val < 4 then 269 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow168_checked : e2LocalRoundedPrime e2GridScale 47 997 3 = e2LocalRow168 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow168 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184655836 else 0)) else (if i.val < 4 then 62184362 else (if i.val < 5 then 0 else 9293041))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976883 else 0)) else (if i.val < 10 then 7390178 else (if i.val < 11 then 0 else 112686)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27740 else 0)) else (if i.val < 16 then 1728817 else (if i.val < 17 then 0 else 1576))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 271 else 0)) else (if i.val < 22 then 342621 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82151 else 0)) else (if i.val < 28 then 415266 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27385)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110422 else 0)))))

private theorem e2MarkRow168_checked : e2RoundedMul e2GridScale 47 e2LocalRow168 e2MarkRow167 = e2MarkRow168 := by decide +kernel

private theorem e2MarkRow168_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix168 = e2MarkRow168 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 997 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix167) = _
  rw [e2MarkRow167_exact, e2LocalRow168_checked, e2MarkRow168_checked]

private def e2PrimePrefix169 : List ℕ := 1009 :: e2PrimePrefix168

private def e2LocalRow169 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435191 else 0)) else (if i.val < 4 then 263 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow169_checked : e2LocalRoundedPrime e2GridScale 47 1009 3 = e2LocalRow169 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow169 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184655653 else 0)) else (if i.val < 4 then 62184481 else (if i.val < 5 then 0 else 9293031))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976881 else 0)) else (if i.val < 10 then 7390231 else (if i.val < 11 then 0 else 112685)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27739 else 0)) else (if i.val < 16 then 1728824 else (if i.val < 17 then 0 else 1575))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 270 else 0)) else (if i.val < 22 then 342622 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82150 else 0)) else (if i.val < 28 then 415272 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27384)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110423 else 0)))))

private theorem e2MarkRow169_checked : e2RoundedMul e2GridScale 47 e2LocalRow169 e2MarkRow168 = e2MarkRow169 := by decide +kernel

private theorem e2MarkRow169_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix169 = e2MarkRow169 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1009 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix168) = _
  rw [e2MarkRow168_exact, e2LocalRow169_checked, e2MarkRow169_checked]

private def e2PrimePrefix170 : List ℕ := 1013 :: e2PrimePrefix169

private def e2LocalRow170 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435193 else 0)) else (if i.val < 4 then 261 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow170_checked : e2LocalRoundedPrime e2GridScale 47 1013 3 = e2LocalRow170 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow170 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184655472 else 0)) else (if i.val < 4 then 62184599 else (if i.val < 5 then 0 else 9293021))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976879 else 0)) else (if i.val < 10 then 7390284 else (if i.val < 11 then 0 else 112684)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27738 else 0)) else (if i.val < 16 then 1728831 else (if i.val < 17 then 0 else 1574))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 269 else 0)) else (if i.val < 22 then 342623 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82149 else 0)) else (if i.val < 28 then 415278 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27383)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110424 else 0)))))

private theorem e2MarkRow170_checked : e2RoundedMul e2GridScale 47 e2LocalRow170 e2MarkRow169 = e2MarkRow170 := by decide +kernel

private theorem e2MarkRow170_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix170 = e2MarkRow170 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1013 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix169) = _
  rw [e2MarkRow169_exact, e2LocalRow170_checked, e2MarkRow170_checked]

private def e2PrimePrefix171 : List ℕ := 1019 :: e2PrimePrefix170

private def e2LocalRow171 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435196 else 0)) else (if i.val < 4 then 258 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow171_checked : e2LocalRoundedPrime e2GridScale 47 1019 3 = e2LocalRow171 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow171 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184655293 else 0)) else (if i.val < 4 then 62184716 else (if i.val < 5 then 0 else 9293011))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976877 else 0)) else (if i.val < 10 then 7390336 else (if i.val < 11 then 0 else 112683)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27737 else 0)) else (if i.val < 16 then 1728838 else (if i.val < 17 then 0 else 1573))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 268 else 0)) else (if i.val < 22 then 342624 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82148 else 0)) else (if i.val < 28 then 415284 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27382)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110425 else 0)))))

private theorem e2MarkRow171_checked : e2RoundedMul e2GridScale 47 e2LocalRow171 e2MarkRow170 = e2MarkRow171 := by decide +kernel

private theorem e2MarkRow171_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix171 = e2MarkRow171 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1019 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix170) = _
  rw [e2MarkRow170_exact, e2LocalRow171_checked, e2MarkRow171_checked]

private def e2PrimePrefix172 : List ℕ := 1021 :: e2PrimePrefix171

private def e2LocalRow172 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435197 else 0)) else (if i.val < 4 then 257 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow172_checked : e2LocalRoundedPrime e2GridScale 47 1021 3 = e2LocalRow172 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow172 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184655114 else 0)) else (if i.val < 4 then 62184832 else (if i.val < 5 then 0 else 9293002))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976875 else 0)) else (if i.val < 10 then 7390388 else (if i.val < 11 then 0 else 112682)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27736 else 0)) else (if i.val < 16 then 1728845 else (if i.val < 17 then 0 else 1572))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 267 else 0)) else (if i.val < 22 then 342625 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82147 else 0)) else (if i.val < 28 then 415290 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27381)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110426 else 0)))))

private theorem e2MarkRow172_checked : e2RoundedMul e2GridScale 47 e2LocalRow172 e2MarkRow171 = e2MarkRow172 := by decide +kernel

private theorem e2MarkRow172_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix172 = e2MarkRow172 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1021 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix171) = _
  rw [e2MarkRow171_exact, e2LocalRow172_checked, e2MarkRow172_checked]

private def e2PrimePrefix173 : List ℕ := 1031 :: e2PrimePrefix172

private def e2LocalRow173 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435202 else 0)) else (if i.val < 4 then 252 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow173_checked : e2LocalRoundedPrime e2GridScale 47 1031 3 = e2LocalRow173 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow173 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184654939 else 0)) else (if i.val < 4 then 62184946 else (if i.val < 5 then 0 else 9292993))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976873 else 0)) else (if i.val < 10 then 7390439 else (if i.val < 11 then 0 else 112681)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27735 else 0)) else (if i.val < 16 then 1728852 else (if i.val < 17 then 0 else 1571))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 266 else 0)) else (if i.val < 22 then 342626 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82146 else 0)) else (if i.val < 28 then 415296 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27380)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110427 else 0)))))

private theorem e2MarkRow173_checked : e2RoundedMul e2GridScale 47 e2LocalRow173 e2MarkRow172 = e2MarkRow173 := by decide +kernel

private theorem e2MarkRow173_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix173 = e2MarkRow173 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1031 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix172) = _
  rw [e2MarkRow172_exact, e2LocalRow173_checked, e2MarkRow173_checked]

private def e2PrimePrefix174 : List ℕ := 1033 :: e2PrimePrefix173

private def e2LocalRow174 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435203 else 0)) else (if i.val < 4 then 251 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow174_checked : e2LocalRoundedPrime e2GridScale 47 1033 3 = e2LocalRow174 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow174 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184654764 else 0)) else (if i.val < 4 then 62185060 else (if i.val < 5 then 0 else 9292984))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976871 else 0)) else (if i.val < 10 then 7390490 else (if i.val < 11 then 0 else 112680)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27734 else 0)) else (if i.val < 16 then 1728859 else (if i.val < 17 then 0 else 1570))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 265 else 0)) else (if i.val < 22 then 342627 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82145 else 0)) else (if i.val < 28 then 415302 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27379)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110428 else 0)))))

private theorem e2MarkRow174_checked : e2RoundedMul e2GridScale 47 e2LocalRow174 e2MarkRow173 = e2MarkRow174 := by decide +kernel

private theorem e2MarkRow174_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix174 = e2MarkRow174 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1033 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix173) = _
  rw [e2MarkRow173_exact, e2LocalRow174_checked, e2MarkRow174_checked]

private def e2PrimePrefix175 : List ℕ := 1039 :: e2PrimePrefix174

private def e2LocalRow175 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435206 else 0)) else (if i.val < 4 then 248 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow175_checked : e2LocalRoundedPrime e2GridScale 47 1039 3 = e2LocalRow175 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow175 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184654592 else 0)) else (if i.val < 4 then 62185172 else (if i.val < 5 then 0 else 9292975))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976869 else 0)) else (if i.val < 10 then 7390540 else (if i.val < 11 then 0 else 112679)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27733 else 0)) else (if i.val < 16 then 1728865 else (if i.val < 17 then 0 else 1569))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 264 else 0)) else (if i.val < 22 then 342628 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82144 else 0)) else (if i.val < 28 then 415308 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27378)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110429 else 0)))))

private theorem e2MarkRow175_checked : e2RoundedMul e2GridScale 47 e2LocalRow175 e2MarkRow174 = e2MarkRow175 := by decide +kernel

private theorem e2MarkRow175_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix175 = e2MarkRow175 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1039 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix174) = _
  rw [e2MarkRow174_exact, e2LocalRow175_checked, e2MarkRow175_checked]

private def e2PrimePrefix176 : List ℕ := 1049 :: e2PrimePrefix175

private def e2LocalRow176 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435211 else 0)) else (if i.val < 4 then 243 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow176_checked : e2LocalRoundedPrime e2GridScale 47 1049 3 = e2LocalRow176 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow176 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184654423 else 0)) else (if i.val < 4 then 62185282 else (if i.val < 5 then 0 else 9292966))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976867 else 0)) else (if i.val < 10 then 7390589 else (if i.val < 11 then 0 else 112678)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27732 else 0)) else (if i.val < 16 then 1728871 else (if i.val < 17 then 0 else 1568))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 263 else 0)) else (if i.val < 22 then 342629 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82143 else 0)) else (if i.val < 28 then 415314 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27377)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110430 else 0)))))

private theorem e2MarkRow176_checked : e2RoundedMul e2GridScale 47 e2LocalRow176 e2MarkRow175 = e2MarkRow176 := by decide +kernel

private theorem e2MarkRow176_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix176 = e2MarkRow176 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1049 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix175) = _
  rw [e2MarkRow175_exact, e2LocalRow176_checked, e2MarkRow176_checked]

private def e2PrimePrefix177 : List ℕ := 1051 :: e2PrimePrefix176

private def e2LocalRow177 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435212 else 0)) else (if i.val < 4 then 242 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow177_checked : e2LocalRoundedPrime e2GridScale 47 1051 3 = e2LocalRow177 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow177 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184654255 else 0)) else (if i.val < 4 then 62185391 else (if i.val < 5 then 0 else 9292957))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976865 else 0)) else (if i.val < 10 then 7390638 else (if i.val < 11 then 0 else 112677)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27731 else 0)) else (if i.val < 16 then 1728877 else (if i.val < 17 then 0 else 1567))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 262 else 0)) else (if i.val < 22 then 342630 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82142 else 0)) else (if i.val < 28 then 415320 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27376)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110431 else 0)))))

private theorem e2MarkRow177_checked : e2RoundedMul e2GridScale 47 e2LocalRow177 e2MarkRow176 = e2MarkRow177 := by decide +kernel

private theorem e2MarkRow177_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix177 = e2MarkRow177 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1051 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix176) = _
  rw [e2MarkRow176_exact, e2LocalRow177_checked, e2MarkRow177_checked]

private def e2PrimePrefix178 : List ℕ := 1061 :: e2PrimePrefix177

private def e2LocalRow178 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435216 else 0)) else (if i.val < 4 then 238 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow178_checked : e2LocalRoundedPrime e2GridScale 47 1061 3 = e2LocalRow178 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow178 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184654089 else 0)) else (if i.val < 4 then 62185499 else (if i.val < 5 then 0 else 9292948))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976863 else 0)) else (if i.val < 10 then 7390686 else (if i.val < 11 then 0 else 112676)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27730 else 0)) else (if i.val < 16 then 1728883 else (if i.val < 17 then 0 else 1566))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 261 else 0)) else (if i.val < 22 then 342631 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82141 else 0)) else (if i.val < 28 then 415326 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27375)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110432 else 0)))))

private theorem e2MarkRow178_checked : e2RoundedMul e2GridScale 47 e2LocalRow178 e2MarkRow177 = e2MarkRow178 := by decide +kernel

private theorem e2MarkRow178_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix178 = e2MarkRow178 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1061 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix177) = _
  rw [e2MarkRow177_exact, e2LocalRow178_checked, e2MarkRow178_checked]

private def e2PrimePrefix179 : List ℕ := 1063 :: e2PrimePrefix178

private def e2LocalRow179 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435217 else 0)) else (if i.val < 4 then 237 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow179_checked : e2LocalRoundedPrime e2GridScale 47 1063 3 = e2LocalRow179 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow179 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184653924 else 0)) else (if i.val < 4 then 62185606 else (if i.val < 5 then 0 else 9292939))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976861 else 0)) else (if i.val < 10 then 7390734 else (if i.val < 11 then 0 else 112675)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27729 else 0)) else (if i.val < 16 then 1728889 else (if i.val < 17 then 0 else 1565))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 260 else 0)) else (if i.val < 22 then 342632 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82140 else 0)) else (if i.val < 28 then 415332 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27374)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110433 else 0)))))

private theorem e2MarkRow179_checked : e2RoundedMul e2GridScale 47 e2LocalRow179 e2MarkRow178 = e2MarkRow179 := by decide +kernel

private theorem e2MarkRow179_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix179 = e2MarkRow179 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1063 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix178) = _
  rw [e2MarkRow178_exact, e2LocalRow179_checked, e2MarkRow179_checked]

private def e2PrimePrefix180 : List ℕ := 1069 :: e2PrimePrefix179

private def e2LocalRow180 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435221 else 0)) else (if i.val < 4 then 234 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow180_checked : e2LocalRoundedPrime e2GridScale 47 1069 3 = e2LocalRow180 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow180 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184653762 else 0)) else (if i.val < 4 then 62185712 else (if i.val < 5 then 0 else 9292930))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976859 else 0)) else (if i.val < 10 then 7390781 else (if i.val < 11 then 0 else 112674)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27728 else 0)) else (if i.val < 16 then 1728895 else (if i.val < 17 then 0 else 1564))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 259 else 0)) else (if i.val < 22 then 342633 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82139 else 0)) else (if i.val < 28 then 415338 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27373)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110434 else 0)))))

private theorem e2MarkRow180_checked : e2RoundedMul e2GridScale 47 e2LocalRow180 e2MarkRow179 = e2MarkRow180 := by decide +kernel

private theorem e2MarkRow180_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix180 = e2MarkRow180 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1069 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix179) = _
  rw [e2MarkRow179_exact, e2LocalRow180_checked, e2MarkRow180_checked]

private def e2PrimePrefix181 : List ℕ := 1087 :: e2PrimePrefix180

private def e2LocalRow181 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435228 else 0)) else (if i.val < 4 then 226 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow181_checked : e2LocalRoundedPrime e2GridScale 47 1087 3 = e2LocalRow181 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow181 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184653605 else 0)) else (if i.val < 4 then 62185814 else (if i.val < 5 then 0 else 9292922))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976857 else 0)) else (if i.val < 10 then 7390827 else (if i.val < 11 then 0 else 112673)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27727 else 0)) else (if i.val < 16 then 1728901 else (if i.val < 17 then 0 else 1563))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 258 else 0)) else (if i.val < 22 then 342634 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82138 else 0)) else (if i.val < 28 then 415343 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27372)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110435 else 0)))))

private theorem e2MarkRow181_checked : e2RoundedMul e2GridScale 47 e2LocalRow181 e2MarkRow180 = e2MarkRow181 := by decide +kernel

private theorem e2MarkRow181_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix181 = e2MarkRow181 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1087 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix180) = _
  rw [e2MarkRow180_exact, e2LocalRow181_checked, e2MarkRow181_checked]

private def e2PrimePrefix182 : List ℕ := 1091 :: e2PrimePrefix181

private def e2LocalRow182 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435229 else 0)) else (if i.val < 4 then 225 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow182_checked : e2LocalRoundedPrime e2GridScale 47 1091 3 = e2LocalRow182 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow182 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184653448 else 0)) else (if i.val < 4 then 62185916 else (if i.val < 5 then 0 else 9292914))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976855 else 0)) else (if i.val < 10 then 7390872 else (if i.val < 11 then 0 else 112672)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27726 else 0)) else (if i.val < 16 then 1728907 else (if i.val < 17 then 0 else 1562))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 257 else 0)) else (if i.val < 22 then 342635 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82137 else 0)) else (if i.val < 28 then 415348 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27371)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110436 else 0)))))

private theorem e2MarkRow182_checked : e2RoundedMul e2GridScale 47 e2LocalRow182 e2MarkRow181 = e2MarkRow182 := by decide +kernel

private theorem e2MarkRow182_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix182 = e2MarkRow182 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1091 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix181) = _
  rw [e2MarkRow181_exact, e2LocalRow182_checked, e2MarkRow182_checked]

private def e2PrimePrefix183 : List ℕ := 1093 :: e2PrimePrefix182

private def e2LocalRow183 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435230 else 0)) else (if i.val < 4 then 224 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow183_checked : e2LocalRoundedPrime e2GridScale 47 1093 3 = e2LocalRow183 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow183 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184653292 else 0)) else (if i.val < 4 then 62186017 else (if i.val < 5 then 0 else 9292906))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976853 else 0)) else (if i.val < 10 then 7390917 else (if i.val < 11 then 0 else 112671)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27725 else 0)) else (if i.val < 16 then 1728913 else (if i.val < 17 then 0 else 1561))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 256 else 0)) else (if i.val < 22 then 342636 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82136 else 0)) else (if i.val < 28 then 415353 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27370)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110437 else 0)))))

private theorem e2MarkRow183_checked : e2RoundedMul e2GridScale 47 e2LocalRow183 e2MarkRow182 = e2MarkRow183 := by decide +kernel

private theorem e2MarkRow183_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix183 = e2MarkRow183 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1093 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix182) = _
  rw [e2MarkRow182_exact, e2LocalRow183_checked, e2MarkRow183_checked]

private def e2PrimePrefix184 : List ℕ := 1097 :: e2PrimePrefix183

private def e2LocalRow184 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435232 else 0)) else (if i.val < 4 then 222 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow184_checked : e2LocalRoundedPrime e2GridScale 47 1097 3 = e2LocalRow184 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow184 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184653137 else 0)) else (if i.val < 4 then 62186117 else (if i.val < 5 then 0 else 9292898))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976851 else 0)) else (if i.val < 10 then 7390962 else (if i.val < 11 then 0 else 112670)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27724 else 0)) else (if i.val < 16 then 1728919 else (if i.val < 17 then 0 else 1560))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 255 else 0)) else (if i.val < 22 then 342637 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82135 else 0)) else (if i.val < 28 then 415358 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27369)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110438 else 0)))))

private theorem e2MarkRow184_checked : e2RoundedMul e2GridScale 47 e2LocalRow184 e2MarkRow183 = e2MarkRow184 := by decide +kernel

private theorem e2MarkRow184_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix184 = e2MarkRow184 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1097 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix183) = _
  rw [e2MarkRow183_exact, e2LocalRow184_checked, e2MarkRow184_checked]

private def e2PrimePrefix185 : List ℕ := 1103 :: e2PrimePrefix184

private def e2LocalRow185 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435234 else 0)) else (if i.val < 4 then 220 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow185_checked : e2LocalRoundedPrime e2GridScale 47 1103 3 = e2LocalRow185 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow185 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184652984 else 0)) else (if i.val < 4 then 62186216 else (if i.val < 5 then 0 else 9292890))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976849 else 0)) else (if i.val < 10 then 7391006 else (if i.val < 11 then 0 else 112669)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27723 else 0)) else (if i.val < 16 then 1728925 else (if i.val < 17 then 0 else 1559))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 254 else 0)) else (if i.val < 22 then 342638 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82134 else 0)) else (if i.val < 28 then 415363 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27368)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110439 else 0)))))

private theorem e2MarkRow185_checked : e2RoundedMul e2GridScale 47 e2LocalRow185 e2MarkRow184 = e2MarkRow185 := by decide +kernel

private theorem e2MarkRow185_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix185 = e2MarkRow185 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1103 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix184) = _
  rw [e2MarkRow184_exact, e2LocalRow185_checked, e2MarkRow185_checked]

private def e2PrimePrefix186 : List ℕ := 1109 :: e2PrimePrefix185

private def e2LocalRow186 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435237 else 0)) else (if i.val < 4 then 218 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow186_checked : e2LocalRoundedPrime e2GridScale 47 1109 3 = e2LocalRow186 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow186 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184652833 else 0)) else (if i.val < 4 then 62186315 else (if i.val < 5 then 0 else 9292882))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976847 else 0)) else (if i.val < 10 then 7391050 else (if i.val < 11 then 0 else 112668)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27722 else 0)) else (if i.val < 16 then 1728931 else (if i.val < 17 then 0 else 1558))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 253 else 0)) else (if i.val < 22 then 342639 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82133 else 0)) else (if i.val < 28 then 415368 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27367)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110440 else 0)))))

private theorem e2MarkRow186_checked : e2RoundedMul e2GridScale 47 e2LocalRow186 e2MarkRow185 = e2MarkRow186 := by decide +kernel

private theorem e2MarkRow186_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix186 = e2MarkRow186 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1109 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix185) = _
  rw [e2MarkRow185_exact, e2LocalRow186_checked, e2MarkRow186_checked]

private def e2PrimePrefix187 : List ℕ := 1117 :: e2PrimePrefix186

private def e2LocalRow187 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435240 else 0)) else (if i.val < 4 then 214 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow187_checked : e2LocalRoundedPrime e2GridScale 47 1117 3 = e2LocalRow187 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow187 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184652684 else 0)) else (if i.val < 4 then 62186412 else (if i.val < 5 then 0 else 9292874))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976845 else 0)) else (if i.val < 10 then 7391093 else (if i.val < 11 then 0 else 112667)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27721 else 0)) else (if i.val < 16 then 1728937 else (if i.val < 17 then 0 else 1557))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 252 else 0)) else (if i.val < 22 then 342640 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82132 else 0)) else (if i.val < 28 then 415373 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27366)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110441 else 0)))))

private theorem e2MarkRow187_checked : e2RoundedMul e2GridScale 47 e2LocalRow187 e2MarkRow186 = e2MarkRow187 := by decide +kernel

private theorem e2MarkRow187_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix187 = e2MarkRow187 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1117 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix186) = _
  rw [e2MarkRow186_exact, e2LocalRow187_checked, e2MarkRow187_checked]

private def e2PrimePrefix188 : List ℕ := 1123 :: e2PrimePrefix187

private def e2LocalRow188 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435242 else 0)) else (if i.val < 4 then 212 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow188_checked : e2LocalRoundedPrime e2GridScale 47 1123 3 = e2LocalRow188 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow188 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184652536 else 0)) else (if i.val < 4 then 62186508 else (if i.val < 5 then 0 else 9292866))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976843 else 0)) else (if i.val < 10 then 7391136 else (if i.val < 11 then 0 else 112666)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27720 else 0)) else (if i.val < 16 then 1728942 else (if i.val < 17 then 0 else 1556))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 251 else 0)) else (if i.val < 22 then 342641 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82131 else 0)) else (if i.val < 28 then 415378 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27365)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110442 else 0)))))

private theorem e2MarkRow188_checked : e2RoundedMul e2GridScale 47 e2LocalRow188 e2MarkRow187 = e2MarkRow188 := by decide +kernel

private theorem e2MarkRow188_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix188 = e2MarkRow188 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1123 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix187) = _
  rw [e2MarkRow187_exact, e2LocalRow188_checked, e2MarkRow188_checked]

private def e2PrimePrefix189 : List ℕ := 1129 :: e2PrimePrefix188

private def e2LocalRow189 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435245 else 0)) else (if i.val < 4 then 210 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow189_checked : e2LocalRoundedPrime e2GridScale 47 1129 3 = e2LocalRow189 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow189 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184652390 else 0)) else (if i.val < 4 then 62186603 else (if i.val < 5 then 0 else 9292858))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976841 else 0)) else (if i.val < 10 then 7391178 else (if i.val < 11 then 0 else 112665)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27719 else 0)) else (if i.val < 16 then 1728947 else (if i.val < 17 then 0 else 1555))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 250 else 0)) else (if i.val < 22 then 342642 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82130 else 0)) else (if i.val < 28 then 415383 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27364)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110443 else 0)))))

private theorem e2MarkRow189_checked : e2RoundedMul e2GridScale 47 e2LocalRow189 e2MarkRow188 = e2MarkRow189 := by decide +kernel

private theorem e2MarkRow189_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix189 = e2MarkRow189 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1129 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix188) = _
  rw [e2MarkRow188_exact, e2LocalRow189_checked, e2MarkRow189_checked]

private def e2PrimePrefix190 : List ℕ := 1151 :: e2PrimePrefix189

private def e2LocalRow190 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435252 else 0)) else (if i.val < 4 then 202 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow190_checked : e2LocalRoundedPrime e2GridScale 47 1151 3 = e2LocalRow190 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow190 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184652249 else 0)) else (if i.val < 4 then 62186694 else (if i.val < 5 then 0 else 9292850))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976839 else 0)) else (if i.val < 10 then 7391219 else (if i.val < 11 then 0 else 112664)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27718 else 0)) else (if i.val < 16 then 1728952 else (if i.val < 17 then 0 else 1554))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 249 else 0)) else (if i.val < 22 then 342643 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82129 else 0)) else (if i.val < 28 then 415388 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27363)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110444 else 0)))))

private theorem e2MarkRow190_checked : e2RoundedMul e2GridScale 47 e2LocalRow190 e2MarkRow189 = e2MarkRow190 := by decide +kernel

private theorem e2MarkRow190_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix190 = e2MarkRow190 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1151 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix189) = _
  rw [e2MarkRow189_exact, e2LocalRow190_checked, e2MarkRow190_checked]

private def e2PrimePrefix191 : List ℕ := 1153 :: e2PrimePrefix190

private def e2LocalRow191 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435253 else 0)) else (if i.val < 4 then 201 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow191_checked : e2LocalRoundedPrime e2GridScale 47 1153 3 = e2LocalRow191 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow191 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184652109 else 0)) else (if i.val < 4 then 62186785 else (if i.val < 5 then 0 else 9292842))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976837 else 0)) else (if i.val < 10 then 7391259 else (if i.val < 11 then 0 else 112663)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27717 else 0)) else (if i.val < 16 then 1728957 else (if i.val < 17 then 0 else 1553))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 248 else 0)) else (if i.val < 22 then 342644 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82128 else 0)) else (if i.val < 28 then 415393 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27362)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110445 else 0)))))

private theorem e2MarkRow191_checked : e2RoundedMul e2GridScale 47 e2LocalRow191 e2MarkRow190 = e2MarkRow191 := by decide +kernel

private theorem e2MarkRow191_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix191 = e2MarkRow191 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1153 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix190) = _
  rw [e2MarkRow190_exact, e2LocalRow191_checked, e2MarkRow191_checked]

private def e2PrimePrefix192 : List ℕ := 1163 :: e2PrimePrefix191

private def e2LocalRow192 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435257 else 0)) else (if i.val < 4 then 198 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow192_checked : e2LocalRoundedPrime e2GridScale 47 1163 3 = e2LocalRow192 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow192 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184651972 else 0)) else (if i.val < 4 then 62186875 else (if i.val < 5 then 0 else 9292835))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976835 else 0)) else (if i.val < 10 then 7391299 else (if i.val < 11 then 0 else 112662)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27716 else 0)) else (if i.val < 16 then 1728962 else (if i.val < 17 then 0 else 1552))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 247 else 0)) else (if i.val < 22 then 342645 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82127 else 0)) else (if i.val < 28 then 415398 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27361)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110446 else 0)))))

private theorem e2MarkRow192_checked : e2RoundedMul e2GridScale 47 e2LocalRow192 e2MarkRow191 = e2MarkRow192 := by decide +kernel

private theorem e2MarkRow192_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix192 = e2MarkRow192 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1163 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix191) = _
  rw [e2MarkRow191_exact, e2LocalRow192_checked, e2MarkRow192_checked]

private def e2PrimePrefix193 : List ℕ := 1171 :: e2PrimePrefix192

private def e2LocalRow193 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435259 else 0)) else (if i.val < 4 then 195 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow193_checked : e2LocalRoundedPrime e2GridScale 47 1171 3 = e2LocalRow193 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow193 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184651836 else 0)) else (if i.val < 4 then 62186963 else (if i.val < 5 then 0 else 9292828))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976833 else 0)) else (if i.val < 10 then 7391338 else (if i.val < 11 then 0 else 112661)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27715 else 0)) else (if i.val < 16 then 1728967 else (if i.val < 17 then 0 else 1551))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 246 else 0)) else (if i.val < 22 then 342646 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82126 else 0)) else (if i.val < 28 then 415403 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27360)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110447 else 0)))))

private theorem e2MarkRow193_checked : e2RoundedMul e2GridScale 47 e2LocalRow193 e2MarkRow192 = e2MarkRow193 := by decide +kernel

private theorem e2MarkRow193_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix193 = e2MarkRow193 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1171 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix192) = _
  rw [e2MarkRow192_exact, e2LocalRow193_checked, e2MarkRow193_checked]

private def e2PrimePrefix194 : List ℕ := 1181 :: e2PrimePrefix193

private def e2LocalRow194 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435262 else 0)) else (if i.val < 4 then 192 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow194_checked : e2LocalRoundedPrime e2GridScale 47 1181 3 = e2LocalRow194 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow194 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184651702 else 0)) else (if i.val < 4 then 62187050 else (if i.val < 5 then 0 else 9292821))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976831 else 0)) else (if i.val < 10 then 7391377 else (if i.val < 11 then 0 else 112660)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27714 else 0)) else (if i.val < 16 then 1728972 else (if i.val < 17 then 0 else 1550))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 245 else 0)) else (if i.val < 22 then 342647 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82125 else 0)) else (if i.val < 28 then 415407 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27359)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110448 else 0)))))

private theorem e2MarkRow194_checked : e2RoundedMul e2GridScale 47 e2LocalRow194 e2MarkRow193 = e2MarkRow194 := by decide +kernel

private theorem e2MarkRow194_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix194 = e2MarkRow194 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1181 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix193) = _
  rw [e2MarkRow193_exact, e2LocalRow194_checked, e2MarkRow194_checked]

private def e2PrimePrefix195 : List ℕ := 1187 :: e2PrimePrefix194

private def e2LocalRow195 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435264 else 0)) else (if i.val < 4 then 190 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow195_checked : e2LocalRoundedPrime e2GridScale 47 1187 3 = e2LocalRow195 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow195 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184651569 else 0)) else (if i.val < 4 then 62187136 else (if i.val < 5 then 0 else 9292814))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976829 else 0)) else (if i.val < 10 then 7391415 else (if i.val < 11 then 0 else 112659)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27713 else 0)) else (if i.val < 16 then 1728977 else (if i.val < 17 then 0 else 1549))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 244 else 0)) else (if i.val < 22 then 342648 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82124 else 0)) else (if i.val < 28 then 415411 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27358)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110449 else 0)))))

private theorem e2MarkRow195_checked : e2RoundedMul e2GridScale 47 e2LocalRow195 e2MarkRow194 = e2MarkRow195 := by decide +kernel

private theorem e2MarkRow195_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix195 = e2MarkRow195 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1187 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix194) = _
  rw [e2MarkRow194_exact, e2LocalRow195_checked, e2MarkRow195_checked]

private def e2PrimePrefix196 : List ℕ := 1193 :: e2PrimePrefix195

private def e2LocalRow196 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435267 else 0)) else (if i.val < 4 then 188 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow196_checked : e2LocalRoundedPrime e2GridScale 47 1193 3 = e2LocalRow196 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow196 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184651438 else 0)) else (if i.val < 4 then 62187221 else (if i.val < 5 then 0 else 9292807))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976827 else 0)) else (if i.val < 10 then 7391453 else (if i.val < 11 then 0 else 112658)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27712 else 0)) else (if i.val < 16 then 1728982 else (if i.val < 17 then 0 else 1548))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 243 else 0)) else (if i.val < 22 then 342649 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82123 else 0)) else (if i.val < 28 then 415415 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27357)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110450 else 0)))))

private theorem e2MarkRow196_checked : e2RoundedMul e2GridScale 47 e2LocalRow196 e2MarkRow195 = e2MarkRow196 := by decide +kernel

private theorem e2MarkRow196_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix196 = e2MarkRow196 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1193 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix195) = _
  rw [e2MarkRow195_exact, e2LocalRow196_checked, e2MarkRow196_checked]

private def e2PrimePrefix197 : List ℕ := 1201 :: e2PrimePrefix196

private def e2LocalRow197 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435269 else 0)) else (if i.val < 4 then 185 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow197_checked : e2LocalRoundedPrime e2GridScale 47 1201 3 = e2LocalRow197 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow197 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184651309 else 0)) else (if i.val < 4 then 62187304 else (if i.val < 5 then 0 else 9292800))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976825 else 0)) else (if i.val < 10 then 7391490 else (if i.val < 11 then 0 else 112657)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27711 else 0)) else (if i.val < 16 then 1728987 else (if i.val < 17 then 0 else 1547))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 242 else 0)) else (if i.val < 22 then 342650 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82122 else 0)) else (if i.val < 28 then 415419 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27356)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110451 else 0)))))

private theorem e2MarkRow197_checked : e2RoundedMul e2GridScale 47 e2LocalRow197 e2MarkRow196 = e2MarkRow197 := by decide +kernel

private theorem e2MarkRow197_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix197 = e2MarkRow197 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1201 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix196) = _
  rw [e2MarkRow196_exact, e2LocalRow197_checked, e2MarkRow197_checked]

private def e2PrimePrefix198 : List ℕ := 1213 :: e2PrimePrefix197

private def e2LocalRow198 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435273 else 0)) else (if i.val < 4 then 182 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow198_checked : e2LocalRoundedPrime e2GridScale 47 1213 3 = e2LocalRow198 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow198 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184651183 else 0)) else (if i.val < 4 then 62187386 else (if i.val < 5 then 0 else 9292793))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976823 else 0)) else (if i.val < 10 then 7391527 else (if i.val < 11 then 0 else 112656)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27710 else 0)) else (if i.val < 16 then 1728992 else (if i.val < 17 then 0 else 1546))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 241 else 0)) else (if i.val < 22 then 342651 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82121 else 0)) else (if i.val < 28 then 415423 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27355)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110452 else 0)))))

private theorem e2MarkRow198_checked : e2RoundedMul e2GridScale 47 e2LocalRow198 e2MarkRow197 = e2MarkRow198 := by decide +kernel

private theorem e2MarkRow198_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix198 = e2MarkRow198 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1213 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix197) = _
  rw [e2MarkRow197_exact, e2LocalRow198_checked, e2MarkRow198_checked]

private def e2PrimePrefix199 : List ℕ := 1217 :: e2PrimePrefix198

private def e2LocalRow199 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435274 else 0)) else (if i.val < 4 then 181 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow199_checked : e2LocalRoundedPrime e2GridScale 47 1217 3 = e2LocalRow199 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow199 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184651057 else 0)) else (if i.val < 4 then 62187468 else (if i.val < 5 then 0 else 9292786))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976821 else 0)) else (if i.val < 10 then 7391563 else (if i.val < 11 then 0 else 112655)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27709 else 0)) else (if i.val < 16 then 1728997 else (if i.val < 17 then 0 else 1545))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 240 else 0)) else (if i.val < 22 then 342652 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82120 else 0)) else (if i.val < 28 then 415427 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27354)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110453 else 0)))))

private theorem e2MarkRow199_checked : e2RoundedMul e2GridScale 47 e2LocalRow199 e2MarkRow198 = e2MarkRow199 := by decide +kernel

private theorem e2MarkRow199_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix199 = e2MarkRow199 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1217 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix198) = _
  rw [e2MarkRow198_exact, e2LocalRow199_checked, e2MarkRow199_checked]

private def e2PrimePrefix200 : List ℕ := 1223 :: e2PrimePrefix199

private def e2LocalRow200 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435275 else 0)) else (if i.val < 4 then 179 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow200_checked : e2LocalRoundedPrime e2GridScale 47 1223 3 = e2LocalRow200 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow200 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184650932 else 0)) else (if i.val < 4 then 62187549 else (if i.val < 5 then 0 else 9292779))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976819 else 0)) else (if i.val < 10 then 7391599 else (if i.val < 11 then 0 else 112654)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27708 else 0)) else (if i.val < 16 then 1729002 else (if i.val < 17 then 0 else 1544))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 239 else 0)) else (if i.val < 22 then 342653 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82119 else 0)) else (if i.val < 28 then 415431 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27353)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110454 else 0)))))

private theorem e2MarkRow200_checked : e2RoundedMul e2GridScale 47 e2LocalRow200 e2MarkRow199 = e2MarkRow200 := by decide +kernel

private theorem e2MarkRow200_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix200 = e2MarkRow200 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1223 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix199) = _
  rw [e2MarkRow199_exact, e2LocalRow200_checked, e2MarkRow200_checked]

#check e2MarkRow200_exact

private def e2PrimePrefix201 : List ℕ := 1229 :: e2PrimePrefix200

private def e2LocalRow201 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435278 else 0)) else (if i.val < 4 then 177 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow201_checked : e2LocalRoundedPrime e2GridScale 47 1229 3 = e2LocalRow201 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow201 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184650809 else 0)) else (if i.val < 4 then 62187629 else (if i.val < 5 then 0 else 9292772))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976817 else 0)) else (if i.val < 10 then 7391635 else (if i.val < 11 then 0 else 112653)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27707 else 0)) else (if i.val < 16 then 1729006 else (if i.val < 17 then 0 else 1543))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 238 else 0)) else (if i.val < 22 then 342654 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82118 else 0)) else (if i.val < 28 then 415435 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27352)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110455 else 0)))))

private theorem e2MarkRow201_checked : e2RoundedMul e2GridScale 47 e2LocalRow201 e2MarkRow200 = e2MarkRow201 := by decide +kernel

private theorem e2MarkRow201_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix201 = e2MarkRow201 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1229 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix200) = _
  rw [e2MarkRow200_exact, e2LocalRow201_checked, e2MarkRow201_checked]

private def e2PrimePrefix202 : List ℕ := 1231 :: e2PrimePrefix201

private def e2LocalRow202 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435278 else 0)) else (if i.val < 4 then 176 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow202_checked : e2LocalRoundedPrime e2GridScale 47 1231 3 = e2LocalRow202 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow202 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184650686 else 0)) else (if i.val < 4 then 62187708 else (if i.val < 5 then 0 else 9292765))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976815 else 0)) else (if i.val < 10 then 7391670 else (if i.val < 11 then 0 else 112652)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27706 else 0)) else (if i.val < 16 then 1729010 else (if i.val < 17 then 0 else 1542))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 237 else 0)) else (if i.val < 22 then 342655 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82117 else 0)) else (if i.val < 28 then 415439 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27351)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110456 else 0)))))

private theorem e2MarkRow202_checked : e2RoundedMul e2GridScale 47 e2LocalRow202 e2MarkRow201 = e2MarkRow202 := by decide +kernel

private theorem e2MarkRow202_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix202 = e2MarkRow202 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1231 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix201) = _
  rw [e2MarkRow201_exact, e2LocalRow202_checked, e2MarkRow202_checked]

private def e2PrimePrefix203 : List ℕ := 1237 :: e2PrimePrefix202

private def e2LocalRow203 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435279 else 0)) else (if i.val < 4 then 175 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow203_checked : e2LocalRoundedPrime e2GridScale 47 1237 3 = e2LocalRow203 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow203 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184650564 else 0)) else (if i.val < 4 then 62187787 else (if i.val < 5 then 0 else 9292758))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976813 else 0)) else (if i.val < 10 then 7391705 else (if i.val < 11 then 0 else 112651)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27705 else 0)) else (if i.val < 16 then 1729014 else (if i.val < 17 then 0 else 1541))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 236 else 0)) else (if i.val < 22 then 342656 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82116 else 0)) else (if i.val < 28 then 415443 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27350)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110457 else 0)))))

private theorem e2MarkRow203_checked : e2RoundedMul e2GridScale 47 e2LocalRow203 e2MarkRow202 = e2MarkRow203 := by decide +kernel

private theorem e2MarkRow203_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix203 = e2MarkRow203 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1237 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix202) = _
  rw [e2MarkRow202_exact, e2LocalRow203_checked, e2MarkRow203_checked]

private def e2PrimePrefix204 : List ℕ := 1249 :: e2PrimePrefix203

private def e2LocalRow204 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435283 else 0)) else (if i.val < 4 then 171 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow204_checked : e2LocalRoundedPrime e2GridScale 47 1249 3 = e2LocalRow204 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow204 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184650444 else 0)) else (if i.val < 4 then 62187864 else (if i.val < 5 then 0 else 9292752))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976811 else 0)) else (if i.val < 10 then 7391739 else (if i.val < 11 then 0 else 112650)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27704 else 0)) else (if i.val < 16 then 1729018 else (if i.val < 17 then 0 else 1540))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 235 else 0)) else (if i.val < 22 then 342657 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82115 else 0)) else (if i.val < 28 then 415447 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27349)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110458 else 0)))))

private theorem e2MarkRow204_checked : e2RoundedMul e2GridScale 47 e2LocalRow204 e2MarkRow203 = e2MarkRow204 := by decide +kernel

private theorem e2MarkRow204_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix204 = e2MarkRow204 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1249 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix203) = _
  rw [e2MarkRow203_exact, e2LocalRow204_checked, e2MarkRow204_checked]

private def e2PrimePrefix205 : List ℕ := 1259 :: e2PrimePrefix204

private def e2LocalRow205 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435285 else 0)) else (if i.val < 4 then 169 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow205_checked : e2LocalRoundedPrime e2GridScale 47 1259 3 = e2LocalRow205 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow205 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184650326 else 0)) else (if i.val < 4 then 62187940 else (if i.val < 5 then 0 else 9292746))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976809 else 0)) else (if i.val < 10 then 7391773 else (if i.val < 11 then 0 else 112649)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27703 else 0)) else (if i.val < 16 then 1729022 else (if i.val < 17 then 0 else 1539))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 234 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82114 else 0)) else (if i.val < 28 then 415451 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27348)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow205_checked : e2RoundedMul e2GridScale 47 e2LocalRow205 e2MarkRow204 = e2MarkRow205 := by decide +kernel

private theorem e2MarkRow205_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix205 = e2MarkRow205 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1259 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix204) = _
  rw [e2MarkRow204_exact, e2LocalRow205_checked, e2MarkRow205_checked]

private def e2PrimePrefix206 : List ℕ := 1277 :: e2PrimePrefix205

private def e2LocalRow206 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435291 else 0)) else (if i.val < 4 then 164 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow206_checked : e2LocalRoundedPrime e2GridScale 47 1277 3 = e2LocalRow206 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow206 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184650212 else 0)) else (if i.val < 4 then 62188014 else (if i.val < 5 then 0 else 9292740))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976807 else 0)) else (if i.val < 10 then 7391806 else (if i.val < 11 then 0 else 112648)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27702 else 0)) else (if i.val < 16 then 1729026 else (if i.val < 17 then 0 else 1538))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 233 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82113 else 0)) else (if i.val < 28 then 415455 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27347)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow206_checked : e2RoundedMul e2GridScale 47 e2LocalRow206 e2MarkRow205 = e2MarkRow206 := by decide +kernel

private theorem e2MarkRow206_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix206 = e2MarkRow206 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1277 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix205) = _
  rw [e2MarkRow205_exact, e2LocalRow206_checked, e2MarkRow206_checked]

private def e2PrimePrefix207 : List ℕ := 1279 :: e2PrimePrefix206

private def e2LocalRow207 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435291 else 0)) else (if i.val < 4 then 163 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow207_checked : e2LocalRoundedPrime e2GridScale 47 1279 3 = e2LocalRow207 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow207 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184650098 else 0)) else (if i.val < 4 then 62188087 else (if i.val < 5 then 0 else 9292734))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976805 else 0)) else (if i.val < 10 then 7391839 else (if i.val < 11 then 0 else 112647)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27701 else 0)) else (if i.val < 16 then 1729030 else (if i.val < 17 then 0 else 1537))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 232 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82112 else 0)) else (if i.val < 28 then 415459 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27346)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow207_checked : e2RoundedMul e2GridScale 47 e2LocalRow207 e2MarkRow206 = e2MarkRow207 := by decide +kernel

private theorem e2MarkRow207_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix207 = e2MarkRow207 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1279 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix206) = _
  rw [e2MarkRow206_exact, e2LocalRow207_checked, e2MarkRow207_checked]

private def e2PrimePrefix208 : List ℕ := 1283 :: e2PrimePrefix207

private def e2LocalRow208 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435292 else 0)) else (if i.val < 4 then 162 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow208_checked : e2LocalRoundedPrime e2GridScale 47 1283 3 = e2LocalRow208 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow208 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184649985 else 0)) else (if i.val < 4 then 62188160 else (if i.val < 5 then 0 else 9292728))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976803 else 0)) else (if i.val < 10 then 7391872 else (if i.val < 11 then 0 else 112646)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27700 else 0)) else (if i.val < 16 then 1729034 else (if i.val < 17 then 0 else 1536))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 231 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82111 else 0)) else (if i.val < 28 then 415463 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27345)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow208_checked : e2RoundedMul e2GridScale 47 e2LocalRow208 e2MarkRow207 = e2MarkRow208 := by decide +kernel

private theorem e2MarkRow208_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix208 = e2MarkRow208 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1283 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix207) = _
  rw [e2MarkRow207_exact, e2LocalRow208_checked, e2MarkRow208_checked]

private def e2PrimePrefix209 : List ℕ := 1289 :: e2PrimePrefix208

private def e2LocalRow209 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435294 else 0)) else (if i.val < 4 then 161 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow209_checked : e2LocalRoundedPrime e2GridScale 47 1289 3 = e2LocalRow209 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow209 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184649873 else 0)) else (if i.val < 4 then 62188233 else (if i.val < 5 then 0 else 9292722))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976801 else 0)) else (if i.val < 10 then 7391904 else (if i.val < 11 then 0 else 112645)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27699 else 0)) else (if i.val < 16 then 1729038 else (if i.val < 17 then 0 else 1535))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 230 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82110 else 0)) else (if i.val < 28 then 415467 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27344)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow209_checked : e2RoundedMul e2GridScale 47 e2LocalRow209 e2MarkRow208 = e2MarkRow209 := by decide +kernel

private theorem e2MarkRow209_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix209 = e2MarkRow209 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1289 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix208) = _
  rw [e2MarkRow208_exact, e2LocalRow209_checked, e2MarkRow209_checked]

private def e2PrimePrefix210 : List ℕ := 1291 :: e2PrimePrefix209

private def e2LocalRow210 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435294 else 0)) else (if i.val < 4 then 160 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow210_checked : e2LocalRoundedPrime e2GridScale 47 1291 3 = e2LocalRow210 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow210 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184649761 else 0)) else (if i.val < 4 then 62188305 else (if i.val < 5 then 0 else 9292716))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976799 else 0)) else (if i.val < 10 then 7391936 else (if i.val < 11 then 0 else 112644)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27698 else 0)) else (if i.val < 16 then 1729042 else (if i.val < 17 then 0 else 1534))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 229 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82109 else 0)) else (if i.val < 28 then 415471 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27343)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow210_checked : e2RoundedMul e2GridScale 47 e2LocalRow210 e2MarkRow209 = e2MarkRow210 := by decide +kernel

private theorem e2MarkRow210_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix210 = e2MarkRow210 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1291 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix209) = _
  rw [e2MarkRow209_exact, e2LocalRow210_checked, e2MarkRow210_checked]

private def e2PrimePrefix211 : List ℕ := 1297 :: e2PrimePrefix210

private def e2LocalRow211 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435295 else 0)) else (if i.val < 4 then 159 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow211_checked : e2LocalRoundedPrime e2GridScale 47 1297 3 = e2LocalRow211 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow211 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184649650 else 0)) else (if i.val < 4 then 62188377 else (if i.val < 5 then 0 else 9292710))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976797 else 0)) else (if i.val < 10 then 7391968 else (if i.val < 11 then 0 else 112643)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27697 else 0)) else (if i.val < 16 then 1729046 else (if i.val < 17 then 0 else 1533))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 228 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82108 else 0)) else (if i.val < 28 then 415475 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27342)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow211_checked : e2RoundedMul e2GridScale 47 e2LocalRow211 e2MarkRow210 = e2MarkRow211 := by decide +kernel

private theorem e2MarkRow211_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix211 = e2MarkRow211 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1297 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix210) = _
  rw [e2MarkRow210_exact, e2LocalRow211_checked, e2MarkRow211_checked]

private def e2PrimePrefix212 : List ℕ := 1301 :: e2PrimePrefix211

private def e2LocalRow212 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435296 else 0)) else (if i.val < 4 then 158 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow212_checked : e2LocalRoundedPrime e2GridScale 47 1301 3 = e2LocalRow212 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow212 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184649539 else 0)) else (if i.val < 4 then 62188448 else (if i.val < 5 then 0 else 9292704))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976795 else 0)) else (if i.val < 10 then 7392000 else (if i.val < 11 then 0 else 112642)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27696 else 0)) else (if i.val < 16 then 1729050 else (if i.val < 17 then 0 else 1532))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 227 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82107 else 0)) else (if i.val < 28 then 415479 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27341)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow212_checked : e2RoundedMul e2GridScale 47 e2LocalRow212 e2MarkRow211 = e2MarkRow212 := by decide +kernel

private theorem e2MarkRow212_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix212 = e2MarkRow212 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1301 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix211) = _
  rw [e2MarkRow211_exact, e2LocalRow212_checked, e2MarkRow212_checked]

private def e2PrimePrefix213 : List ℕ := 1303 :: e2PrimePrefix212

private def e2LocalRow213 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435297 else 0)) else (if i.val < 4 then 157 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow213_checked : e2LocalRoundedPrime e2GridScale 47 1303 3 = e2LocalRow213 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow213 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184649429 else 0)) else (if i.val < 4 then 62188519 else (if i.val < 5 then 0 else 9292698))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976793 else 0)) else (if i.val < 10 then 7392031 else (if i.val < 11 then 0 else 112641)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27695 else 0)) else (if i.val < 16 then 1729054 else (if i.val < 17 then 0 else 1531))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 226 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82106 else 0)) else (if i.val < 28 then 415483 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27340)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow213_checked : e2RoundedMul e2GridScale 47 e2LocalRow213 e2MarkRow212 = e2MarkRow213 := by decide +kernel

private theorem e2MarkRow213_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix213 = e2MarkRow213 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1303 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix212) = _
  rw [e2MarkRow212_exact, e2LocalRow213_checked, e2MarkRow213_checked]

private def e2PrimePrefix214 : List ℕ := 1307 :: e2PrimePrefix213

private def e2LocalRow214 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435298 else 0)) else (if i.val < 4 then 157 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow214_checked : e2LocalRoundedPrime e2GridScale 47 1307 3 = e2LocalRow214 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow214 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184649320 else 0)) else (if i.val < 4 then 62188590 else (if i.val < 5 then 0 else 9292692))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976791 else 0)) else (if i.val < 10 then 7392063 else (if i.val < 11 then 0 else 112640)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27694 else 0)) else (if i.val < 16 then 1729058 else (if i.val < 17 then 0 else 1530))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 225 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82105 else 0)) else (if i.val < 28 then 415487 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27339)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow214_checked : e2RoundedMul e2GridScale 47 e2LocalRow214 e2MarkRow213 = e2MarkRow214 := by decide +kernel

private theorem e2MarkRow214_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix214 = e2MarkRow214 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1307 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix213) = _
  rw [e2MarkRow213_exact, e2LocalRow214_checked, e2MarkRow214_checked]

private def e2PrimePrefix215 : List ℕ := 1319 :: e2PrimePrefix214

private def e2LocalRow215 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435301 else 0)) else (if i.val < 4 then 154 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow215_checked : e2LocalRoundedPrime e2GridScale 47 1319 3 = e2LocalRow215 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow215 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184649213 else 0)) else (if i.val < 4 then 62188660 else (if i.val < 5 then 0 else 9292686))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976789 else 0)) else (if i.val < 10 then 7392094 else (if i.val < 11 then 0 else 112639)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27693 else 0)) else (if i.val < 16 then 1729062 else (if i.val < 17 then 0 else 1529))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 224 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82104 else 0)) else (if i.val < 28 then 415491 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27338)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow215_checked : e2RoundedMul e2GridScale 47 e2LocalRow215 e2MarkRow214 = e2MarkRow215 := by decide +kernel

private theorem e2MarkRow215_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix215 = e2MarkRow215 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1319 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix214) = _
  rw [e2MarkRow214_exact, e2LocalRow215_checked, e2MarkRow215_checked]

private def e2PrimePrefix216 : List ℕ := 1321 :: e2PrimePrefix215

private def e2LocalRow216 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435301 else 0)) else (if i.val < 4 then 153 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow216_checked : e2LocalRoundedPrime e2GridScale 47 1321 3 = e2LocalRow216 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow216 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184649106 else 0)) else (if i.val < 4 then 62188729 else (if i.val < 5 then 0 else 9292680))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976787 else 0)) else (if i.val < 10 then 7392125 else (if i.val < 11 then 0 else 112638)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27692 else 0)) else (if i.val < 16 then 1729066 else (if i.val < 17 then 0 else 1528))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 223 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82103 else 0)) else (if i.val < 28 then 415494 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27337)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow216_checked : e2RoundedMul e2GridScale 47 e2LocalRow216 e2MarkRow215 = e2MarkRow216 := by decide +kernel

private theorem e2MarkRow216_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix216 = e2MarkRow216 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1321 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix215) = _
  rw [e2MarkRow215_exact, e2LocalRow216_checked, e2MarkRow216_checked]

private def e2PrimePrefix217 : List ℕ := 1327 :: e2PrimePrefix216

private def e2LocalRow217 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435303 else 0)) else (if i.val < 4 then 152 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow217_checked : e2LocalRoundedPrime e2GridScale 47 1327 3 = e2LocalRow217 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow217 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184649000 else 0)) else (if i.val < 4 then 62188798 else (if i.val < 5 then 0 else 9292674))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976785 else 0)) else (if i.val < 10 then 7392156 else (if i.val < 11 then 0 else 112637)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27691 else 0)) else (if i.val < 16 then 1729070 else (if i.val < 17 then 0 else 1527))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 222 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82102 else 0)) else (if i.val < 28 then 415497 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27336)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow217_checked : e2RoundedMul e2GridScale 47 e2LocalRow217 e2MarkRow216 = e2MarkRow217 := by decide +kernel

private theorem e2MarkRow217_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix217 = e2MarkRow217 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1327 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix216) = _
  rw [e2MarkRow216_exact, e2LocalRow217_checked, e2MarkRow217_checked]

private def e2PrimePrefix218 : List ℕ := 1361 :: e2PrimePrefix217

private def e2LocalRow218 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435311 else 0)) else (if i.val < 4 then 144 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow218_checked : e2LocalRoundedPrime e2GridScale 47 1361 3 = e2LocalRow218 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow218 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184648900 else 0)) else (if i.val < 4 then 62188863 else (if i.val < 5 then 0 else 9292668))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976783 else 0)) else (if i.val < 10 then 7392185 else (if i.val < 11 then 0 else 112636)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27690 else 0)) else (if i.val < 16 then 1729074 else (if i.val < 17 then 0 else 1526))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 221 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82101 else 0)) else (if i.val < 28 then 415500 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27335)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow218_checked : e2RoundedMul e2GridScale 47 e2LocalRow218 e2MarkRow217 = e2MarkRow218 := by decide +kernel

private theorem e2MarkRow218_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix218 = e2MarkRow218 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1361 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix217) = _
  rw [e2MarkRow217_exact, e2LocalRow218_checked, e2MarkRow218_checked]

private def e2PrimePrefix219 : List ℕ := 1367 :: e2PrimePrefix218

private def e2LocalRow219 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435311 else 0)) else (if i.val < 4 then 143 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow219_checked : e2LocalRoundedPrime e2GridScale 47 1367 3 = e2LocalRow219 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow219 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184648800 else 0)) else (if i.val < 4 then 62188927 else (if i.val < 5 then 0 else 9292662))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976781 else 0)) else (if i.val < 10 then 7392214 else (if i.val < 11 then 0 else 112635)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27689 else 0)) else (if i.val < 16 then 1729078 else (if i.val < 17 then 0 else 1525))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 220 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82100 else 0)) else (if i.val < 28 then 415503 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27334)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow219_checked : e2RoundedMul e2GridScale 47 e2LocalRow219 e2MarkRow218 = e2MarkRow219 := by decide +kernel

private theorem e2MarkRow219_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix219 = e2MarkRow219 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1367 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix218) = _
  rw [e2MarkRow218_exact, e2LocalRow219_checked, e2MarkRow219_checked]

private def e2PrimePrefix220 : List ℕ := 1373 :: e2PrimePrefix219

private def e2LocalRow220 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435312 else 0)) else (if i.val < 4 then 142 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow220_checked : e2LocalRoundedPrime e2GridScale 47 1373 3 = e2LocalRow220 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow220 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184648700 else 0)) else (if i.val < 4 then 62188991 else (if i.val < 5 then 0 else 9292657))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976779 else 0)) else (if i.val < 10 then 7392242 else (if i.val < 11 then 0 else 112634)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27688 else 0)) else (if i.val < 16 then 1729081 else (if i.val < 17 then 0 else 1524))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 219 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82099 else 0)) else (if i.val < 28 then 415506 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27333)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow220_checked : e2RoundedMul e2GridScale 47 e2LocalRow220 e2MarkRow219 = e2MarkRow220 := by decide +kernel

private theorem e2MarkRow220_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix220 = e2MarkRow220 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1373 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix219) = _
  rw [e2MarkRow219_exact, e2LocalRow220_checked, e2MarkRow220_checked]

private def e2PrimePrefix221 : List ℕ := 1381 :: e2PrimePrefix220

private def e2LocalRow221 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435314 else 0)) else (if i.val < 4 then 140 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow221_checked : e2LocalRoundedPrime e2GridScale 47 1381 3 = e2LocalRow221 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow221 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184648602 else 0)) else (if i.val < 4 then 62189054 else (if i.val < 5 then 0 else 9292652))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976777 else 0)) else (if i.val < 10 then 7392270 else (if i.val < 11 then 0 else 112633)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27687 else 0)) else (if i.val < 16 then 1729084 else (if i.val < 17 then 0 else 1523))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 218 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82098 else 0)) else (if i.val < 28 then 415509 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27332)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow221_checked : e2RoundedMul e2GridScale 47 e2LocalRow221 e2MarkRow220 = e2MarkRow221 := by decide +kernel

private theorem e2MarkRow221_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix221 = e2MarkRow221 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1381 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix220) = _
  rw [e2MarkRow220_exact, e2LocalRow221_checked, e2MarkRow221_checked]

private def e2PrimePrefix222 : List ℕ := 1399 :: e2PrimePrefix221

private def e2LocalRow222 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435318 else 0)) else (if i.val < 4 then 137 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow222_checked : e2LocalRoundedPrime e2GridScale 47 1399 3 = e2LocalRow222 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow222 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184648507 else 0)) else (if i.val < 4 then 62189116 else (if i.val < 5 then 0 else 9292647))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976775 else 0)) else (if i.val < 10 then 7392297 else (if i.val < 11 then 0 else 112632)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27686 else 0)) else (if i.val < 16 then 1729087 else (if i.val < 17 then 0 else 1522))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 217 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82097 else 0)) else (if i.val < 28 then 415512 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27331)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow222_checked : e2RoundedMul e2GridScale 47 e2LocalRow222 e2MarkRow221 = e2MarkRow222 := by decide +kernel

private theorem e2MarkRow222_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix222 = e2MarkRow222 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1399 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix221) = _
  rw [e2MarkRow221_exact, e2LocalRow222_checked, e2MarkRow222_checked]

private def e2PrimePrefix223 : List ℕ := 1409 :: e2PrimePrefix222

private def e2LocalRow223 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435320 else 0)) else (if i.val < 4 then 135 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow223_checked : e2LocalRoundedPrime e2GridScale 47 1409 3 = e2LocalRow223 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow223 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184648413 else 0)) else (if i.val < 4 then 62189177 else (if i.val < 5 then 0 else 9292642))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976773 else 0)) else (if i.val < 10 then 7392324 else (if i.val < 11 then 0 else 112631)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27685 else 0)) else (if i.val < 16 then 1729090 else (if i.val < 17 then 0 else 1521))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 216 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82096 else 0)) else (if i.val < 28 then 415515 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27330)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow223_checked : e2RoundedMul e2GridScale 47 e2LocalRow223 e2MarkRow222 = e2MarkRow223 := by decide +kernel

private theorem e2MarkRow223_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix223 = e2MarkRow223 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1409 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix222) = _
  rw [e2MarkRow222_exact, e2LocalRow223_checked, e2MarkRow223_checked]

private def e2PrimePrefix224 : List ℕ := 1423 :: e2PrimePrefix223

private def e2LocalRow224 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435322 else 0)) else (if i.val < 4 then 132 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow224_checked : e2LocalRoundedPrime e2GridScale 47 1423 3 = e2LocalRow224 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow224 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184648320 else 0)) else (if i.val < 4 then 62189236 else (if i.val < 5 then 0 else 9292637))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976772 else 0)) else (if i.val < 10 then 7392350 else (if i.val < 11 then 0 else 112630)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27684 else 0)) else (if i.val < 16 then 1729093 else (if i.val < 17 then 0 else 1520))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 215 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82095 else 0)) else (if i.val < 28 then 415518 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27329)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow224_checked : e2RoundedMul e2GridScale 47 e2LocalRow224 e2MarkRow223 = e2MarkRow224 := by decide +kernel

private theorem e2MarkRow224_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix224 = e2MarkRow224 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1423 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix223) = _
  rw [e2MarkRow223_exact, e2LocalRow224_checked, e2MarkRow224_checked]

private def e2PrimePrefix225 : List ℕ := 1427 :: e2PrimePrefix224

private def e2LocalRow225 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435323 else 0)) else (if i.val < 4 then 131 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow225_checked : e2LocalRoundedPrime e2GridScale 47 1427 3 = e2LocalRow225 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow225 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184648228 else 0)) else (if i.val < 4 then 62189295 else (if i.val < 5 then 0 else 9292632))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976771 else 0)) else (if i.val < 10 then 7392376 else (if i.val < 11 then 0 else 112629)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27683 else 0)) else (if i.val < 16 then 1729096 else (if i.val < 17 then 0 else 1519))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 214 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82094 else 0)) else (if i.val < 28 then 415521 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27328)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow225_checked : e2RoundedMul e2GridScale 47 e2LocalRow225 e2MarkRow224 = e2MarkRow225 := by decide +kernel

private theorem e2MarkRow225_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix225 = e2MarkRow225 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1427 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix224) = _
  rw [e2MarkRow224_exact, e2LocalRow225_checked, e2MarkRow225_checked]

private def e2PrimePrefix226 : List ℕ := 1429 :: e2PrimePrefix225

private def e2LocalRow226 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435324 else 0)) else (if i.val < 4 then 131 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow226_checked : e2LocalRoundedPrime e2GridScale 47 1429 3 = e2LocalRow226 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow226 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184648137 else 0)) else (if i.val < 4 then 62189354 else (if i.val < 5 then 0 else 9292627))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976770 else 0)) else (if i.val < 10 then 7392402 else (if i.val < 11 then 0 else 112628)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27682 else 0)) else (if i.val < 16 then 1729099 else (if i.val < 17 then 0 else 1518))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 213 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82093 else 0)) else (if i.val < 28 then 415524 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27327)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow226_checked : e2RoundedMul e2GridScale 47 e2LocalRow226 e2MarkRow225 = e2MarkRow226 := by decide +kernel

private theorem e2MarkRow226_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix226 = e2MarkRow226 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1429 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix225) = _
  rw [e2MarkRow225_exact, e2LocalRow226_checked, e2MarkRow226_checked]

private def e2PrimePrefix227 : List ℕ := 1433 :: e2PrimePrefix226

private def e2LocalRow227 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435324 else 0)) else (if i.val < 4 then 130 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow227_checked : e2LocalRoundedPrime e2GridScale 47 1433 3 = e2LocalRow227 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow227 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184648046 else 0)) else (if i.val < 4 then 62189412 else (if i.val < 5 then 0 else 9292622))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976769 else 0)) else (if i.val < 10 then 7392428 else (if i.val < 11 then 0 else 112627)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27681 else 0)) else (if i.val < 16 then 1729102 else (if i.val < 17 then 0 else 1517))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 212 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82092 else 0)) else (if i.val < 28 then 415527 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27326)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow227_checked : e2RoundedMul e2GridScale 47 e2LocalRow227 e2MarkRow226 = e2MarkRow227 := by decide +kernel

private theorem e2MarkRow227_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix227 = e2MarkRow227 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1433 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix226) = _
  rw [e2MarkRow226_exact, e2LocalRow227_checked, e2MarkRow227_checked]

private def e2PrimePrefix228 : List ℕ := 1439 :: e2PrimePrefix227

private def e2LocalRow228 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435325 else 0)) else (if i.val < 4 then 129 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow228_checked : e2LocalRoundedPrime e2GridScale 47 1439 3 = e2LocalRow228 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow228 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184647955 else 0)) else (if i.val < 4 then 62189470 else (if i.val < 5 then 0 else 9292617))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976768 else 0)) else (if i.val < 10 then 7392454 else (if i.val < 11 then 0 else 112626)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27680 else 0)) else (if i.val < 16 then 1729105 else (if i.val < 17 then 0 else 1516))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 211 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82091 else 0)) else (if i.val < 28 then 415530 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27325)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow228_checked : e2RoundedMul e2GridScale 47 e2LocalRow228 e2MarkRow227 = e2MarkRow228 := by decide +kernel

private theorem e2MarkRow228_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix228 = e2MarkRow228 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1439 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix227) = _
  rw [e2MarkRow227_exact, e2LocalRow228_checked, e2MarkRow228_checked]

private def e2PrimePrefix229 : List ℕ := 1447 :: e2PrimePrefix228

private def e2LocalRow229 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435327 else 0)) else (if i.val < 4 then 128 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow229_checked : e2LocalRoundedPrime e2GridScale 47 1447 3 = e2LocalRow229 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow229 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184647866 else 0)) else (if i.val < 4 then 62189528 else (if i.val < 5 then 0 else 9292612))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976767 else 0)) else (if i.val < 10 then 7392480 else (if i.val < 11 then 0 else 112625)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27679 else 0)) else (if i.val < 16 then 1729108 else (if i.val < 17 then 0 else 1515))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 210 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82090 else 0)) else (if i.val < 28 then 415533 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27324)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow229_checked : e2RoundedMul e2GridScale 47 e2LocalRow229 e2MarkRow228 = e2MarkRow229 := by decide +kernel

private theorem e2MarkRow229_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix229 = e2MarkRow229 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1447 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix228) = _
  rw [e2MarkRow228_exact, e2LocalRow229_checked, e2MarkRow229_checked]

private def e2PrimePrefix230 : List ℕ := 1451 :: e2PrimePrefix229

private def e2LocalRow230 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435327 else 0)) else (if i.val < 4 then 127 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow230_checked : e2LocalRoundedPrime e2GridScale 47 1451 3 = e2LocalRow230 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow230 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184647777 else 0)) else (if i.val < 4 then 62189585 else (if i.val < 5 then 0 else 9292607))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976766 else 0)) else (if i.val < 10 then 7392505 else (if i.val < 11 then 0 else 112624)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27678 else 0)) else (if i.val < 16 then 1729111 else (if i.val < 17 then 0 else 1514))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 209 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82089 else 0)) else (if i.val < 28 then 415536 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27323)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow230_checked : e2RoundedMul e2GridScale 47 e2LocalRow230 e2MarkRow229 = e2MarkRow230 := by decide +kernel

private theorem e2MarkRow230_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix230 = e2MarkRow230 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1451 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix229) = _
  rw [e2MarkRow229_exact, e2LocalRow230_checked, e2MarkRow230_checked]

private def e2PrimePrefix231 : List ℕ := 1453 :: e2PrimePrefix230

private def e2LocalRow231 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435328 else 0)) else (if i.val < 4 then 127 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow231_checked : e2LocalRoundedPrime e2GridScale 47 1453 3 = e2LocalRow231 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow231 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184647688 else 0)) else (if i.val < 4 then 62189642 else (if i.val < 5 then 0 else 9292602))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976765 else 0)) else (if i.val < 10 then 7392530 else (if i.val < 11 then 0 else 112623)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27677 else 0)) else (if i.val < 16 then 1729114 else (if i.val < 17 then 0 else 1513))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 208 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82088 else 0)) else (if i.val < 28 then 415539 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27322)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow231_checked : e2RoundedMul e2GridScale 47 e2LocalRow231 e2MarkRow230 = e2MarkRow231 := by decide +kernel

private theorem e2MarkRow231_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix231 = e2MarkRow231 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1453 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix230) = _
  rw [e2MarkRow230_exact, e2LocalRow231_checked, e2MarkRow231_checked]

private def e2PrimePrefix232 : List ℕ := 1459 :: e2PrimePrefix231

private def e2LocalRow232 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435329 else 0)) else (if i.val < 4 then 126 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow232_checked : e2LocalRoundedPrime e2GridScale 47 1459 3 = e2LocalRow232 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow232 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184647600 else 0)) else (if i.val < 4 then 62189699 else (if i.val < 5 then 0 else 9292597))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976764 else 0)) else (if i.val < 10 then 7392555 else (if i.val < 11 then 0 else 112622)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27676 else 0)) else (if i.val < 16 then 1729117 else (if i.val < 17 then 0 else 1512))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 207 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82087 else 0)) else (if i.val < 28 then 415542 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27321)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow232_checked : e2RoundedMul e2GridScale 47 e2LocalRow232 e2MarkRow231 = e2MarkRow232 := by decide +kernel

private theorem e2MarkRow232_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix232 = e2MarkRow232 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1459 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix231) = _
  rw [e2MarkRow231_exact, e2LocalRow232_checked, e2MarkRow232_checked]

private def e2PrimePrefix233 : List ℕ := 1471 :: e2PrimePrefix232

private def e2LocalRow233 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435330 else 0)) else (if i.val < 4 then 123 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow233_checked : e2LocalRoundedPrime e2GridScale 47 1471 3 = e2LocalRow233 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow233 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184647513 else 0)) else (if i.val < 4 then 62189754 else (if i.val < 5 then 0 else 9292592))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976763 else 0)) else (if i.val < 10 then 7392580 else (if i.val < 11 then 0 else 112621)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27675 else 0)) else (if i.val < 16 then 1729120 else (if i.val < 17 then 0 else 1511))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 206 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82086 else 0)) else (if i.val < 28 then 415545 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27320)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow233_checked : e2RoundedMul e2GridScale 47 e2LocalRow233 e2MarkRow232 = e2MarkRow233 := by decide +kernel

private theorem e2MarkRow233_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix233 = e2MarkRow233 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1471 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix232) = _
  rw [e2MarkRow232_exact, e2LocalRow233_checked, e2MarkRow233_checked]

private def e2PrimePrefix234 : List ℕ := 1481 :: e2PrimePrefix233

private def e2LocalRow234 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435333 else 0)) else (if i.val < 4 then 122 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow234_checked : e2LocalRoundedPrime e2GridScale 47 1481 3 = e2LocalRow234 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow234 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184647428 else 0)) else (if i.val < 4 then 62189809 else (if i.val < 5 then 0 else 9292587))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976762 else 0)) else (if i.val < 10 then 7392604 else (if i.val < 11 then 0 else 112620)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27674 else 0)) else (if i.val < 16 then 1729123 else (if i.val < 17 then 0 else 1510))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 205 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82085 else 0)) else (if i.val < 28 then 415548 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27319)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow234_checked : e2RoundedMul e2GridScale 47 e2LocalRow234 e2MarkRow233 = e2MarkRow234 := by decide +kernel

private theorem e2MarkRow234_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix234 = e2MarkRow234 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1481 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix233) = _
  rw [e2MarkRow233_exact, e2LocalRow234_checked, e2MarkRow234_checked]

private def e2PrimePrefix235 : List ℕ := 1483 :: e2PrimePrefix234

private def e2LocalRow235 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435333 else 0)) else (if i.val < 4 then 121 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow235_checked : e2LocalRoundedPrime e2GridScale 47 1483 3 = e2LocalRow235 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow235 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184647343 else 0)) else (if i.val < 4 then 62189863 else (if i.val < 5 then 0 else 9292582))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976761 else 0)) else (if i.val < 10 then 7392628 else (if i.val < 11 then 0 else 112619)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27673 else 0)) else (if i.val < 16 then 1729126 else (if i.val < 17 then 0 else 1509))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 204 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82084 else 0)) else (if i.val < 28 then 415551 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27318)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow235_checked : e2RoundedMul e2GridScale 47 e2LocalRow235 e2MarkRow234 = e2MarkRow235 := by decide +kernel

private theorem e2MarkRow235_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix235 = e2MarkRow235 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1483 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix234) = _
  rw [e2MarkRow234_exact, e2LocalRow235_checked, e2MarkRow235_checked]

private def e2PrimePrefix236 : List ℕ := 1487 :: e2PrimePrefix235

private def e2LocalRow236 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435334 else 0)) else (if i.val < 4 then 121 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow236_checked : e2LocalRoundedPrime e2GridScale 47 1487 3 = e2LocalRow236 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow236 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184647259 else 0)) else (if i.val < 4 then 62189917 else (if i.val < 5 then 0 else 9292577))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976760 else 0)) else (if i.val < 10 then 7392652 else (if i.val < 11 then 0 else 112618)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27672 else 0)) else (if i.val < 16 then 1729129 else (if i.val < 17 then 0 else 1508))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 203 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82083 else 0)) else (if i.val < 28 then 415554 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27317)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow236_checked : e2RoundedMul e2GridScale 47 e2LocalRow236 e2MarkRow235 = e2MarkRow236 := by decide +kernel

private theorem e2MarkRow236_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix236 = e2MarkRow236 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1487 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix235) = _
  rw [e2MarkRow235_exact, e2LocalRow236_checked, e2MarkRow236_checked]

private def e2PrimePrefix237 : List ℕ := 1489 :: e2PrimePrefix236

private def e2LocalRow237 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435333 else 0)) else (if i.val < 4 then 120 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow237_checked : e2LocalRoundedPrime e2GridScale 47 1489 3 = e2LocalRow237 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow237 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184647174 else 0)) else (if i.val < 4 then 62189971 else (if i.val < 5 then 0 else 9292572))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976759 else 0)) else (if i.val < 10 then 7392676 else (if i.val < 11 then 0 else 112617)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27671 else 0)) else (if i.val < 16 then 1729132 else (if i.val < 17 then 0 else 1507))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 202 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82082 else 0)) else (if i.val < 28 then 415557 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27316)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow237_checked : e2RoundedMul e2GridScale 47 e2LocalRow237 e2MarkRow236 = e2MarkRow237 := by decide +kernel

private theorem e2MarkRow237_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix237 = e2MarkRow237 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1489 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix236) = _
  rw [e2MarkRow236_exact, e2LocalRow237_checked, e2MarkRow237_checked]

private def e2PrimePrefix238 : List ℕ := 1493 :: e2PrimePrefix237

private def e2LocalRow238 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435334 else 0)) else (if i.val < 4 then 120 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow238_checked : e2LocalRoundedPrime e2GridScale 47 1493 3 = e2LocalRow238 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow238 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184647090 else 0)) else (if i.val < 4 then 62190025 else (if i.val < 5 then 0 else 9292567))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976758 else 0)) else (if i.val < 10 then 7392700 else (if i.val < 11 then 0 else 112616)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27670 else 0)) else (if i.val < 16 then 1729135 else (if i.val < 17 then 0 else 1506))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 201 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82081 else 0)) else (if i.val < 28 then 415560 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27315)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow238_checked : e2RoundedMul e2GridScale 47 e2LocalRow238 e2MarkRow237 = e2MarkRow238 := by decide +kernel

private theorem e2MarkRow238_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix238 = e2MarkRow238 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1493 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix237) = _
  rw [e2MarkRow237_exact, e2LocalRow238_checked, e2MarkRow238_checked]

private def e2PrimePrefix239 : List ℕ := 1499 :: e2PrimePrefix238

private def e2LocalRow239 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435335 else 0)) else (if i.val < 4 then 119 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow239_checked : e2LocalRoundedPrime e2GridScale 47 1499 3 = e2LocalRow239 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow239 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184647006 else 0)) else (if i.val < 4 then 62190078 else (if i.val < 5 then 0 else 9292562))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976757 else 0)) else (if i.val < 10 then 7392724 else (if i.val < 11 then 0 else 112615)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27669 else 0)) else (if i.val < 16 then 1729138 else (if i.val < 17 then 0 else 1505))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 200 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82080 else 0)) else (if i.val < 28 then 415563 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27314)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow239_checked : e2RoundedMul e2GridScale 47 e2LocalRow239 e2MarkRow238 = e2MarkRow239 := by decide +kernel

private theorem e2MarkRow239_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix239 = e2MarkRow239 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1499 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix238) = _
  rw [e2MarkRow238_exact, e2LocalRow239_checked, e2MarkRow239_checked]

private def e2PrimePrefix240 : List ℕ := 1511 :: e2PrimePrefix239

private def e2LocalRow240 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435337 else 0)) else (if i.val < 4 then 117 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow240_checked : e2LocalRoundedPrime e2GridScale 47 1511 3 = e2LocalRow240 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow240 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184646924 else 0)) else (if i.val < 4 then 62190130 else (if i.val < 5 then 0 else 9292557))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976756 else 0)) else (if i.val < 10 then 7392747 else (if i.val < 11 then 0 else 112614)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27668 else 0)) else (if i.val < 16 then 1729141 else (if i.val < 17 then 0 else 1504))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 199 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82079 else 0)) else (if i.val < 28 then 415566 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27313)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow240_checked : e2RoundedMul e2GridScale 47 e2LocalRow240 e2MarkRow239 = e2MarkRow240 := by decide +kernel

private theorem e2MarkRow240_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix240 = e2MarkRow240 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1511 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix239) = _
  rw [e2MarkRow239_exact, e2LocalRow240_checked, e2MarkRow240_checked]

private def e2PrimePrefix241 : List ℕ := 1523 :: e2PrimePrefix240

private def e2LocalRow241 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435339 else 0)) else (if i.val < 4 then 115 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow241_checked : e2LocalRoundedPrime e2GridScale 47 1523 3 = e2LocalRow241 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow241 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184646843 else 0)) else (if i.val < 4 then 62190181 else (if i.val < 5 then 0 else 9292552))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976755 else 0)) else (if i.val < 10 then 7392770 else (if i.val < 11 then 0 else 112613)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27667 else 0)) else (if i.val < 16 then 1729144 else (if i.val < 17 then 0 else 1503))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 198 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82078 else 0)) else (if i.val < 28 then 415568 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27312)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow241_checked : e2RoundedMul e2GridScale 47 e2LocalRow241 e2MarkRow240 = e2MarkRow241 := by decide +kernel

private theorem e2MarkRow241_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix241 = e2MarkRow241 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1523 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix240) = _
  rw [e2MarkRow240_exact, e2LocalRow241_checked, e2MarkRow241_checked]

private def e2PrimePrefix242 : List ℕ := 1531 :: e2PrimePrefix241

private def e2LocalRow242 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435340 else 0)) else (if i.val < 4 then 114 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow242_checked : e2LocalRoundedPrime e2GridScale 47 1531 3 = e2LocalRow242 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow242 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184646763 else 0)) else (if i.val < 4 then 62190232 else (if i.val < 5 then 0 else 9292547))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976754 else 0)) else (if i.val < 10 then 7392793 else (if i.val < 11 then 0 else 112612)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27666 else 0)) else (if i.val < 16 then 1729147 else (if i.val < 17 then 0 else 1502))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 197 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82077 else 0)) else (if i.val < 28 then 415570 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27311)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow242_checked : e2RoundedMul e2GridScale 47 e2LocalRow242 e2MarkRow241 = e2MarkRow242 := by decide +kernel

private theorem e2MarkRow242_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix242 = e2MarkRow242 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1531 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix241) = _
  rw [e2MarkRow241_exact, e2LocalRow242_checked, e2MarkRow242_checked]

private def e2PrimePrefix243 : List ℕ := 1543 :: e2PrimePrefix242

private def e2LocalRow243 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435343 else 0)) else (if i.val < 4 then 112 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow243_checked : e2LocalRoundedPrime e2GridScale 47 1543 3 = e2LocalRow243 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow243 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184646685 else 0)) else (if i.val < 4 then 62190282 else (if i.val < 5 then 0 else 9292543))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976753 else 0)) else (if i.val < 10 then 7392815 else (if i.val < 11 then 0 else 112611)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27665 else 0)) else (if i.val < 16 then 1729150 else (if i.val < 17 then 0 else 1501))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 196 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82076 else 0)) else (if i.val < 28 then 415572 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27310)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow243_checked : e2RoundedMul e2GridScale 47 e2LocalRow243 e2MarkRow242 = e2MarkRow243 := by decide +kernel

private theorem e2MarkRow243_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix243 = e2MarkRow243 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1543 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix242) = _
  rw [e2MarkRow242_exact, e2LocalRow243_checked, e2MarkRow243_checked]

private def e2PrimePrefix244 : List ℕ := 1549 :: e2PrimePrefix243

private def e2LocalRow244 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435344 else 0)) else (if i.val < 4 then 111 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow244_checked : e2LocalRoundedPrime e2GridScale 47 1549 3 = e2LocalRow244 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow244 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184646607 else 0)) else (if i.val < 4 then 62190332 else (if i.val < 5 then 0 else 9292539))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976752 else 0)) else (if i.val < 10 then 7392837 else (if i.val < 11 then 0 else 112610)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27664 else 0)) else (if i.val < 16 then 1729153 else (if i.val < 17 then 0 else 1500))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 195 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82075 else 0)) else (if i.val < 28 then 415574 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27309)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow244_checked : e2RoundedMul e2GridScale 47 e2LocalRow244 e2MarkRow243 = e2MarkRow244 := by decide +kernel

private theorem e2MarkRow244_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix244 = e2MarkRow244 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1549 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix243) = _
  rw [e2MarkRow243_exact, e2LocalRow244_checked, e2MarkRow244_checked]

private def e2PrimePrefix245 : List ℕ := 1553 :: e2PrimePrefix244

private def e2LocalRow245 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435344 else 0)) else (if i.val < 4 then 111 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow245_checked : e2LocalRoundedPrime e2GridScale 47 1553 3 = e2LocalRow245 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow245 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184646529 else 0)) else (if i.val < 4 then 62190382 else (if i.val < 5 then 0 else 9292535))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976751 else 0)) else (if i.val < 10 then 7392859 else (if i.val < 11 then 0 else 112609)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27663 else 0)) else (if i.val < 16 then 1729156 else (if i.val < 17 then 0 else 1499))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 194 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82074 else 0)) else (if i.val < 28 then 415576 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27308)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow245_checked : e2RoundedMul e2GridScale 47 e2LocalRow245 e2MarkRow244 = e2MarkRow245 := by decide +kernel

private theorem e2MarkRow245_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix245 = e2MarkRow245 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1553 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix244) = _
  rw [e2MarkRow244_exact, e2LocalRow245_checked, e2MarkRow245_checked]

private def e2PrimePrefix246 : List ℕ := 1559 :: e2PrimePrefix245

private def e2LocalRow246 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435344 else 0)) else (if i.val < 4 then 110 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow246_checked : e2LocalRoundedPrime e2GridScale 47 1559 3 = e2LocalRow246 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow246 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184646451 else 0)) else (if i.val < 4 then 62190431 else (if i.val < 5 then 0 else 9292531))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976750 else 0)) else (if i.val < 10 then 7392881 else (if i.val < 11 then 0 else 112608)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27662 else 0)) else (if i.val < 16 then 1729159 else (if i.val < 17 then 0 else 1498))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 193 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82073 else 0)) else (if i.val < 28 then 415578 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27307)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow246_checked : e2RoundedMul e2GridScale 47 e2LocalRow246 e2MarkRow245 = e2MarkRow246 := by decide +kernel

private theorem e2MarkRow246_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix246 = e2MarkRow246 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1559 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix245) = _
  rw [e2MarkRow245_exact, e2LocalRow246_checked, e2MarkRow246_checked]

private def e2PrimePrefix247 : List ℕ := 1567 :: e2PrimePrefix246

private def e2LocalRow247 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435346 else 0)) else (if i.val < 4 then 109 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow247_checked : e2LocalRoundedPrime e2GridScale 47 1567 3 = e2LocalRow247 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow247 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184646375 else 0)) else (if i.val < 4 then 62190480 else (if i.val < 5 then 0 else 9292527))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976749 else 0)) else (if i.val < 10 then 7392903 else (if i.val < 11 then 0 else 112607)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27661 else 0)) else (if i.val < 16 then 1729162 else (if i.val < 17 then 0 else 1497))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 192 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82072 else 0)) else (if i.val < 28 then 415580 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27306)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow247_checked : e2RoundedMul e2GridScale 47 e2LocalRow247 e2MarkRow246 = e2MarkRow247 := by decide +kernel

private theorem e2MarkRow247_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix247 = e2MarkRow247 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1567 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix246) = _
  rw [e2MarkRow246_exact, e2LocalRow247_checked, e2MarkRow247_checked]

private def e2PrimePrefix248 : List ℕ := 1571 :: e2PrimePrefix247

private def e2LocalRow248 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435346 else 0)) else (if i.val < 4 then 108 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow248_checked : e2LocalRoundedPrime e2GridScale 47 1571 3 = e2LocalRow248 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow248 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184646299 else 0)) else (if i.val < 4 then 62190528 else (if i.val < 5 then 0 else 9292523))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976748 else 0)) else (if i.val < 10 then 7392924 else (if i.val < 11 then 0 else 112606)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27660 else 0)) else (if i.val < 16 then 1729165 else (if i.val < 17 then 0 else 1496))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 191 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82071 else 0)) else (if i.val < 28 then 415582 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27305)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow248_checked : e2RoundedMul e2GridScale 47 e2LocalRow248 e2MarkRow247 = e2MarkRow248 := by decide +kernel

private theorem e2MarkRow248_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix248 = e2MarkRow248 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1571 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix247) = _
  rw [e2MarkRow247_exact, e2LocalRow248_checked, e2MarkRow248_checked]

private def e2PrimePrefix249 : List ℕ := 1579 :: e2PrimePrefix248

private def e2LocalRow249 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435347 else 0)) else (if i.val < 4 then 107 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow249_checked : e2LocalRoundedPrime e2GridScale 47 1579 3 = e2LocalRow249 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow249 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184646224 else 0)) else (if i.val < 4 then 62190576 else (if i.val < 5 then 0 else 9292519))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976747 else 0)) else (if i.val < 10 then 7392945 else (if i.val < 11 then 0 else 112605)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27659 else 0)) else (if i.val < 16 then 1729168 else (if i.val < 17 then 0 else 1495))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 190 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82070 else 0)) else (if i.val < 28 then 415584 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27304)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow249_checked : e2RoundedMul e2GridScale 47 e2LocalRow249 e2MarkRow248 = e2MarkRow249 := by decide +kernel

private theorem e2MarkRow249_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix249 = e2MarkRow249 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1579 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix248) = _
  rw [e2MarkRow248_exact, e2LocalRow249_checked, e2MarkRow249_checked]

private def e2PrimePrefix250 : List ℕ := 1583 :: e2PrimePrefix249

private def e2LocalRow250 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435348 else 0)) else (if i.val < 4 then 107 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow250_checked : e2LocalRoundedPrime e2GridScale 47 1583 3 = e2LocalRow250 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow250 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184646149 else 0)) else (if i.val < 4 then 62190624 else (if i.val < 5 then 0 else 9292515))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976746 else 0)) else (if i.val < 10 then 7392966 else (if i.val < 11 then 0 else 112604)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27658 else 0)) else (if i.val < 16 then 1729171 else (if i.val < 17 then 0 else 1494))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 189 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82069 else 0)) else (if i.val < 28 then 415586 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27303)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow250_checked : e2RoundedMul e2GridScale 47 e2LocalRow250 e2MarkRow249 = e2MarkRow250 := by decide +kernel

private theorem e2MarkRow250_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix250 = e2MarkRow250 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1583 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix249) = _
  rw [e2MarkRow249_exact, e2LocalRow250_checked, e2MarkRow250_checked]

#check e2MarkRow250_exact

private def e2PrimePrefix251 : List ℕ := 1597 :: e2PrimePrefix250

private def e2LocalRow251 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435350 else 0)) else (if i.val < 4 then 105 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow251_checked : e2LocalRoundedPrime e2GridScale 47 1597 3 = e2LocalRow251 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow251 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184646076 else 0)) else (if i.val < 4 then 62190671 else (if i.val < 5 then 0 else 9292511))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976745 else 0)) else (if i.val < 10 then 7392987 else (if i.val < 11 then 0 else 112603)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27657 else 0)) else (if i.val < 16 then 1729173 else (if i.val < 17 then 0 else 1493))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 188 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82068 else 0)) else (if i.val < 28 then 415588 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27302)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow251_checked : e2RoundedMul e2GridScale 47 e2LocalRow251 e2MarkRow250 = e2MarkRow251 := by decide +kernel

private theorem e2MarkRow251_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix251 = e2MarkRow251 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1597 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix250) = _
  rw [e2MarkRow250_exact, e2LocalRow251_checked, e2MarkRow251_checked]

private def e2PrimePrefix252 : List ℕ := 1601 :: e2PrimePrefix251

private def e2LocalRow252 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435350 else 0)) else (if i.val < 4 then 104 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow252_checked : e2LocalRoundedPrime e2GridScale 47 1601 3 = e2LocalRow252 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow252 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184646003 else 0)) else (if i.val < 4 then 62190717 else (if i.val < 5 then 0 else 9292507))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976744 else 0)) else (if i.val < 10 then 7393008 else (if i.val < 11 then 0 else 112602)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27656 else 0)) else (if i.val < 16 then 1729175 else (if i.val < 17 then 0 else 1492))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 187 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82067 else 0)) else (if i.val < 28 then 415590 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27301)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow252_checked : e2RoundedMul e2GridScale 47 e2LocalRow252 e2MarkRow251 = e2MarkRow252 := by decide +kernel

private theorem e2MarkRow252_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix252 = e2MarkRow252 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1601 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix251) = _
  rw [e2MarkRow251_exact, e2LocalRow252_checked, e2MarkRow252_checked]

private def e2PrimePrefix253 : List ℕ := 1607 :: e2PrimePrefix252

private def e2LocalRow253 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435351 else 0)) else (if i.val < 4 then 103 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow253_checked : e2LocalRoundedPrime e2GridScale 47 1607 3 = e2LocalRow253 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow253 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645930 else 0)) else (if i.val < 4 then 62190763 else (if i.val < 5 then 0 else 9292503))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976743 else 0)) else (if i.val < 10 then 7393028 else (if i.val < 11 then 0 else 112601)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27655 else 0)) else (if i.val < 16 then 1729177 else (if i.val < 17 then 0 else 1491))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 186 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82066 else 0)) else (if i.val < 28 then 415592 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27300)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow253_checked : e2RoundedMul e2GridScale 47 e2LocalRow253 e2MarkRow252 = e2MarkRow253 := by decide +kernel

private theorem e2MarkRow253_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix253 = e2MarkRow253 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1607 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix252) = _
  rw [e2MarkRow252_exact, e2LocalRow253_checked, e2MarkRow253_checked]

private def e2PrimePrefix254 : List ℕ := 1609 :: e2PrimePrefix253

private def e2LocalRow254 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435352 else 0)) else (if i.val < 4 then 103 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow254_checked : e2LocalRoundedPrime e2GridScale 47 1609 3 = e2LocalRow254 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow254 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645858 else 0)) else (if i.val < 4 then 62190809 else (if i.val < 5 then 0 else 9292499))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976742 else 0)) else (if i.val < 10 then 7393048 else (if i.val < 11 then 0 else 112600)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27654 else 0)) else (if i.val < 16 then 1729179 else (if i.val < 17 then 0 else 1490))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 185 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82065 else 0)) else (if i.val < 28 then 415594 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27299)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow254_checked : e2RoundedMul e2GridScale 47 e2LocalRow254 e2MarkRow253 = e2MarkRow254 := by decide +kernel

private theorem e2MarkRow254_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix254 = e2MarkRow254 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1609 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix253) = _
  rw [e2MarkRow253_exact, e2LocalRow254_checked, e2MarkRow254_checked]

private def e2PrimePrefix255 : List ℕ := 1613 :: e2PrimePrefix254

private def e2LocalRow255 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435352 else 0)) else (if i.val < 4 then 103 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow255_checked : e2LocalRoundedPrime e2GridScale 47 1613 3 = e2LocalRow255 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow255 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645786 else 0)) else (if i.val < 4 then 62190855 else (if i.val < 5 then 0 else 9292495))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976741 else 0)) else (if i.val < 10 then 7393068 else (if i.val < 11 then 0 else 112599)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27653 else 0)) else (if i.val < 16 then 1729181 else (if i.val < 17 then 0 else 1489))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 184 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82064 else 0)) else (if i.val < 28 then 415596 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27298)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow255_checked : e2RoundedMul e2GridScale 47 e2LocalRow255 e2MarkRow254 = e2MarkRow255 := by decide +kernel

private theorem e2MarkRow255_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix255 = e2MarkRow255 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1613 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix254) = _
  rw [e2MarkRow254_exact, e2LocalRow255_checked, e2MarkRow255_checked]

private def e2PrimePrefix256 : List ℕ := 1619 :: e2PrimePrefix255

private def e2LocalRow256 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435352 else 0)) else (if i.val < 4 then 102 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow256_checked : e2LocalRoundedPrime e2GridScale 47 1619 3 = e2LocalRow256 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow256 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645714 else 0)) else (if i.val < 4 then 62190901 else (if i.val < 5 then 0 else 9292491))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976740 else 0)) else (if i.val < 10 then 7393088 else (if i.val < 11 then 0 else 112598)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27652 else 0)) else (if i.val < 16 then 1729183 else (if i.val < 17 then 0 else 1488))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 183 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82063 else 0)) else (if i.val < 28 then 415598 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27297)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow256_checked : e2RoundedMul e2GridScale 47 e2LocalRow256 e2MarkRow255 = e2MarkRow256 := by decide +kernel

private theorem e2MarkRow256_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix256 = e2MarkRow256 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1619 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix255) = _
  rw [e2MarkRow255_exact, e2LocalRow256_checked, e2MarkRow256_checked]

private def e2PrimePrefix257 : List ℕ := 1621 :: e2PrimePrefix256

private def e2LocalRow257 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435353 else 0)) else (if i.val < 4 then 102 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow257_checked : e2LocalRoundedPrime e2GridScale 47 1621 3 = e2LocalRow257 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow257 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645643 else 0)) else (if i.val < 4 then 62190947 else (if i.val < 5 then 0 else 9292487))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976739 else 0)) else (if i.val < 10 then 7393108 else (if i.val < 11 then 0 else 112597)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27651 else 0)) else (if i.val < 16 then 1729185 else (if i.val < 17 then 0 else 1487))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 182 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82062 else 0)) else (if i.val < 28 then 415600 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27296)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow257_checked : e2RoundedMul e2GridScale 47 e2LocalRow257 e2MarkRow256 = e2MarkRow257 := by decide +kernel

private theorem e2MarkRow257_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix257 = e2MarkRow257 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1621 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix256) = _
  rw [e2MarkRow256_exact, e2LocalRow257_checked, e2MarkRow257_checked]

private def e2PrimePrefix258 : List ℕ := 1627 :: e2PrimePrefix257

private def e2LocalRow258 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435354 else 0)) else (if i.val < 4 then 101 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow258_checked : e2LocalRoundedPrime e2GridScale 47 1627 3 = e2LocalRow258 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow258 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645572 else 0)) else (if i.val < 4 then 62190992 else (if i.val < 5 then 0 else 9292483))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976738 else 0)) else (if i.val < 10 then 7393128 else (if i.val < 11 then 0 else 112596)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27650 else 0)) else (if i.val < 16 then 1729187 else (if i.val < 17 then 0 else 1486))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 181 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82061 else 0)) else (if i.val < 28 then 415602 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27295)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow258_checked : e2RoundedMul e2GridScale 47 e2LocalRow258 e2MarkRow257 = e2MarkRow258 := by decide +kernel

private theorem e2MarkRow258_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix258 = e2MarkRow258 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1627 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix257) = _
  rw [e2MarkRow257_exact, e2LocalRow258_checked, e2MarkRow258_checked]

private def e2PrimePrefix259 : List ℕ := 1637 :: e2PrimePrefix258

private def e2LocalRow259 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435354 else 0)) else (if i.val < 4 then 100 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow259_checked : e2LocalRoundedPrime e2GridScale 47 1637 3 = e2LocalRow259 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow259 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645501 else 0)) else (if i.val < 4 then 62191037 else (if i.val < 5 then 0 else 9292479))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976737 else 0)) else (if i.val < 10 then 7393148 else (if i.val < 11 then 0 else 112595)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27649 else 0)) else (if i.val < 16 then 1729189 else (if i.val < 17 then 0 else 1485))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 180 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82060 else 0)) else (if i.val < 28 then 415604 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27294)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow259_checked : e2RoundedMul e2GridScale 47 e2LocalRow259 e2MarkRow258 = e2MarkRow259 := by decide +kernel

private theorem e2MarkRow259_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix259 = e2MarkRow259 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1637 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix258) = _
  rw [e2MarkRow258_exact, e2LocalRow259_checked, e2MarkRow259_checked]

private def e2PrimePrefix260 : List ℕ := 1657 :: e2PrimePrefix259

private def e2LocalRow260 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435358 else 0)) else (if i.val < 4 then 97 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow260_checked : e2LocalRoundedPrime e2GridScale 47 1657 3 = e2LocalRow260 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow260 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645433 else 0)) else (if i.val < 4 then 62191081 else (if i.val < 5 then 0 else 9292475))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976736 else 0)) else (if i.val < 10 then 7393167 else (if i.val < 11 then 0 else 112594)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27648 else 0)) else (if i.val < 16 then 1729191 else (if i.val < 17 then 0 else 1484))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 179 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82059 else 0)) else (if i.val < 28 then 415606 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27293)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow260_checked : e2RoundedMul e2GridScale 47 e2LocalRow260 e2MarkRow259 = e2MarkRow260 := by decide +kernel

private theorem e2MarkRow260_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix260 = e2MarkRow260 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1657 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix259) = _
  rw [e2MarkRow259_exact, e2LocalRow260_checked, e2MarkRow260_checked]

private def e2PrimePrefix261 : List ℕ := 1663 :: e2PrimePrefix260

private def e2LocalRow261 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435358 else 0)) else (if i.val < 4 then 97 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow261_checked : e2LocalRoundedPrime e2GridScale 47 1663 3 = e2LocalRow261 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow261 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645365 else 0)) else (if i.val < 4 then 62191125 else (if i.val < 5 then 0 else 9292471))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976735 else 0)) else (if i.val < 10 then 7393186 else (if i.val < 11 then 0 else 112593)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27647 else 0)) else (if i.val < 16 then 1729193 else (if i.val < 17 then 0 else 1483))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 178 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82058 else 0)) else (if i.val < 28 then 415608 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27292)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow261_checked : e2RoundedMul e2GridScale 47 e2LocalRow261 e2MarkRow260 = e2MarkRow261 := by decide +kernel

private theorem e2MarkRow261_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix261 = e2MarkRow261 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1663 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix260) = _
  rw [e2MarkRow260_exact, e2LocalRow261_checked, e2MarkRow261_checked]

private def e2PrimePrefix262 : List ℕ := 1667 :: e2PrimePrefix261

private def e2LocalRow262 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435358 else 0)) else (if i.val < 4 then 96 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow262_checked : e2LocalRoundedPrime e2GridScale 47 1667 3 = e2LocalRow262 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow262 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645297 else 0)) else (if i.val < 4 then 62191168 else (if i.val < 5 then 0 else 9292467))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976734 else 0)) else (if i.val < 10 then 7393205 else (if i.val < 11 then 0 else 112592)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27646 else 0)) else (if i.val < 16 then 1729195 else (if i.val < 17 then 0 else 1482))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 177 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82057 else 0)) else (if i.val < 28 then 415610 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27291)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow262_checked : e2RoundedMul e2GridScale 47 e2LocalRow262 e2MarkRow261 = e2MarkRow262 := by decide +kernel

private theorem e2MarkRow262_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix262 = e2MarkRow262 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1667 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix261) = _
  rw [e2MarkRow261_exact, e2LocalRow262_checked, e2MarkRow262_checked]

private def e2PrimePrefix263 : List ℕ := 1669 :: e2PrimePrefix262

private def e2LocalRow263 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435358 else 0)) else (if i.val < 4 then 96 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow263_checked : e2LocalRoundedPrime e2GridScale 47 1669 3 = e2LocalRow263 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow263 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645229 else 0)) else (if i.val < 4 then 62191211 else (if i.val < 5 then 0 else 9292463))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976733 else 0)) else (if i.val < 10 then 7393224 else (if i.val < 11 then 0 else 112591)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27645 else 0)) else (if i.val < 16 then 1729197 else (if i.val < 17 then 0 else 1481))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 176 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82056 else 0)) else (if i.val < 28 then 415612 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27290)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow263_checked : e2RoundedMul e2GridScale 47 e2LocalRow263 e2MarkRow262 = e2MarkRow263 := by decide +kernel

private theorem e2MarkRow263_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix263 = e2MarkRow263 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1669 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix262) = _
  rw [e2MarkRow262_exact, e2LocalRow263_checked, e2MarkRow263_checked]

private def e2PrimePrefix264 : List ℕ := 1693 :: e2PrimePrefix263

private def e2LocalRow264 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435361 else 0)) else (if i.val < 4 then 93 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow264_checked : e2LocalRoundedPrime e2GridScale 47 1693 3 = e2LocalRow264 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow264 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645163 else 0)) else (if i.val < 4 then 62191252 else (if i.val < 5 then 0 else 9292459))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976732 else 0)) else (if i.val < 10 then 7393242 else (if i.val < 11 then 0 else 112590)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27644 else 0)) else (if i.val < 16 then 1729199 else (if i.val < 17 then 0 else 1480))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 175 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82055 else 0)) else (if i.val < 28 then 415614 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27289)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow264_checked : e2RoundedMul e2GridScale 47 e2LocalRow264 e2MarkRow263 = e2MarkRow264 := by decide +kernel

private theorem e2MarkRow264_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix264 = e2MarkRow264 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1693 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix263) = _
  rw [e2MarkRow263_exact, e2LocalRow264_checked, e2MarkRow264_checked]

private def e2PrimePrefix265 : List ℕ := 1697 :: e2PrimePrefix264

private def e2LocalRow265 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435362 else 0)) else (if i.val < 4 then 93 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow265_checked : e2LocalRoundedPrime e2GridScale 47 1697 3 = e2LocalRow265 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow265 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645098 else 0)) else (if i.val < 4 then 62191294 else (if i.val < 5 then 0 else 9292455))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976731 else 0)) else (if i.val < 10 then 7393260 else (if i.val < 11 then 0 else 112589)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27643 else 0)) else (if i.val < 16 then 1729201 else (if i.val < 17 then 0 else 1479))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 174 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82054 else 0)) else (if i.val < 28 then 415616 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27288)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow265_checked : e2RoundedMul e2GridScale 47 e2LocalRow265 e2MarkRow264 = e2MarkRow265 := by decide +kernel

private theorem e2MarkRow265_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix265 = e2MarkRow265 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1697 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix264) = _
  rw [e2MarkRow264_exact, e2LocalRow265_checked, e2MarkRow265_checked]

private def e2PrimePrefix266 : List ℕ := 1699 :: e2PrimePrefix265

private def e2LocalRow266 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435362 else 0)) else (if i.val < 4 then 92 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow266_checked : e2LocalRoundedPrime e2GridScale 47 1699 3 = e2LocalRow266 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow266 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184645033 else 0)) else (if i.val < 4 then 62191335 else (if i.val < 5 then 0 else 9292451))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976730 else 0)) else (if i.val < 10 then 7393278 else (if i.val < 11 then 0 else 112588)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27642 else 0)) else (if i.val < 16 then 1729203 else (if i.val < 17 then 0 else 1478))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 173 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82053 else 0)) else (if i.val < 28 then 415618 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27287)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow266_checked : e2RoundedMul e2GridScale 47 e2LocalRow266 e2MarkRow265 = e2MarkRow266 := by decide +kernel

private theorem e2MarkRow266_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix266 = e2MarkRow266 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1699 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix265) = _
  rw [e2MarkRow265_exact, e2LocalRow266_checked, e2MarkRow266_checked]

private def e2PrimePrefix267 : List ℕ := 1709 :: e2PrimePrefix266

private def e2LocalRow267 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435363 else 0)) else (if i.val < 4 then 91 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow267_checked : e2LocalRoundedPrime e2GridScale 47 1709 3 = e2LocalRow267 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow267 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644969 else 0)) else (if i.val < 4 then 62191376 else (if i.val < 5 then 0 else 9292447))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976729 else 0)) else (if i.val < 10 then 7393296 else (if i.val < 11 then 0 else 112587)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27641 else 0)) else (if i.val < 16 then 1729205 else (if i.val < 17 then 0 else 1477))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 172 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82052 else 0)) else (if i.val < 28 then 415620 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27286)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow267_checked : e2RoundedMul e2GridScale 47 e2LocalRow267 e2MarkRow266 = e2MarkRow267 := by decide +kernel

private theorem e2MarkRow267_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix267 = e2MarkRow267 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1709 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix266) = _
  rw [e2MarkRow266_exact, e2LocalRow267_checked, e2MarkRow267_checked]

private def e2PrimePrefix268 : List ℕ := 1721 :: e2PrimePrefix267

private def e2LocalRow268 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435364 else 0)) else (if i.val < 4 then 90 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow268_checked : e2LocalRoundedPrime e2GridScale 47 1721 3 = e2LocalRow268 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow268 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644905 else 0)) else (if i.val < 4 then 62191416 else (if i.val < 5 then 0 else 9292443))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976728 else 0)) else (if i.val < 10 then 7393314 else (if i.val < 11 then 0 else 112586)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27640 else 0)) else (if i.val < 16 then 1729207 else (if i.val < 17 then 0 else 1476))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 171 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82051 else 0)) else (if i.val < 28 then 415622 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27285)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow268_checked : e2RoundedMul e2GridScale 47 e2LocalRow268 e2MarkRow267 = e2MarkRow268 := by decide +kernel

private theorem e2MarkRow268_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix268 = e2MarkRow268 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1721 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix267) = _
  rw [e2MarkRow267_exact, e2LocalRow268_checked, e2MarkRow268_checked]

private def e2PrimePrefix269 : List ℕ := 1723 :: e2PrimePrefix268

private def e2LocalRow269 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435364 else 0)) else (if i.val < 4 then 90 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow269_checked : e2LocalRoundedPrime e2GridScale 47 1723 3 = e2LocalRow269 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow269 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644841 else 0)) else (if i.val < 4 then 62191456 else (if i.val < 5 then 0 else 9292439))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976727 else 0)) else (if i.val < 10 then 7393332 else (if i.val < 11 then 0 else 112585)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27639 else 0)) else (if i.val < 16 then 1729209 else (if i.val < 17 then 0 else 1475))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 170 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82050 else 0)) else (if i.val < 28 then 415624 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27284)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow269_checked : e2RoundedMul e2GridScale 47 e2LocalRow269 e2MarkRow268 = e2MarkRow269 := by decide +kernel

private theorem e2MarkRow269_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix269 = e2MarkRow269 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1723 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix268) = _
  rw [e2MarkRow268_exact, e2LocalRow269_checked, e2MarkRow269_checked]

private def e2PrimePrefix270 : List ℕ := 1733 :: e2PrimePrefix269

private def e2LocalRow270 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435366 else 0)) else (if i.val < 4 then 89 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow270_checked : e2LocalRoundedPrime e2GridScale 47 1733 3 = e2LocalRow270 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow270 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644779 else 0)) else (if i.val < 4 then 62191496 else (if i.val < 5 then 0 else 9292435))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976726 else 0)) else (if i.val < 10 then 7393350 else (if i.val < 11 then 0 else 112584)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27638 else 0)) else (if i.val < 16 then 1729211 else (if i.val < 17 then 0 else 1474))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 169 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82049 else 0)) else (if i.val < 28 then 415626 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27283)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow270_checked : e2RoundedMul e2GridScale 47 e2LocalRow270 e2MarkRow269 = e2MarkRow270 := by decide +kernel

private theorem e2MarkRow270_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix270 = e2MarkRow270 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1733 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix269) = _
  rw [e2MarkRow269_exact, e2LocalRow270_checked, e2MarkRow270_checked]

private def e2PrimePrefix271 : List ℕ := 1741 :: e2PrimePrefix270

private def e2LocalRow271 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435367 else 0)) else (if i.val < 4 then 88 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow271_checked : e2LocalRoundedPrime e2GridScale 47 1741 3 = e2LocalRow271 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow271 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644717 else 0)) else (if i.val < 4 then 62191535 else (if i.val < 5 then 0 else 9292431))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976725 else 0)) else (if i.val < 10 then 7393367 else (if i.val < 11 then 0 else 112583)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27637 else 0)) else (if i.val < 16 then 1729213 else (if i.val < 17 then 0 else 1473))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 168 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82048 else 0)) else (if i.val < 28 then 415628 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27282)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow271_checked : e2RoundedMul e2GridScale 47 e2LocalRow271 e2MarkRow270 = e2MarkRow271 := by decide +kernel

private theorem e2MarkRow271_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix271 = e2MarkRow271 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1741 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix270) = _
  rw [e2MarkRow270_exact, e2LocalRow271_checked, e2MarkRow271_checked]

private def e2PrimePrefix272 : List ℕ := 1747 :: e2PrimePrefix271

private def e2LocalRow272 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435367 else 0)) else (if i.val < 4 then 87 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow272_checked : e2LocalRoundedPrime e2GridScale 47 1747 3 = e2LocalRow272 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow272 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644655 else 0)) else (if i.val < 4 then 62191574 else (if i.val < 5 then 0 else 9292427))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976724 else 0)) else (if i.val < 10 then 7393384 else (if i.val < 11 then 0 else 112582)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27636 else 0)) else (if i.val < 16 then 1729215 else (if i.val < 17 then 0 else 1472))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 167 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82047 else 0)) else (if i.val < 28 then 415630 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27281)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow272_checked : e2RoundedMul e2GridScale 47 e2LocalRow272 e2MarkRow271 = e2MarkRow272 := by decide +kernel

private theorem e2MarkRow272_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix272 = e2MarkRow272 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1747 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix271) = _
  rw [e2MarkRow271_exact, e2LocalRow272_checked, e2MarkRow272_checked]

private def e2PrimePrefix273 : List ℕ := 1753 :: e2PrimePrefix272

private def e2LocalRow273 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435367 else 0)) else (if i.val < 4 then 87 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow273_checked : e2LocalRoundedPrime e2GridScale 47 1753 3 = e2LocalRow273 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow273 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644593 else 0)) else (if i.val < 4 then 62191613 else (if i.val < 5 then 0 else 9292423))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976723 else 0)) else (if i.val < 10 then 7393401 else (if i.val < 11 then 0 else 112581)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27635 else 0)) else (if i.val < 16 then 1729217 else (if i.val < 17 then 0 else 1471))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 166 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82046 else 0)) else (if i.val < 28 then 415632 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27280)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow273_checked : e2RoundedMul e2GridScale 47 e2LocalRow273 e2MarkRow272 = e2MarkRow273 := by decide +kernel

private theorem e2MarkRow273_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix273 = e2MarkRow273 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1753 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix272) = _
  rw [e2MarkRow272_exact, e2LocalRow273_checked, e2MarkRow273_checked]

private def e2PrimePrefix274 : List ℕ := 1759 :: e2PrimePrefix273

private def e2LocalRow274 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435369 else 0)) else (if i.val < 4 then 86 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow274_checked : e2LocalRoundedPrime e2GridScale 47 1759 3 = e2LocalRow274 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow274 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644533 else 0)) else (if i.val < 4 then 62191651 else (if i.val < 5 then 0 else 9292419))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976722 else 0)) else (if i.val < 10 then 7393418 else (if i.val < 11 then 0 else 112580)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27634 else 0)) else (if i.val < 16 then 1729219 else (if i.val < 17 then 0 else 1470))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 165 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82045 else 0)) else (if i.val < 28 then 415634 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27279)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow274_checked : e2RoundedMul e2GridScale 47 e2LocalRow274 e2MarkRow273 = e2MarkRow274 := by decide +kernel

private theorem e2MarkRow274_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix274 = e2MarkRow274 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1759 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix273) = _
  rw [e2MarkRow273_exact, e2LocalRow274_checked, e2MarkRow274_checked]

private def e2PrimePrefix275 : List ℕ := 1777 :: e2PrimePrefix274

private def e2LocalRow275 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435370 else 0)) else (if i.val < 4 then 84 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow275_checked : e2LocalRoundedPrime e2GridScale 47 1777 3 = e2LocalRow275 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow275 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644473 else 0)) else (if i.val < 4 then 62191688 else (if i.val < 5 then 0 else 9292416))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976721 else 0)) else (if i.val < 10 then 7393435 else (if i.val < 11 then 0 else 112579)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27633 else 0)) else (if i.val < 16 then 1729221 else (if i.val < 17 then 0 else 1469))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 164 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82044 else 0)) else (if i.val < 28 then 415636 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27278)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow275_checked : e2RoundedMul e2GridScale 47 e2LocalRow275 e2MarkRow274 = e2MarkRow275 := by decide +kernel

private theorem e2MarkRow275_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix275 = e2MarkRow275 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1777 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix274) = _
  rw [e2MarkRow274_exact, e2LocalRow275_checked, e2MarkRow275_checked]

private def e2PrimePrefix276 : List ℕ := 1783 :: e2PrimePrefix275

private def e2LocalRow276 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435371 else 0)) else (if i.val < 4 then 84 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow276_checked : e2LocalRoundedPrime e2GridScale 47 1783 3 = e2LocalRow276 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow276 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644414 else 0)) else (if i.val < 4 then 62191726 else (if i.val < 5 then 0 else 9292413))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976720 else 0)) else (if i.val < 10 then 7393452 else (if i.val < 11 then 0 else 112578)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27632 else 0)) else (if i.val < 16 then 1729223 else (if i.val < 17 then 0 else 1468))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 163 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82043 else 0)) else (if i.val < 28 then 415638 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27277)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow276_checked : e2RoundedMul e2GridScale 47 e2LocalRow276 e2MarkRow275 = e2MarkRow276 := by decide +kernel

private theorem e2MarkRow276_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix276 = e2MarkRow276 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1783 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix275) = _
  rw [e2MarkRow275_exact, e2LocalRow276_checked, e2MarkRow276_checked]

private def e2PrimePrefix277 : List ℕ := 1787 :: e2PrimePrefix276

private def e2LocalRow277 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435371 else 0)) else (if i.val < 4 then 84 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow277_checked : e2LocalRoundedPrime e2GridScale 47 1787 3 = e2LocalRow277 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow277 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644355 else 0)) else (if i.val < 4 then 62191764 else (if i.val < 5 then 0 else 9292410))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976719 else 0)) else (if i.val < 10 then 7393469 else (if i.val < 11 then 0 else 112577)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27631 else 0)) else (if i.val < 16 then 1729225 else (if i.val < 17 then 0 else 1467))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 162 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82042 else 0)) else (if i.val < 28 then 415640 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27276)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow277_checked : e2RoundedMul e2GridScale 47 e2LocalRow277 e2MarkRow276 = e2MarkRow277 := by decide +kernel

private theorem e2MarkRow277_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix277 = e2MarkRow277 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1787 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix276) = _
  rw [e2MarkRow276_exact, e2LocalRow277_checked, e2MarkRow277_checked]

private def e2PrimePrefix278 : List ℕ := 1789 :: e2PrimePrefix277

private def e2LocalRow278 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435371 else 0)) else (if i.val < 4 then 83 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow278_checked : e2LocalRoundedPrime e2GridScale 47 1789 3 = e2LocalRow278 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow278 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644296 else 0)) else (if i.val < 4 then 62191801 else (if i.val < 5 then 0 else 9292407))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976718 else 0)) else (if i.val < 10 then 7393485 else (if i.val < 11 then 0 else 112576)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27630 else 0)) else (if i.val < 16 then 1729227 else (if i.val < 17 then 0 else 1466))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 161 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82041 else 0)) else (if i.val < 28 then 415642 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27275)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow278_checked : e2RoundedMul e2GridScale 47 e2LocalRow278 e2MarkRow277 = e2MarkRow278 := by decide +kernel

private theorem e2MarkRow278_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix278 = e2MarkRow278 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1789 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix277) = _
  rw [e2MarkRow277_exact, e2LocalRow278_checked, e2MarkRow278_checked]

private def e2PrimePrefix279 : List ℕ := 1801 :: e2PrimePrefix278

private def e2LocalRow279 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435372 else 0)) else (if i.val < 4 then 82 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow279_checked : e2LocalRoundedPrime e2GridScale 47 1801 3 = e2LocalRow279 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow279 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644238 else 0)) else (if i.val < 4 then 62191837 else (if i.val < 5 then 0 else 9292404))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976717 else 0)) else (if i.val < 10 then 7393501 else (if i.val < 11 then 0 else 112575)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27629 else 0)) else (if i.val < 16 then 1729229 else (if i.val < 17 then 0 else 1465))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 160 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82040 else 0)) else (if i.val < 28 then 415644 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27274)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow279_checked : e2RoundedMul e2GridScale 47 e2LocalRow279 e2MarkRow278 = e2MarkRow279 := by decide +kernel

private theorem e2MarkRow279_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix279 = e2MarkRow279 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1801 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix278) = _
  rw [e2MarkRow278_exact, e2LocalRow279_checked, e2MarkRow279_checked]

private def e2PrimePrefix280 : List ℕ := 1811 :: e2PrimePrefix279

private def e2LocalRow280 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435374 else 0)) else (if i.val < 4 then 81 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow280_checked : e2LocalRoundedPrime e2GridScale 47 1811 3 = e2LocalRow280 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow280 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644181 else 0)) else (if i.val < 4 then 62191873 else (if i.val < 5 then 0 else 9292401))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976716 else 0)) else (if i.val < 10 then 7393517 else (if i.val < 11 then 0 else 112574)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27628 else 0)) else (if i.val < 16 then 1729231 else (if i.val < 17 then 0 else 1464))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 159 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82039 else 0)) else (if i.val < 28 then 415646 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27273)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow280_checked : e2RoundedMul e2GridScale 47 e2LocalRow280 e2MarkRow279 = e2MarkRow280 := by decide +kernel

private theorem e2MarkRow280_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix280 = e2MarkRow280 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1811 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix279) = _
  rw [e2MarkRow279_exact, e2LocalRow280_checked, e2MarkRow280_checked]

private def e2PrimePrefix281 : List ℕ := 1823 :: e2PrimePrefix280

private def e2LocalRow281 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435374 else 0)) else (if i.val < 4 then 80 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow281_checked : e2LocalRoundedPrime e2GridScale 47 1823 3 = e2LocalRow281 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow281 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644124 else 0)) else (if i.val < 4 then 62191909 else (if i.val < 5 then 0 else 9292398))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976715 else 0)) else (if i.val < 10 then 7393533 else (if i.val < 11 then 0 else 112573)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27627 else 0)) else (if i.val < 16 then 1729233 else (if i.val < 17 then 0 else 1463))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 158 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82038 else 0)) else (if i.val < 28 then 415648 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27272)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow281_checked : e2RoundedMul e2GridScale 47 e2LocalRow281 e2MarkRow280 = e2MarkRow281 := by decide +kernel

private theorem e2MarkRow281_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix281 = e2MarkRow281 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1823 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix280) = _
  rw [e2MarkRow280_exact, e2LocalRow281_checked, e2MarkRow281_checked]

private def e2PrimePrefix282 : List ℕ := 1831 :: e2PrimePrefix281

private def e2LocalRow282 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435375 else 0)) else (if i.val < 4 then 80 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow282_checked : e2LocalRoundedPrime e2GridScale 47 1831 3 = e2LocalRow282 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow282 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644068 else 0)) else (if i.val < 4 then 62191945 else (if i.val < 5 then 0 else 9292395))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976714 else 0)) else (if i.val < 10 then 7393549 else (if i.val < 11 then 0 else 112572)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27626 else 0)) else (if i.val < 16 then 1729235 else (if i.val < 17 then 0 else 1462))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 157 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82037 else 0)) else (if i.val < 28 then 415650 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27271)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow282_checked : e2RoundedMul e2GridScale 47 e2LocalRow282 e2MarkRow281 = e2MarkRow282 := by decide +kernel

private theorem e2MarkRow282_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix282 = e2MarkRow282 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1831 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix281) = _
  rw [e2MarkRow281_exact, e2LocalRow282_checked, e2MarkRow282_checked]

private def e2PrimePrefix283 : List ℕ := 1847 :: e2PrimePrefix282

private def e2LocalRow283 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435377 else 0)) else (if i.val < 4 then 78 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow283_checked : e2LocalRoundedPrime e2GridScale 47 1847 3 = e2LocalRow283 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow283 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184644013 else 0)) else (if i.val < 4 then 62191980 else (if i.val < 5 then 0 else 9292392))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976713 else 0)) else (if i.val < 10 then 7393564 else (if i.val < 11 then 0 else 112571)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27625 else 0)) else (if i.val < 16 then 1729237 else (if i.val < 17 then 0 else 1461))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 156 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82036 else 0)) else (if i.val < 28 then 415652 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27270)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow283_checked : e2RoundedMul e2GridScale 47 e2LocalRow283 e2MarkRow282 = e2MarkRow283 := by decide +kernel

private theorem e2MarkRow283_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix283 = e2MarkRow283 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1847 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix282) = _
  rw [e2MarkRow282_exact, e2LocalRow283_checked, e2MarkRow283_checked]

private def e2PrimePrefix284 : List ℕ := 1861 :: e2PrimePrefix283

private def e2LocalRow284 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435378 else 0)) else (if i.val < 4 then 77 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow284_checked : e2LocalRoundedPrime e2GridScale 47 1861 3 = e2LocalRow284 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow284 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643959 else 0)) else (if i.val < 4 then 62192014 else (if i.val < 5 then 0 else 9292389))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976712 else 0)) else (if i.val < 10 then 7393579 else (if i.val < 11 then 0 else 112570)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27624 else 0)) else (if i.val < 16 then 1729239 else (if i.val < 17 then 0 else 1460))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 155 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82035 else 0)) else (if i.val < 28 then 415654 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27269)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow284_checked : e2RoundedMul e2GridScale 47 e2LocalRow284 e2MarkRow283 = e2MarkRow284 := by decide +kernel

private theorem e2MarkRow284_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix284 = e2MarkRow284 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1861 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix283) = _
  rw [e2MarkRow283_exact, e2LocalRow284_checked, e2MarkRow284_checked]

private def e2PrimePrefix285 : List ℕ := 1867 :: e2PrimePrefix284

private def e2LocalRow285 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435378 else 0)) else (if i.val < 4 then 76 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow285_checked : e2LocalRoundedPrime e2GridScale 47 1867 3 = e2LocalRow285 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow285 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643905 else 0)) else (if i.val < 4 then 62192048 else (if i.val < 5 then 0 else 9292386))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976711 else 0)) else (if i.val < 10 then 7393594 else (if i.val < 11 then 0 else 112569)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27623 else 0)) else (if i.val < 16 then 1729241 else (if i.val < 17 then 0 else 1459))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 154 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82034 else 0)) else (if i.val < 28 then 415655 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27268)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow285_checked : e2RoundedMul e2GridScale 47 e2LocalRow285 e2MarkRow284 = e2MarkRow285 := by decide +kernel

private theorem e2MarkRow285_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix285 = e2MarkRow285 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1867 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix284) = _
  rw [e2MarkRow284_exact, e2LocalRow285_checked, e2MarkRow285_checked]

private def e2PrimePrefix286 : List ℕ := 1871 :: e2PrimePrefix285

private def e2LocalRow286 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435378 else 0)) else (if i.val < 4 then 76 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow286_checked : e2LocalRoundedPrime e2GridScale 47 1871 3 = e2LocalRow286 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow286 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643851 else 0)) else (if i.val < 4 then 62192082 else (if i.val < 5 then 0 else 9292383))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976710 else 0)) else (if i.val < 10 then 7393609 else (if i.val < 11 then 0 else 112568)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27622 else 0)) else (if i.val < 16 then 1729243 else (if i.val < 17 then 0 else 1458))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 153 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82033 else 0)) else (if i.val < 28 then 415656 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27267)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow286_checked : e2RoundedMul e2GridScale 47 e2LocalRow286 e2MarkRow285 = e2MarkRow286 := by decide +kernel

private theorem e2MarkRow286_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix286 = e2MarkRow286 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1871 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix285) = _
  rw [e2MarkRow285_exact, e2LocalRow286_checked, e2MarkRow286_checked]

private def e2PrimePrefix287 : List ℕ := 1873 :: e2PrimePrefix286

private def e2LocalRow287 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435378 else 0)) else (if i.val < 4 then 76 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow287_checked : e2LocalRoundedPrime e2GridScale 47 1873 3 = e2LocalRow287 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow287 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643797 else 0)) else (if i.val < 4 then 62192116 else (if i.val < 5 then 0 else 9292380))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976709 else 0)) else (if i.val < 10 then 7393624 else (if i.val < 11 then 0 else 112567)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27621 else 0)) else (if i.val < 16 then 1729245 else (if i.val < 17 then 0 else 1457))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 152 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82032 else 0)) else (if i.val < 28 then 415657 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27266)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow287_checked : e2RoundedMul e2GridScale 47 e2LocalRow287 e2MarkRow286 = e2MarkRow287 := by decide +kernel

private theorem e2MarkRow287_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix287 = e2MarkRow287 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1873 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix286) = _
  rw [e2MarkRow286_exact, e2LocalRow287_checked, e2MarkRow287_checked]

private def e2PrimePrefix288 : List ℕ := 1877 :: e2PrimePrefix287

private def e2LocalRow288 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435378 else 0)) else (if i.val < 4 then 76 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow288_checked : e2LocalRoundedPrime e2GridScale 47 1877 3 = e2LocalRow288 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow288 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643743 else 0)) else (if i.val < 4 then 62192150 else (if i.val < 5 then 0 else 9292377))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976708 else 0)) else (if i.val < 10 then 7393639 else (if i.val < 11 then 0 else 112566)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27620 else 0)) else (if i.val < 16 then 1729247 else (if i.val < 17 then 0 else 1456))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 151 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82031 else 0)) else (if i.val < 28 then 415658 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27265)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow288_checked : e2RoundedMul e2GridScale 47 e2LocalRow288 e2MarkRow287 = e2MarkRow288 := by decide +kernel

private theorem e2MarkRow288_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix288 = e2MarkRow288 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1877 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix287) = _
  rw [e2MarkRow287_exact, e2LocalRow288_checked, e2MarkRow288_checked]

private def e2PrimePrefix289 : List ℕ := 1879 :: e2PrimePrefix288

private def e2LocalRow289 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435379 else 0)) else (if i.val < 4 then 75 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow289_checked : e2LocalRoundedPrime e2GridScale 47 1879 3 = e2LocalRow289 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow289 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643690 else 0)) else (if i.val < 4 then 62192183 else (if i.val < 5 then 0 else 9292374))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976707 else 0)) else (if i.val < 10 then 7393654 else (if i.val < 11 then 0 else 112565)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27619 else 0)) else (if i.val < 16 then 1729249 else (if i.val < 17 then 0 else 1455))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 150 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82030 else 0)) else (if i.val < 28 then 415659 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27264)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow289_checked : e2RoundedMul e2GridScale 47 e2LocalRow289 e2MarkRow288 = e2MarkRow289 := by decide +kernel

private theorem e2MarkRow289_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix289 = e2MarkRow289 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1879 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix288) = _
  rw [e2MarkRow288_exact, e2LocalRow289_checked, e2MarkRow289_checked]

private def e2PrimePrefix290 : List ℕ := 1889 :: e2PrimePrefix289

private def e2LocalRow290 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435380 else 0)) else (if i.val < 4 then 75 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow290_checked : e2LocalRoundedPrime e2GridScale 47 1889 3 = e2LocalRow290 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow290 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643637 else 0)) else (if i.val < 4 then 62192216 else (if i.val < 5 then 0 else 9292371))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976706 else 0)) else (if i.val < 10 then 7393669 else (if i.val < 11 then 0 else 112564)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27618 else 0)) else (if i.val < 16 then 1729251 else (if i.val < 17 then 0 else 1454))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 149 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82029 else 0)) else (if i.val < 28 then 415660 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27263)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow290_checked : e2RoundedMul e2GridScale 47 e2LocalRow290 e2MarkRow289 = e2MarkRow290 := by decide +kernel

private theorem e2MarkRow290_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix290 = e2MarkRow290 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1889 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix289) = _
  rw [e2MarkRow289_exact, e2LocalRow290_checked, e2MarkRow290_checked]

private def e2PrimePrefix291 : List ℕ := 1901 :: e2PrimePrefix290

private def e2LocalRow291 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435381 else 0)) else (if i.val < 4 then 74 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow291_checked : e2LocalRoundedPrime e2GridScale 47 1901 3 = e2LocalRow291 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow291 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643585 else 0)) else (if i.val < 4 then 62192249 else (if i.val < 5 then 0 else 9292368))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976705 else 0)) else (if i.val < 10 then 7393684 else (if i.val < 11 then 0 else 112563)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27617 else 0)) else (if i.val < 16 then 1729253 else (if i.val < 17 then 0 else 1453))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 148 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82028 else 0)) else (if i.val < 28 then 415661 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27262)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow291_checked : e2RoundedMul e2GridScale 47 e2LocalRow291 e2MarkRow290 = e2MarkRow291 := by decide +kernel

private theorem e2MarkRow291_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix291 = e2MarkRow291 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1901 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix290) = _
  rw [e2MarkRow290_exact, e2LocalRow291_checked, e2MarkRow291_checked]

private def e2PrimePrefix292 : List ℕ := 1907 :: e2PrimePrefix291

private def e2LocalRow292 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435381 else 0)) else (if i.val < 4 then 73 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow292_checked : e2LocalRoundedPrime e2GridScale 47 1907 3 = e2LocalRow292 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow292 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643533 else 0)) else (if i.val < 4 then 62192281 else (if i.val < 5 then 0 else 9292365))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976704 else 0)) else (if i.val < 10 then 7393698 else (if i.val < 11 then 0 else 112562)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27616 else 0)) else (if i.val < 16 then 1729255 else (if i.val < 17 then 0 else 1452))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 147 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82027 else 0)) else (if i.val < 28 then 415662 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27261)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow292_checked : e2RoundedMul e2GridScale 47 e2LocalRow292 e2MarkRow291 = e2MarkRow292 := by decide +kernel

private theorem e2MarkRow292_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix292 = e2MarkRow292 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1907 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix291) = _
  rw [e2MarkRow291_exact, e2LocalRow292_checked, e2MarkRow292_checked]

private def e2PrimePrefix293 : List ℕ := 1913 :: e2PrimePrefix292

private def e2LocalRow293 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435382 else 0)) else (if i.val < 4 then 73 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow293_checked : e2LocalRoundedPrime e2GridScale 47 1913 3 = e2LocalRow293 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow293 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643482 else 0)) else (if i.val < 4 then 62192314 else (if i.val < 5 then 0 else 9292362))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976703 else 0)) else (if i.val < 10 then 7393712 else (if i.val < 11 then 0 else 112561)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27615 else 0)) else (if i.val < 16 then 1729257 else (if i.val < 17 then 0 else 1451))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 146 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82026 else 0)) else (if i.val < 28 then 415663 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27260)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow293_checked : e2RoundedMul e2GridScale 47 e2LocalRow293 e2MarkRow292 = e2MarkRow293 := by decide +kernel

private theorem e2MarkRow293_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix293 = e2MarkRow293 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1913 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix292) = _
  rw [e2MarkRow292_exact, e2LocalRow293_checked, e2MarkRow293_checked]

private def e2PrimePrefix294 : List ℕ := 1931 :: e2PrimePrefix293

private def e2LocalRow294 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435383 else 0)) else (if i.val < 4 then 71 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow294_checked : e2LocalRoundedPrime e2GridScale 47 1931 3 = e2LocalRow294 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow294 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643431 else 0)) else (if i.val < 4 then 62192345 else (if i.val < 5 then 0 else 9292359))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976702 else 0)) else (if i.val < 10 then 7393726 else (if i.val < 11 then 0 else 112560)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27614 else 0)) else (if i.val < 16 then 1729258 else (if i.val < 17 then 0 else 1450))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 145 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82025 else 0)) else (if i.val < 28 then 415664 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27259)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow294_checked : e2RoundedMul e2GridScale 47 e2LocalRow294 e2MarkRow293 = e2MarkRow294 := by decide +kernel

private theorem e2MarkRow294_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix294 = e2MarkRow294 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1931 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix293) = _
  rw [e2MarkRow293_exact, e2LocalRow294_checked, e2MarkRow294_checked]

private def e2PrimePrefix295 : List ℕ := 1933 :: e2PrimePrefix294

private def e2LocalRow295 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435384 else 0)) else (if i.val < 4 then 71 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow295_checked : e2LocalRoundedPrime e2GridScale 47 1933 3 = e2LocalRow295 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow295 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643381 else 0)) else (if i.val < 4 then 62192377 else (if i.val < 5 then 0 else 9292356))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976701 else 0)) else (if i.val < 10 then 7393740 else (if i.val < 11 then 0 else 112559)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27613 else 0)) else (if i.val < 16 then 1729259 else (if i.val < 17 then 0 else 1449))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 144 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82024 else 0)) else (if i.val < 28 then 415665 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27258)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow295_checked : e2RoundedMul e2GridScale 47 e2LocalRow295 e2MarkRow294 = e2MarkRow295 := by decide +kernel

private theorem e2MarkRow295_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix295 = e2MarkRow295 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1933 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix294) = _
  rw [e2MarkRow294_exact, e2LocalRow295_checked, e2MarkRow295_checked]

private def e2PrimePrefix296 : List ℕ := 1949 :: e2PrimePrefix295

private def e2LocalRow296 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435385 else 0)) else (if i.val < 4 then 70 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow296_checked : e2LocalRoundedPrime e2GridScale 47 1949 3 = e2LocalRow296 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow296 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643332 else 0)) else (if i.val < 4 then 62192408 else (if i.val < 5 then 0 else 9292353))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976700 else 0)) else (if i.val < 10 then 7393754 else (if i.val < 11 then 0 else 112558)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27612 else 0)) else (if i.val < 16 then 1729260 else (if i.val < 17 then 0 else 1448))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 143 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82023 else 0)) else (if i.val < 28 then 415666 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27257)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow296_checked : e2RoundedMul e2GridScale 47 e2LocalRow296 e2MarkRow295 = e2MarkRow296 := by decide +kernel

private theorem e2MarkRow296_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix296 = e2MarkRow296 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1949 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix295) = _
  rw [e2MarkRow295_exact, e2LocalRow296_checked, e2MarkRow296_checked]

private def e2PrimePrefix297 : List ℕ := 1951 :: e2PrimePrefix296

private def e2LocalRow297 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435385 else 0)) else (if i.val < 4 then 70 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow297_checked : e2LocalRoundedPrime e2GridScale 47 1951 3 = e2LocalRow297 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow297 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643283 else 0)) else (if i.val < 4 then 62192439 else (if i.val < 5 then 0 else 9292350))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976699 else 0)) else (if i.val < 10 then 7393768 else (if i.val < 11 then 0 else 112557)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27611 else 0)) else (if i.val < 16 then 1729261 else (if i.val < 17 then 0 else 1447))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 142 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82022 else 0)) else (if i.val < 28 then 415667 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27256)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow297_checked : e2RoundedMul e2GridScale 47 e2LocalRow297 e2MarkRow296 = e2MarkRow297 := by decide +kernel

private theorem e2MarkRow297_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix297 = e2MarkRow297 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1951 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix296) = _
  rw [e2MarkRow296_exact, e2LocalRow297_checked, e2MarkRow297_checked]

private def e2PrimePrefix298 : List ℕ := 1973 :: e2PrimePrefix297

private def e2LocalRow298 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435386 else 0)) else (if i.val < 4 then 68 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow298_checked : e2LocalRoundedPrime e2GridScale 47 1973 3 = e2LocalRow298 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow298 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643234 else 0)) else (if i.val < 4 then 62192469 else (if i.val < 5 then 0 else 9292347))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976698 else 0)) else (if i.val < 10 then 7393781 else (if i.val < 11 then 0 else 112556)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27610 else 0)) else (if i.val < 16 then 1729262 else (if i.val < 17 then 0 else 1446))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 141 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82021 else 0)) else (if i.val < 28 then 415668 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27255)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow298_checked : e2RoundedMul e2GridScale 47 e2LocalRow298 e2MarkRow297 = e2MarkRow298 := by decide +kernel

private theorem e2MarkRow298_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix298 = e2MarkRow298 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1973 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix297) = _
  rw [e2MarkRow297_exact, e2LocalRow298_checked, e2MarkRow298_checked]

private def e2PrimePrefix299 : List ℕ := 1979 :: e2PrimePrefix298

private def e2LocalRow299 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435387 else 0)) else (if i.val < 4 then 68 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow299_checked : e2LocalRoundedPrime e2GridScale 47 1979 3 = e2LocalRow299 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow299 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643186 else 0)) else (if i.val < 4 then 62192499 else (if i.val < 5 then 0 else 9292344))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976697 else 0)) else (if i.val < 10 then 7393794 else (if i.val < 11 then 0 else 112555)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27609 else 0)) else (if i.val < 16 then 1729263 else (if i.val < 17 then 0 else 1445))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 140 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82020 else 0)) else (if i.val < 28 then 415669 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27254)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow299_checked : e2RoundedMul e2GridScale 47 e2LocalRow299 e2MarkRow298 = e2MarkRow299 := by decide +kernel

private theorem e2MarkRow299_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix299 = e2MarkRow299 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1979 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix298) = _
  rw [e2MarkRow298_exact, e2LocalRow299_checked, e2MarkRow299_checked]

private def e2PrimePrefix300 : List ℕ := 1987 :: e2PrimePrefix299

private def e2LocalRow300 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435387 else 0)) else (if i.val < 4 then 67 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow300_checked : e2LocalRoundedPrime e2GridScale 47 1987 3 = e2LocalRow300 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow300 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643138 else 0)) else (if i.val < 4 then 62192529 else (if i.val < 5 then 0 else 9292341))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976696 else 0)) else (if i.val < 10 then 7393807 else (if i.val < 11 then 0 else 112554)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27608 else 0)) else (if i.val < 16 then 1729264 else (if i.val < 17 then 0 else 1444))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 139 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82019 else 0)) else (if i.val < 28 then 415670 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27253)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow300_checked : e2RoundedMul e2GridScale 47 e2LocalRow300 e2MarkRow299 = e2MarkRow300 := by decide +kernel

private theorem e2MarkRow300_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix300 = e2MarkRow300 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1987 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix299) = _
  rw [e2MarkRow299_exact, e2LocalRow300_checked, e2MarkRow300_checked]

#check e2MarkRow300_exact

private def e2PrimePrefix301 : List ℕ := 1993 :: e2PrimePrefix300

private def e2LocalRow301 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435387 else 0)) else (if i.val < 4 then 67 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow301_checked : e2LocalRoundedPrime e2GridScale 47 1993 3 = e2LocalRow301 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow301 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643090 else 0)) else (if i.val < 4 then 62192559 else (if i.val < 5 then 0 else 9292338))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976695 else 0)) else (if i.val < 10 then 7393820 else (if i.val < 11 then 0 else 112553)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27607 else 0)) else (if i.val < 16 then 1729265 else (if i.val < 17 then 0 else 1443))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 138 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82018 else 0)) else (if i.val < 28 then 415671 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27252)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow301_checked : e2RoundedMul e2GridScale 47 e2LocalRow301 e2MarkRow300 = e2MarkRow301 := by decide +kernel

private theorem e2MarkRow301_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix301 = e2MarkRow301 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1993 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix300) = _
  rw [e2MarkRow300_exact, e2LocalRow301_checked, e2MarkRow301_checked]

private def e2PrimePrefix302 : List ℕ := 1997 :: e2PrimePrefix301

private def e2LocalRow302 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435388 else 0)) else (if i.val < 4 then 67 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow302_checked : e2LocalRoundedPrime e2GridScale 47 1997 3 = e2LocalRow302 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow302 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184643043 else 0)) else (if i.val < 4 then 62192589 else (if i.val < 5 then 0 else 9292335))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976694 else 0)) else (if i.val < 10 then 7393833 else (if i.val < 11 then 0 else 112552)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27606 else 0)) else (if i.val < 16 then 1729266 else (if i.val < 17 then 0 else 1442))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 137 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82017 else 0)) else (if i.val < 28 then 415672 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27251)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow302_checked : e2RoundedMul e2GridScale 47 e2LocalRow302 e2MarkRow301 = e2MarkRow302 := by decide +kernel

private theorem e2MarkRow302_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix302 = e2MarkRow302 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1997 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix301) = _
  rw [e2MarkRow301_exact, e2LocalRow302_checked, e2MarkRow302_checked]

private def e2PrimePrefix303 : List ℕ := 1999 :: e2PrimePrefix302

private def e2LocalRow303 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435388 else 0)) else (if i.val < 4 then 67 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow303_checked : e2LocalRoundedPrime e2GridScale 47 1999 3 = e2LocalRow303 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow303 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184642996 else 0)) else (if i.val < 4 then 62192619 else (if i.val < 5 then 0 else 9292332))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976693 else 0)) else (if i.val < 10 then 7393846 else (if i.val < 11 then 0 else 112551)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27605 else 0)) else (if i.val < 16 then 1729267 else (if i.val < 17 then 0 else 1441))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 136 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82016 else 0)) else (if i.val < 28 then 415673 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27250)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow303_checked : e2RoundedMul e2GridScale 47 e2LocalRow303 e2MarkRow302 = e2MarkRow303 := by decide +kernel

private theorem e2MarkRow303_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix303 = e2MarkRow303 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 1999 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix302) = _
  rw [e2MarkRow302_exact, e2LocalRow303_checked, e2MarkRow303_checked]

private def e2PrimePrefix304 : List ℕ := 2003 :: e2PrimePrefix303

private def e2LocalRow304 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435388 else 0)) else (if i.val < 4 then 66 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow304_checked : e2LocalRoundedPrime e2GridScale 47 2003 3 = e2LocalRow304 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow304 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184642949 else 0)) else (if i.val < 4 then 62192648 else (if i.val < 5 then 0 else 9292329))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976692 else 0)) else (if i.val < 10 then 7393859 else (if i.val < 11 then 0 else 112550)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27604 else 0)) else (if i.val < 16 then 1729268 else (if i.val < 17 then 0 else 1440))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 135 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82015 else 0)) else (if i.val < 28 then 415674 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27249)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow304_checked : e2RoundedMul e2GridScale 47 e2LocalRow304 e2MarkRow303 = e2MarkRow304 := by decide +kernel

private theorem e2MarkRow304_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix304 = e2MarkRow304 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 2003 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix303) = _
  rw [e2MarkRow303_exact, e2LocalRow304_checked, e2MarkRow304_checked]

private def e2PrimePrefix305 : List ℕ := 2011 :: e2PrimePrefix304

private def e2LocalRow305 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435389 else 0)) else (if i.val < 4 then 66 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow305_checked : e2LocalRoundedPrime e2GridScale 47 2011 3 = e2LocalRow305 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow305 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184642902 else 0)) else (if i.val < 4 then 62192677 else (if i.val < 5 then 0 else 9292326))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976691 else 0)) else (if i.val < 10 then 7393872 else (if i.val < 11 then 0 else 112549)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27603 else 0)) else (if i.val < 16 then 1729269 else (if i.val < 17 then 0 else 1439))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 134 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82014 else 0)) else (if i.val < 28 then 415675 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27248)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow305_checked : e2RoundedMul e2GridScale 47 e2LocalRow305 e2MarkRow304 = e2MarkRow305 := by decide +kernel

private theorem e2MarkRow305_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix305 = e2MarkRow305 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 2011 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix304) = _
  rw [e2MarkRow304_exact, e2LocalRow305_checked, e2MarkRow305_checked]

private def e2PrimePrefix306 : List ℕ := 2017 :: e2PrimePrefix305

private def e2LocalRow306 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435389 else 0)) else (if i.val < 4 then 65 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow306_checked : e2LocalRoundedPrime e2GridScale 47 2017 3 = e2LocalRow306 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow306 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184642855 else 0)) else (if i.val < 4 then 62192706 else (if i.val < 5 then 0 else 9292323))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976690 else 0)) else (if i.val < 10 then 7393885 else (if i.val < 11 then 0 else 112548)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27602 else 0)) else (if i.val < 16 then 1729270 else (if i.val < 17 then 0 else 1438))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 133 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82013 else 0)) else (if i.val < 28 then 415676 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27247)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow306_checked : e2RoundedMul e2GridScale 47 e2LocalRow306 e2MarkRow305 = e2MarkRow306 := by decide +kernel

private theorem e2MarkRow306_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix306 = e2MarkRow306 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 2017 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix305) = _
  rw [e2MarkRow305_exact, e2LocalRow306_checked, e2MarkRow306_checked]

private def e2PrimePrefix307 : List ℕ := 2027 :: e2PrimePrefix306

private def e2LocalRow307 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435390 else 0)) else (if i.val < 4 then 65 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow307_checked : e2LocalRoundedPrime e2GridScale 47 2027 3 = e2LocalRow307 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow307 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184642809 else 0)) else (if i.val < 4 then 62192735 else (if i.val < 5 then 0 else 9292320))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976689 else 0)) else (if i.val < 10 then 7393898 else (if i.val < 11 then 0 else 112547)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27601 else 0)) else (if i.val < 16 then 1729271 else (if i.val < 17 then 0 else 1437))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 132 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82012 else 0)) else (if i.val < 28 then 415677 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27246)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow307_checked : e2RoundedMul e2GridScale 47 e2LocalRow307 e2MarkRow306 = e2MarkRow307 := by decide +kernel

private theorem e2MarkRow307_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix307 = e2MarkRow307 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 2027 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix306) = _
  rw [e2MarkRow306_exact, e2LocalRow307_checked, e2MarkRow307_checked]

private def e2PrimePrefix308 : List ℕ := 2029 :: e2PrimePrefix307

private def e2LocalRow308 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435390 else 0)) else (if i.val < 4 then 65 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow308_checked : e2LocalRoundedPrime e2GridScale 47 2029 3 = e2LocalRow308 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow308 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184642763 else 0)) else (if i.val < 4 then 62192764 else (if i.val < 5 then 0 else 9292317))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976688 else 0)) else (if i.val < 10 then 7393911 else (if i.val < 11 then 0 else 112546)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27600 else 0)) else (if i.val < 16 then 1729272 else (if i.val < 17 then 0 else 1436))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 131 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82011 else 0)) else (if i.val < 28 then 415678 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27245)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow308_checked : e2RoundedMul e2GridScale 47 e2LocalRow308 e2MarkRow307 = e2MarkRow308 := by decide +kernel

private theorem e2MarkRow308_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix308 = e2MarkRow308 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 2029 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix307) = _
  rw [e2MarkRow307_exact, e2LocalRow308_checked, e2MarkRow308_checked]

private def e2PrimePrefix309 : List ℕ := 2039 :: e2PrimePrefix308

private def e2LocalRow309 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 268435390 else 0)) else (if i.val < 4 then 64 else 0)) else 0) else 0) else 0)

private theorem e2LocalRow309_checked : e2LocalRoundedPrime e2GridScale 47 2039 3 = e2LocalRow309 := by
  funext u
  unfold e2LocalRoundedPrime
  have hv (v : Fin 3) : ordCompl[2] (v.val + 1) =
      e2OddMarkFast ⟨v.val, lt_of_lt_of_le v.isLt (by decide : 3 ≤ 64)⟩ :=
    (e2OddMarkTable_nat_eq _ _).trans (congrFun e2OddMarkFast_eq _)
  simp only [hv]
  revert u
  decide +kernel

private def e2MarkRow309 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184642717 else 0)) else (if i.val < 4 then 62192792 else (if i.val < 5 then 0 else 9292314))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976687 else 0)) else (if i.val < 10 then 7393924 else (if i.val < 11 then 0 else 112545)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27599 else 0)) else (if i.val < 16 then 1729273 else (if i.val < 17 then 0 else 1435))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 130 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82010 else 0)) else (if i.val < 28 then 415679 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27244)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2MarkRow309_checked : e2RoundedMul e2GridScale 47 e2LocalRow309 e2MarkRow308 = e2MarkRow309 := by decide +kernel

private theorem e2MarkRow309_exact :
    e2PrimeGridFold e2GridScale 47 e2PrimePrefix309 = e2MarkRow309 := by
  change e2RoundedMul e2GridScale 47 (e2LocalRoundedPrime e2GridScale 47 2039 3) (e2PrimeGridFold e2GridScale 47 e2PrimePrefix308) = _
  rw [e2MarkRow308_exact, e2LocalRow309_checked, e2MarkRow309_checked]

#check e2MarkRow309_exact

def e2MarkGrid : Fin 48 → ℕ := e2MarkRow309

theorem e2MarkGrid_fold : e2PrimeGridFold e2GridScale 47 e2PrimeList = e2MarkGrid := e2MarkRow309_exact

end LambertDigits.Certificates
