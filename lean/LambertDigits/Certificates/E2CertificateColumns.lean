import LambertDigits.Certificates.E2CertificatePrimes
import LambertDigits.Certificates.E2CalculationConvolutions
import LambertDigits.Certificates.ExpConstants

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

private def e2AddRow000 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 268435456 else 0) else 0) else 0) else 0) else 0)

private theorem e2AddRow000_exact : e2AddGrid e2GridScale 47 e2MarkGrid 0 = e2AddRow000 := by decide +kernel

private def e2AddRow001 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 184642717 else 0)) else (if i.val < 4 then 62192792 else (if i.val < 5 then 0 else 9292314))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 1976687 else 0)) else (if i.val < 10 then 7393924 else (if i.val < 11 then 0 else 112545)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 27599 else 0)) else (if i.val < 16 then 1729273 else (if i.val < 17 then 0 else 1435))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 130 else 0)) else (if i.val < 22 then 342658 else 0)))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 82010 else 0)) else (if i.val < 28 then 415679 else 0)) else (if i.val < 33 then 0 else (if i.val < 34 then 18661 else (if i.val < 35 then 0 else 27244)))) else (if i.val < 42 then (if i.val < 39 then 0 else (if i.val < 40 then 4561 else 0)) else (if i.val < 45 then 0 else (if i.val < 46 then 110459 else 0)))))

private theorem e2AddRow001_checked : e2RoundedAdd e2GridScale 47 e2MarkGrid e2AddRow000 = e2AddRow001 := by decide +kernel

private theorem e2AddRow001_exact : e2AddGrid e2GridScale 47 e2MarkGrid 1 = e2AddRow001 := by
  rw [e2AddGrid, e2AddRow000_exact, e2AddRow001_checked]

private def e2AddRow002 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 0 else (if i.val < 2 then 0 else 127006072)) else (if i.val < 4 then 0 else (if i.val < 5 then 85558340 else 0))) else (if i.val < 9 then (if i.val < 7 then 27192605 else (if i.val < 8 then 0 else 7025121)) else (if i.val < 10 then 0 else (if i.val < 11 then 11409397 else 0)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 3717820 else (if i.val < 14 then 0 else 616578)) else (if i.val < 16 then 0 else (if i.val < 17 then 2508427 else 0))) else (if i.val < 21 then (if i.val < 19 then 1010501 else (if i.val < 20 then 0 else 127173)) else (if i.val < 22 then 0 else (if i.val < 23 then 498588 else 0))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 254095 else (if i.val < 26 then 0 else 138077)) else (if i.val < 28 then 0 else (if i.val < 29 then 615259 else 0))) else (if i.val < 33 then (if i.val < 31 then 228309 else (if i.val < 32 then 0 else 30292)) else (if i.val < 34 then 0 else (if i.val < 35 then 36383 else 0)))) else (if i.val < 42 then (if i.val < 39 then (if i.val < 37 then 73509 else (if i.val < 38 then 0 else 14285)) else (if i.val < 40 then 0 else (if i.val < 41 then 9577 else 0))) else (if i.val < 45 then (if i.val < 43 then 9336 else (if i.val < 44 then 0 else 1836)) else (if i.val < 46 then 0 else (if i.val < 47 then 152261 else 0))))))

private theorem e2AddRow002_checked : e2RoundedAdd e2GridScale 47 e2MarkGrid e2AddRow001 = e2AddRow002 := by decide +kernel

private theorem e2AddRow002_exact : e2AddGrid e2GridScale 47 e2MarkGrid 2 = e2AddRow002 := by
  rw [e2AddGrid, e2AddRow001_exact, e2AddRow002_checked]

private def e2AddRow003 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then 0 else (if i.val < 4 then 87360837 else (if i.val < 5 then 0 else 88276664))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 42923572 else 0)) else (if i.val < 10 then 15029339 else (if i.val < 11 then 0 else 14545215)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 8054030 else 0)) else (if i.val < 16 then 2530101 else (if i.val < 17 then 0 else 3112862))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 2196816 else 0)) else (if i.val < 22 then 696574 else (if i.val < 23 then 0 else 653149))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 554637 else 0)) else (if i.val < 28 then 298518 else (if i.val < 29 then 0 else 707622))) else (if i.val < 33 then (if i.val < 31 then 0 else (if i.val < 32 then 491655 else 0)) else (if i.val < 34 then 158792 else (if i.val < 35 then 0 else 73245)))) else (if i.val < 42 then (if i.val < 39 then (if i.val < 37 then 0 else (if i.val < 38 then 122809 else 0)) else (if i.val < 40 then 54349 else (if i.val < 41 then 0 else 21883))) else (if i.val < 45 then (if i.val < 43 then 0 else (if i.val < 44 then 22468 else 0)) else (if i.val < 46 then 11186 else (if i.val < 47 then 0 else 159503))))))

private theorem e2AddRow003_checked : e2RoundedAdd e2GridScale 47 e2MarkGrid e2AddRow002 = e2AddRow003 := by decide +kernel

private theorem e2AddRow003_exact : e2AddGrid e2GridScale 47 e2MarkGrid 3 = e2AddRow003 := by
  rw [e2AddGrid, e2AddRow002_exact, e2AddRow003_checked]

private def e2AddRow004 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then 0 else (if i.val < 4 then 0 else (if i.val < 5 then 60090952 else 0))) else (if i.val < 9 then (if i.val < 7 then 80961203 else (if i.val < 8 then 0 else 53001498)) else (if i.val < 10 then 0 else (if i.val < 11 then 23981833 else 0)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 18029207 else (if i.val < 14 then 0 else 12214378)) else (if i.val < 16 then 0 else (if i.val < 17 then 5448811 else 0))) else (if i.val < 21 then (if i.val < 19 then 4117105 else (if i.val < 20 then 0 else 3359677)) else (if i.val < 22 then 0 else (if i.val < 23 then 1621013 else 0))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 992792 else (if i.val < 26 then 0 else 867239)) else (if i.val < 28 then 0 else (if i.val < 29 then 557102 else 0))) else (if i.val < 33 then (if i.val < 31 then 798119 else (if i.val < 32 then 0 else 723506)) else (if i.val < 34 then 0 else (if i.val < 35 then 360961 else 0)))) else (if i.val < 42 then (if i.val < 39 then (if i.val < 37 then 159444 else (if i.val < 38 then 0 else 178407)) else (if i.val < 40 then 0 else (if i.val < 41 then 114980 else 0))) else (if i.val < 45 then (if i.val < 43 then 51657 else (if i.val < 44 then 0 else 40366)) else (if i.val < 46 then 0 else (if i.val < 47 then 27746 else 0))))))

private theorem e2AddRow004_checked : e2RoundedAdd e2GridScale 47 e2MarkGrid e2AddRow003 = e2AddRow004 := by decide +kernel

private theorem e2AddRow004_exact : e2AddGrid e2GridScale 47 e2MarkGrid 4 = e2AddRow004 := by
  rw [e2AddGrid, e2AddRow003_exact, e2AddRow004_checked]

private def e2AddRow005 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then 0 else (if i.val < 4 then 0 else (if i.val < 5 then 0 else 41333424))) else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 69611223 else 0)) else (if i.val < 10 then 57294696 else (if i.val < 11 then 0 else 32020657)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 22043691 else 0)) else (if i.val < 16 then 16054439 else (if i.val < 17 then 0 else 8878582))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 5728159 else 0)) else (if i.val < 22 then 4577371 else (if i.val < 23 then 0 else 2764408))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 1593654 else 0)) else (if i.val < 28 then 1243988 else (if i.val < 29 then 0 else 890067))) else (if i.val < 33 then (if i.val < 31 then 0 else (if i.val < 32 then 945445 else 0)) else (if i.val < 34 then 927752 else (if i.val < 35 then 0 else 598773)))) else (if i.val < 42 then (if i.val < 39 then (if i.val < 37 then 0 else (if i.val < 38 then 304276 else 0)) else (if i.val < 40 then 254825 else (if i.val < 41 then 0 else 191283))) else (if i.val < 45 then (if i.val < 43 then 0 else (if i.val < 44 then 103275 else 0)) else (if i.val < 46 then 68522 else (if i.val < 47 then 0 else 51139))))))

private theorem e2AddRow005_checked : e2RoundedAdd e2GridScale 47 e2MarkGrid e2AddRow004 = e2AddRow005 := by decide +kernel

private theorem e2AddRow005_exact : e2AddGrid e2GridScale 47 e2MarkGrid 5 = e2AddRow005 := by
  rw [e2AddGrid, e2AddRow004_exact, e2AddRow005_checked]

private def e2AddRow006 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then 0 else (if i.val < 9 then (if i.val < 7 then 28431101 else (if i.val < 8 then 0 else 57458305)) else (if i.val < 10 then 0 else (if i.val < 11 then 56968807 else 0)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 38013796 else (if i.val < 14 then 0 else 26215900)) else (if i.val < 16 then 0 else (if i.val < 17 then 19615313 else 0))) else (if i.val < 21 then (if i.val < 19 then 12437162 else (if i.val < 20 then 0 else 7894663)) else (if i.val < 22 then 0 else (if i.val < 23 then 5976394 else 0))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 4049907 else (if i.val < 26 then 0 else 2450234)) else (if i.val < 28 then 0 else (if i.val < 29 then 1748519 else 0))) else (if i.val < 33 then (if i.val < 31 then 1294685 else (if i.val < 32 then 0 else 1173428)) else (if i.val < 34 then 0 else (if i.val < 35 then 1133090 else 0)))) else (if i.val < 42 then (if i.val < 39 then (if i.val < 37 then 849832 else (if i.val < 38 then 0 else 500664)) else (if i.val < 40 then 0 else (if i.val < 41 then 365549 else 0))) else (if i.val < 45 then (if i.val < 43 then 284085 else (if i.val < 44 then 0 else 176907)) else (if i.val < 46 then 0 else (if i.val < 47 then 112649 else 0))))))

private theorem e2AddRow006_checked : e2RoundedAdd e2GridScale 47 e2MarkGrid e2AddRow005 = e2AddRow006 := by decide +kernel

private theorem e2AddRow006_exact : e2AddGrid e2GridScale 47 e2MarkGrid 6 = e2AddRow006 := by
  rw [e2AddGrid, e2AddRow005_exact, e2AddRow006_checked]

private def e2AddRow007 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then 0 else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 19556268 else 0)) else (if i.val < 10 then 46109658 else (if i.val < 11 then 0 else 53482347)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 0 else (if i.val < 14 then 41544957 else 0)) else (if i.val < 16 then 30018112 else (if i.val < 17 then 0 else 22896202))) else (if i.val < 21 then (if i.val < 19 then 0 else (if i.val < 20 then 15883090 else 0)) else (if i.val < 22 then 10443924 else (if i.val < 23 then 0 else 7629107))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 0 else (if i.val < 26 then 5457747 else 0)) else (if i.val < 28 then 3523718 else (if i.val < 29 then 0 else 2421748))) else (if i.val < 33 then (if i.val < 31 then 0 else (if i.val < 32 then 1787428 else 0)) else (if i.val < 34 then 1490884 else (if i.val < 35 then 0 else 1369535)))) else (if i.val < 42 then (if i.val < 39 then (if i.val < 37 then 0 else (if i.val < 38 then 1110254 else 0)) else (if i.val < 40 then 736638 else (if i.val < 41 then 0 else 517600))) else (if i.val < 45 then (if i.val < 43 then 0 else (if i.val < 44 then 398398 else 0)) else (if i.val < 46 then 271947 else (if i.val < 47 then 0 else 176664))))))

private theorem e2AddRow007_checked : e2RoundedAdd e2GridScale 47 e2MarkGrid e2AddRow006 = e2AddRow007 := by decide +kernel

private theorem e2AddRow007_exact : e2AddGrid e2GridScale 47 e2MarkGrid 7 = e2AddRow007 := by
  rw [e2AddGrid, e2AddRow006_exact, e2AddRow007_checked]

private def e2AddRow008 : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then 0 else (if i.val < 9 then (if i.val < 7 then 0 else (if i.val < 8 then 0 else 13451734)) else (if i.val < 10 then 0 else (if i.val < 11 then 36247340 else 0)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 48147653 else (if i.val < 14 then 0 else 42707891)) else (if i.val < 16 then 0 else (if i.val < 17 then 33002865 else 0))) else (if i.val < 21 then (if i.val < 19 then 25814123 else (if i.val < 20 then 0 else 19069419)) else (if i.val < 22 then 0 else (if i.val < 23 then 13174837 else 0))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 9532692 else (if i.val < 26 then 0 else 6992462)) else (if i.val < 28 then 0 else (if i.val < 29 then 4772349 else 0))) else (if i.val < 33 then (if i.val < 31 then 3276468 else (if i.val < 32 then 0 else 2390807)) else (if i.val < 34 then 0 else (if i.val < 35 then 1903866 else 0)))) else (if i.val < 42 then (if i.val < 39 then (if i.val < 37 then 1660723 else (if i.val < 38 then 0 else 1388452)) else (if i.val < 40 then 0 else (if i.val < 41 then 1003267 else 0))) else (if i.val < 45 then (if i.val < 43 then 712014 else (if i.val < 44 then 0 else 540232)) else (if i.val < 46 then 0 else (if i.val < 47 then 388942 else 0))))))

private theorem e2AddRow008_checked : e2RoundedAdd e2GridScale 47 e2MarkGrid e2AddRow007 = e2AddRow008 := by decide +kernel

private theorem e2AddRow008_exact : e2AddGrid e2GridScale 47 e2MarkGrid 8 = e2AddRow008 := by
  rw [e2AddGrid, e2AddRow007_exact, e2AddRow008_checked]

def e2ColumnGrid : Fin 48 → ℕ := fun i => (if i.val < 24 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then 98751885 else (if i.val < 2 then 67926259 else 23361461)) else (if i.val < 4 then 28235824 else (if i.val < 5 then 16658669 else 8957693))) else (if i.val < 9 then (if i.val < 7 then 6257324 else (if i.val < 8 then 3573796 else 2134100)) else (if i.val < 10 then 3820580 else (if i.val < 11 then 2495678 else 1035283)))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then 980072 else (if i.val < 14 then 574581 else 314421)) else (if i.val < 16 then 842699 else (if i.val < 17 then 555243 else 220275))) else (if i.val < 21 then (if i.val < 19 then 255568 else (if i.val < 20 then 153459 else 79096)) else (if i.val < 22 then 183559 else (if i.val < 23 then 119730 else 49076))))) else (if i.val < 36 then (if i.val < 30 then (if i.val < 27 then (if i.val < 25 then 64110 else (if i.val < 26 then 69458 else 40004)) else (if i.val < 28 then 175292 else (if i.val < 29 then 122645 else 46290))) else (if i.val < 33 then (if i.val < 31 then 54918 else (if i.val < 32 then 33172 else 17281)) else (if i.val < 34 then 19552 else (if i.val < 35 then 12819 else 16446)))) else (if i.val < 42 then (if i.val < 39 then (if i.val < 37 then 16414 else (if i.val < 38 then 8542 else 5628)) else (if i.val < 40 then 5843 else (if i.val < 41 then 3718 else 1964))) else (if i.val < 45 then (if i.val < 43 then 2659 else (if i.val < 44 then 1722 else 1049)) else (if i.val < 46 then 41549 else (if i.val < 47 then 28491 else 9947))))))

def e2PoissonExpNumerator : ℕ := 367879441171442321595523

def e2PoissonExpDenominator : ℕ := 10^24

theorem e2ColumnGrid_mix :
    e2ColumnMixGrid e2GridScale 47 8 e2PoissonExpNumerator e2PoissonExpDenominator e2MarkGrid = e2ColumnGrid := by
  funext n
  unfold e2ColumnMixGrid
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [e2AddRow000_exact, e2AddRow001_exact, e2AddRow002_exact, e2AddRow003_exact, e2AddRow004_exact, e2AddRow005_exact, e2AddRow006_exact, e2AddRow007_exact, e2AddRow008_exact]
  revert n
  decide +kernel

end LambertDigits.Certificates
