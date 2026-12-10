import LambertDigits.Additive.NonlinearReadingLists
import LambertDigits.Additive.ColoredSourceDecomposition
import LambertDigits.Additive.PowerShiftDefinitions

/-! # Exact nonlinear landing at the actual ceiling-indexed source

Only Omega is decomposed additively.  The nonlinear map is applied after
that equality, retaining the original arithmetic window and capped rest.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The coloured Omega tail is exactly the number of actual distinct prime
divisors above the upper model-window endpoint. -/
theorem omegaLargePrimeCountEq (upper : ℝ) (n t : ℕ) :
    weightedLargePrimeCount omega upper n t=
      ((n+t).primeFactors.filter (fun p : ℕ => upper < (p : ℝ))).card := by
  unfold weightedLargePrimeCount
  calc
    _ = ∑ _p ∈ (n+t).primeFactors.filter (fun p : ℕ => upper < (p : ℝ)), 1 := by
      apply sum_congr rfl
      intro p hp
      exact omega_class.prime p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    _ = _ := by simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The actual nonlinear source value is obtained by applying the map to
the true window count, dependent arithmetic tail and fixed small part. -/
theorem nonlinearOmegaSourceValue (transform : ℕ → ℕ)
    (cap Q cutoff n a d j : ℕ) (upper : ℝ) (T primes : Finset ℕ) (t : Offset T)
    (hQ : Q ≠ 0) (hd : 0 < d) (hj : 1 ≤ j) (hdQ : d ∣ Q)
    (hmod : Nat.ModEq Q n a) (ht : sourceShift d a j=t.val)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hcap : ∀ p : ℕ, p.Prime → p ≤ cutoff →
      (n+t.val).factorization p ≤ Q.factorization p)
    (hsquare : ∀ p : ℕ, p.Prime → cutoff < p → ¬p^2 ∣ n+t.val)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper)
    (hrest : weightedLargePrimeCount omega upper n t.val ≤ cap) :
    transform (omega (coverIndex d n+j))=
      transform (weightedPrimeCounts omega T primes n t+
        cappedWeightedPrimeRest omega 1 cap upper n t.val+
          omega (Nat.gcd Q (a+t.val)/d)) := by
  have hw : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ omega p ≠ 0 := by
    intro p
    rw [hwindow p]
    constructor
    · rintro ⟨hp,hp0,hp1⟩
      exact ⟨hp,hp0,hp1,by simp [omega_class.prime p hp]⟩
    · rintro ⟨hp,hp0,hp1,_⟩
      exact ⟨hp,hp0,hp1⟩
  have h := coloredSourceDecomposition omega_class.additive 1 cap Q cutoff n a d j
    upper T primes t hQ hd hj hdQ hmod ht honly hcap hsquare hupper hw
    (by simpa only [one_mul] using hrest)
  apply congrArg transform
  omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The literal floor(Omega^alpha) value at the real incidence source has
the stated nonlinear model landing, without additivity of floor-power. -/
theorem powerOmegaSourceValue (alpha : ℝ)
    (cap Q cutoff n a d j : ℕ) (upper : ℝ) (T primes : Finset ℕ) (t : Offset T)
    (hQ : Q ≠ 0) (hd : 0 < d) (hj : 1 ≤ j) (hdQ : d ∣ Q)
    (hmod : Nat.ModEq Q n a) (ht : sourceShift d a j=t.val)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hcap : ∀ p : ℕ, p.Prime → p ≤ cutoff →
      (n+t.val).factorization p ≤ Q.factorization p)
    (hsquare : ∀ p : ℕ, p.Prime → cutoff < p → ¬p^2 ∣ n+t.val)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper)
    (hrest : weightedLargePrimeCount omega upper n t.val ≤ cap) :
    powerOmegaShift alpha (coverIndex d n+j)=
      powerValue alpha (weightedPrimeCounts omega T primes n t+
        cappedWeightedPrimeRest omega 1 cap upper n t.val+
          omega (Nat.gcd Q (a+t.val)/d)) :=
  nonlinearOmegaSourceValue (powerValue alpha) cap Q cutoff n a d j upper T primes t
    hQ hd hj hdQ hmod ht honly hcap hsquare hupper hwindow hrest

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
Literal arithmetic target lists read the true value at the same original
ceiling-indexed incidence; this definition is valid for any shift. -/
def nonlinearSourceTargets (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a n : ℕ) (read : ℕ → Prop) (t : ℕ) : Finset (ℕ×ℕ) :=
  rawTargetList ds x₀ ell L a
    (fun d v => w (coverIndex d n+positionsIndex d a v)) read t 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
Exact incidence source values give exact equality of the nonlinear model
list and the original arithmetic list, before any averaging. -/
theorem nonlinearTargetsEqSource (w transform : ℕ → ℕ) (ds : Finset ℕ)
    (hpos : ∀ d ∈ ds, 0 < d) (x₀ ell L a n : ℕ)
    (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (t y : ℕ)
    (hvalue : ∀ d ∈ ds, ∀ j, 1 ≤ j → j ≤ L → sourceShift d a j=t →
      w (coverIndex d n+j)=transform (y+κ d t)) :
    nonlinearRawTargets transform ds x₀ ell L a κ read t y=
      nonlinearSourceTargets w ds x₀ ell L a n read t := by
  ext dx
  rcases dx with ⟨d,x⟩
  rw [memNonlinearRawTargets]
  unfold nonlinearSourceTargets
  rw [mem_raw_target_list_iff]
  simp only [Nat.add_zero]
  constructor
  · rintro ⟨hr,hd,hx0,hxell,j,hj,hjL,ht,hx⟩
    refine ⟨hr,hd,hx0,hxell,j,hj,hjL,ht,?_⟩
    rw [positions_index_eq (hpos d hd) ht,hvalue d hd j hj hjL ht]
    exact hx
  · rintro ⟨hr,hd,hx0,hxell,j,hj,hjL,ht,hx⟩
    refine ⟨hr,hd,hx0,hxell,j,hj,hjL,ht,?_⟩
    rw [positions_index_eq (hpos d hd) ht,hvalue d hd j hj hjL ht] at hx
    exact hx

end LambertDigits.Additive
