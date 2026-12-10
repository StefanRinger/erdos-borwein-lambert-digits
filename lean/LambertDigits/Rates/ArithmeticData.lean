import LambertDigits.Rates.ArithmeticModel
import LambertDigits.Normality.Divergence.Exponential.PaperSelection

/-!
# Actual finite arithmetic code at the optimized scales

The geometric constructor is immediately completed by the existing
finite remainder encoding. The selected data then update only the pivot
function. Every coefficient, exceptional factor and source coordinate
retains its actual arithmetic value.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Normality.Divergence.Exponential
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Rates.Arithmetic

variable {a : ℕ}

/-- The literal common far-tail event at the optimized dilation cutoff. -/
def tailEvent (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B Y n : ℕ) : Prop :=
  ∃ r : ↥(Ioc (D d Y / 2) (D d Y)),
    1 / (B : ℝ) ^ ell d Y ≤
      |signedSeriesFarTail d.coeff B (ceilIndex r n) (J d B Y)|

private def geometricData (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B : ℕ)
    (theta : ℕ → ℝ) : ModelData d where
  D := D d
  L := ell d
  J := J d B
  Q := Q d
  w := w d
  z := z d
  remainderSize := fun _ _ => 1
  remainder := fun _ _ _ => 0
  coefficient := fun _ _ _ _ _ => 0
  site := fun Y s r j => ⟨ceilingSourceOffset r s j, by
    have hr := mem_Ioc.mp r.2
    have hj := (mem_Ioc.mp j.2).2
    exact (ceilingSourceOffset_lt (by omega : 0 < (r : ℕ)) hr.2 hj s).trans
      (Nat.lt_succ_self _)⟩
  site_eq := by
    intro Y s r j
    have hr := mem_Ioc.mp r.2
    have h := mul_ceilIndex_eq_residueOffset (by omega : 0 < (r : ℕ))
      (Nat.ModEq.refl s)
    have he : ceilIndex (r : ℕ) s * (r : ℕ) - s = ceilingResidueOffset r s := by
      rw [Nat.mul_comm, h]
      omega
    change ceilingSourceOffset r s j = _
    rw [he]
    unfold ceilingSourceOffset
    omega
  pivotCounts := fun _ _ _ _ _ => ⟨0, Nat.zero_lt_succ _⟩
  theta := theta
  tailEvent := fun Y _ n => tailEvent d B Y n

/-- The genuine finite decoded remainder, with a neutral pivot selection. -/
def neutralData (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B : ℕ)
    (theta : ℕ → ℝ) : ModelData d :=
  (geometricData d B theta).withPaperRemainder (fun _ _ _ _ _ => 0)

/-- The actual retained-card selection on the same encoded arithmetic source. -/
def selectedData (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B : ℕ)
    (theta : ℕ → ℝ) (angle : ℝ) (vbar : ℕ → ℤ)
    (bottom gap : ℕ → ℕ) (reserve : ℕ → ℝ) : ModelData d :=
  { neutralData d B theta with
    pivotCounts := fun Y s v x =>
      (neutralData d B theta).actualPivotCounts Y s v angle
        (vbar Y) (bottom Y) (gap Y) (reserve Y) x }

/-- Parameter identifications only; this record contains no estimate. -/
structure HasOptimizedParameters {d : LambertDigits.Normality.Divergence.MStarDataDiv a}
    (C : ModelData d) (B : ℕ) : Prop where
  D_eq : C.D = D d
  L_eq : C.L = ell d
  J_eq : C.J = J d B
  Q_eq : C.Q = Q d
  w_eq : C.w = w d
  z_eq : C.z = z d

theorem neutralData_parameters (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B : ℕ)
    (theta : ℕ → ℝ) : HasOptimizedParameters (neutralData d B theta) B :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem selectedData_parameters (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B : ℕ)
    (theta : ℕ → ℝ) (angle : ℝ) (vbar : ℕ → ℤ)
    (bottom gap : ℕ → ℕ) (reserve : ℕ → ℝ) :
    HasOptimizedParameters (selectedData d B theta angle vbar bottom gap reserve) B :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem neutralData_mean (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B Y : ℕ)
    (theta : ℕ → ℝ) : (neutralData d B theta).mean Y = mu d Y := rfl

theorem selectedData_pivot (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B : ℕ)
    (theta : ℕ → ℝ) (angle : ℝ) (vbar : ℕ → ℤ)
    (bottom gap : ℕ → ℕ) (reserve : ℕ → ℝ) (Y s : ℕ)
    (v : (neutralData d B theta).Remainder Y s)
    (x : (neutralData d B theta).Source Y) :
    (selectedData d B theta angle vbar bottom gap reserve).pivotCounts Y s v x =
      (neutralData d B theta).actualPivotCounts Y s v angle
        (vbar Y) (bottom Y) (gap Y) (reserve Y) x := rfl

/-- The actual coefficient identity at every positive read site. -/
theorem neutralData_coefficient_identity (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (B : ℕ) (theta : ℕ → ℝ) : (neutralData d B theta).CoefficientIdentity := by
  filter_upwards [D_le_w_eventually d, exceptional_primes_small_eventually d]
    with Y hw hS
  intro s hs n hn r j
  let C := geometricData d B theta
  change (d.coeff (ceilIndex (r : ℕ) n + (j : ℕ)) : ℝ) =
    (a : ℝ) ^ C.counts Y n (C.site Y s r j) *
      ((C.paperDecodeSite Y s ((C.paperProtocol Y s).encode n)
        (C.site Y s r j)).expand (C.Q Y) s
          (C.site Y s r j : ℕ)).value d (r : ℕ)
  rw [C.paperDecodeSite_encode Y s n hn r j]
  have hr := mem_Ioc.mp r.2
  exact C.coeff_eq_count_mul_paperEcap Y s n r j hS hw
    (dvd_dilationCRTModulus (by omega) hr.2) (Q_pos d Y) hn

theorem selectedData_coefficient_identity (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (B : ℕ) (theta : ℕ → ℝ) (angle : ℝ) (vbar : ℕ → ℤ)
    (bottom gap : ℕ → ℕ) (reserve : ℕ → ℝ) :
    (selectedData d B theta angle vbar bottom gap reserve).CoefficientIdentity :=
  neutralData_coefficient_identity d B theta

/-- The literal complete count comparison of the actual encoded data. -/
theorem neutralData_model_bound (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) (theta : ℕ → ℝ) :
    ∀ᶠ Y in atTop, ∀ s : Fin (Q d Y),
      countableTV (apLaw ((neutralData d B theta).counts Y) (N d Y) (Q d Y) s.val)
        ((neutralData d B theta).reference Y) ≤ 4 / lambda d Y ^ (4 : ℕ) :=
  countModelTV_bound_eventually d hB

theorem selectedData_model_bound (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) (theta : ℕ → ℝ) (angle : ℝ) (vbar : ℕ → ℤ)
    (bottom gap : ℕ → ℕ) (reserve : ℕ → ℝ) :
    ∀ᶠ Y in atTop, ∀ s : Fin (Q d Y),
      countableTV (apLaw ((selectedData d B theta angle vbar bottom gap reserve).counts Y)
        (N d Y) (Q d Y) s.val)
        ((selectedData d B theta angle vbar bottom gap reserve).reference Y) ≤
          4 / lambda d Y ^ (4 : ℕ) :=
  countModelTV_bound_eventually d hB

/-- Outside the common exceptional event every actual row tail is small. -/
theorem tailEvent_good (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B Y n : ℕ)
    (hgood : ¬tailEvent d B Y n) (r : ↥(Ioc (D d Y / 2) (D d Y))) :
    |signedSeriesFarTail d.coeff B (ceilIndex r n) (J d B Y)| <
      1 / (B : ℝ) ^ ell d Y :=
  lt_of_not_ge (fun h => hgood ⟨r, h⟩)

#print axioms selectedData_coefficient_identity
#print axioms selectedData_model_bound

end LambertDigits.Rates.Arithmetic
