import LambertDigits.Binary.PureDensities

/-!
# The exact change of columns for pure local coefficients

The integer coordinate of a column and a subcell is `ρ - r*j`.
Adding `Δ(T)` is an honest equivalence on the full bilateral index set.
It preserves the type and transforms both the jump and its congruence rate.
-/

noncomputable section

open scoped NNReal

namespace LambertDigits.Binary

/-- The bilateral column coordinate, with the sign used by the jumps. -/
def columnCoordinateEquiv {r : ℕ} (hr : 1 ≤ r) : (ℤ × Fin r) ≃ ℤ := by
  letI : NeZero r := ⟨by omega⟩
  exact (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl (Fin r))).trans
    (Int.divModEquiv r).symm

theorem columnCoordinateEquiv_apply {r : ℕ} (hr : 1 ≤ r) (p : ℤ × Fin r) :
    columnCoordinateEquiv hr p = (p.2.val : ℤ) - (r : ℤ) * p.1 := by
  change -p.1 * (r : ℤ) + (p.2.val : ℤ) = _
  ring

def proxyCoordinateEquiv {r : ℕ} (hr : 1 ≤ r) : ProxyIndex r ≃ ℤ × LocalType :=
  (Equiv.prodAssoc ℤ (Fin r) LocalType).symm.trans
    (Equiv.prodCongr (columnCoordinateEquiv hr) (Equiv.refl LocalType))

theorem proxyCoordinateEquiv_apply {r : ℕ} (hr : 1 ≤ r) (i : ProxyIndex r) :
    proxyCoordinateEquiv hr i = ((i.2.1.val : ℤ) - (r : ℤ) * i.1, i.2.2) := by
  exact Prod.ext (columnCoordinateEquiv_apply hr (i.1, i.2.1)) rfl

def pureCoordinateShift {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) : (ℤ × LocalType) ≃ (ℤ × LocalType) where
  toFun i := (i.1 + typePureDelta s i.2, i.2)
  invFun i := (i.1 - typePureDelta s i.2, i.2)
  left_inv i := by simp
  right_inv i := by simp

/-- The complete, invertible change to pure columns; no indices are discarded. -/
def pureRelabelEquiv {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hr : 1 ≤ r) : ProxyIndex r ≃ ProxyIndex r :=
  (proxyCoordinateEquiv hr).trans
    ((pureCoordinateShift s).trans (proxyCoordinateEquiv hr).symm)

theorem pureRelabelEquiv_type {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hr : 1 ≤ r) (i : ProxyIndex r) :
    (pureRelabelEquiv s hr i).2.2 = i.2.2 := rfl

theorem pureRelabelEquiv_symm_type {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hr : 1 ≤ r) (i : ProxyIndex r) :
    ((pureRelabelEquiv s hr).symm i).2.2 = i.2.2 := rfl

theorem pureRelabelEquiv_coordinate {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hr : 1 ≤ r) (i : ProxyIndex r) :
    ((pureRelabelEquiv s hr i).2.1.val : ℤ) - (r : ℤ) * (pureRelabelEquiv s hr i).1 =
      ((i.2.1.val : ℤ) - (r : ℤ) * i.1) + typePureDelta s i.2.2 := by
  have h := (proxyCoordinateEquiv hr).apply_symm_apply
    (pureCoordinateShift s (proxyCoordinateEquiv hr i))
  have hfst := congrArg Prod.fst h
  change (proxyCoordinateEquiv hr (pureRelabelEquiv s hr i)).1 =
    (pureCoordinateShift s (proxyCoordinateEquiv hr i)).1 at hfst
  simpa [proxyCoordinateEquiv_apply, pureCoordinateShift] using hfst

def typePureJump {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (i : ProxyIndex r) : ℝ :=
  (typePureUnit s i.2.2 : ℝ) * (c : ℝ) ^ i.2.1.val *
    ((c ^ r : ℕ) : ℝ) ^ (-i.1)

def typePureRate {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (ψ : ℕ) (i : ProxyIndex r) : ℝ≥0 :=
  if Int.ModEq (t : ℤ) ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1))
      (typePureDelta s i.2.2 - (r : ℤ) * i.2.2.2) then
    Real.toNNReal ((t : ℝ) / r * typeDensity d (phasePeriod r t) i.2.2)
  else 0

theorem baseJump_eq_coordinate {c r : ℕ} (hc : 2 ≤ c) (j : ℤ) (ρ : Fin r) :
    (c : ℝ) ^ ρ.val * ((c ^ r : ℕ) : ℝ) ^ (-j) =
      (c : ℝ) ^ ((ρ.val : ℤ) - (r : ℤ) * j) := by
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hp : ((c ^ r : ℕ) : ℝ) ^ (-j) = (c : ℝ) ^ ((r : ℤ) * (-j)) := by
    rw [Nat.cast_pow, zpow_mul, zpow_natCast]
  rw [hp, ← zpow_natCast (c : ℝ) ρ.val, ← zpow_add₀ hc0]
  congr 1
  ring

theorem proxyJump_eq_weight_coordinate {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (i : ProxyIndex r) :
    proxyJump d i = (typeWeight d i.2.2 : ℝ) *
      (c : ℝ) ^ ((i.2.1.val : ℤ) - (r : ℤ) * i.1) := by
  rw [← baseJump_eq_coordinate hc]
  unfold proxyJump
  ring

theorem typePureJump_eq_coordinate {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (i : ProxyIndex r) :
    typePureJump s i = (typePureUnit s i.2.2 : ℝ) *
      (c : ℝ) ^ ((i.2.1.val : ℤ) - (r : ℤ) * i.1) := by
  rw [← baseJump_eq_coordinate hc]
  unfold typePureJump
  ring

/-- Pointwise equality of jumps on every arithmetically possible type. -/
theorem proxyJump_eq_typePureJump_relabel {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (i : ProxyIndex r)
    (hprime : ∀ p ∈ i.2.2.1.support, Nat.Prime p) :
    proxyJump d i = typePureJump s (pureRelabelEquiv s hr i) := by
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hW := congrArg (fun x : ℚ => (x : ℝ))
    (typeWeight_eq_power_mul_pureUnit s hc i.2.2 hprime)
  push_cast at hW
  rw [proxyJump_eq_weight_coordinate d hc, typePureJump_eq_coordinate s hc,
    pureRelabelEquiv_type, pureRelabelEquiv_coordinate, hW, zpow_add₀ hc0]
  ring

/-- Congruence rates are exactly preserved by the bilateral column shift. -/
theorem proxyRate_eq_typePureRate_relabel {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hr : 1 ≤ r) (ψ : ℕ) (i : ProxyIndex r) :
    proxyRate d ψ i = typePureRate s ψ (pureRelabelEquiv s hr i) := by
  have hcoord := pureRelabelEquiv_coordinate s hr i
  have hdiff : (typePureDelta s i.2.2 - (r : ℤ) * i.2.2.2) -
      (((pureRelabelEquiv s hr i).2.1.val : ℤ) -
        (r : ℤ) * ((ψ : ℤ) + (pureRelabelEquiv s hr i).1)) =
      (-(r : ℤ) * i.2.2.2) - ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1)) := by
    nlinarith
  have hmod : Int.ModEq (t : ℤ)
      (((pureRelabelEquiv s hr i).2.1.val : ℤ) -
        (r : ℤ) * ((ψ : ℤ) + (pureRelabelEquiv s hr i).1))
      (typePureDelta s i.2.2 - (r : ℤ) * i.2.2.2) ↔
      Int.ModEq (t : ℤ) ((i.2.1.val : ℤ) - (r : ℤ) * ((ψ : ℤ) + i.1))
        (-(r : ℤ) * i.2.2.2) := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, hdiff]
  simp only [proxyRate, typePureRate, pureRelabelEquiv_type, hmod]

#print axioms pureRelabelEquiv_coordinate
#print axioms proxyJump_eq_typePureJump_relabel
#print axioms proxyRate_eq_typePureRate_relabel

end LambertDigits.Binary
