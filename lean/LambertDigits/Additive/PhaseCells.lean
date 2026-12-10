import LambertDigits.Arithmetic.Model.Array
import LambertDigits.Arithmetic.Model.Deletion

/-! # Exact cells in each additive target phase

The phase is the actual height, including the initial ceiling position.
The interval length is a multiple of the phase modulus, so every initial
class has exactly the same number of cells in each phase.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual target cells of one height phase in an initial residue class. -/
def phaseCells (ds : Finset ℕ) (x₀ ell a g : ℕ) (b : Fin g) :
    Finset (ℕ × ℕ) :=
  (LambertDigits.Arithmetic.Model.cells ds x₀ ell).filter fun dx =>
    (LambertDigits.Arithmetic.Model.coverIndex dx.1 a + dx.2) % g = b.val

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Membership records the dilation, the complete height interval and its phase. -/
theorem memPhaseCells (ds : Finset ℕ) (x₀ ell a g : ℕ) (b : Fin g)
    (d x : ℕ) :
    (d, x) ∈ phaseCells ds x₀ ell a g b ↔
      d ∈ ds ∧ x₀ < x ∧ x ≤ ell ∧
        (LambertDigits.Arithmetic.Model.coverIndex d a + x) % g = b.val := by
  simp only [phaseCells, LambertDigits.Arithmetic.Model.cells, mem_filter, mem_product, mem_Ioc]
  tauto

private theorem shiftedPhaseBlockCard (h x₀ m : ℕ) {g : ℕ}
    (_hg : 0 < g) (b : Fin g) :
    ((Ioc x₀ (x₀ + g * m)).filter fun x => (h + x) % g = b.val).card = m := by
  let F : ℕ → ℝ := fun n => if n % g = b.val then 1 else 0
  have hF : Function.Periodic F g := by
    intro n
    simp [F]
  have hFM : Function.Periodic F (g * m) := by
    simpa only [Nat.cast_id, Nat.mul_comm] using hF.nat_mul m
  have hinterval : Ioc x₀ (x₀ + g * m) = Ico (x₀ + 1) (x₀ + g * m + 1) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  have hsingle : (∑ n ∈ range g, F n) = 1 := by
    rw [sum_eq_single b.val]
    · simp [F, Nat.mod_eq_of_lt b.isLt]
    · intro n hn hne
      simp [F, Nat.mod_eq_of_lt (mem_range.mp hn), hne]
    · simp [b.isLt]
  have hcard :
      (((Ioc x₀ (x₀ + g * m)).filter fun x => (h + x) % g = b.val).card : ℝ) = m := by
    calc
      _ = ∑ x ∈ Ioc x₀ (x₀ + g * m), F (h + x) := by
        simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, F]
      _ = ∑ n ∈ range (g * m), F (n + (h + x₀ + 1)) := by
        rw [hinterval, sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_add_right, Nat.add_sub_cancel_left]
        apply sum_congr rfl
        intro n hn
        congr 1
        omega
      _ = ∑ n ∈ range (g * m), F n :=
        LambertDigits.Arithmetic.Model.sum_periodic_block (g * m) F hFM (h + x₀ + 1)
      _ = (m : ℝ) * ∑ n ∈ range g, F n :=
        LambertDigits.Arithmetic.Model.sum_periodic_multiple g F hF m
      _ = m := by rw [hsingle, mul_one]
  exact_mod_cast hcard

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A whole number of phase blocks has its exact phase cardinality, independently
of the initial residue class. -/
theorem phaseCellsCardBlock (ds : Finset ℕ) (x₀ a m : ℕ)
    {g : ℕ} (hg : 0 < g) (b : Fin g) :
    (phaseCells ds x₀ (x₀ + g * m) a g b).card = ds.card * m := by
  simp only [phaseCells, LambertDigits.Arithmetic.Model.cells, card_filter, sum_product]
  have hrow (d : ℕ) :
      (∑ x ∈ Ioc x₀ (x₀ + g * m),
        if (LambertDigits.Arithmetic.Model.coverIndex d a + x) % g = b.val then 1 else 0) = m := by
    simpa only [card_filter] using shiftedPhaseBlockCard (LambertDigits.Arithmetic.Model.coverIndex d a) x₀ m hg b
  simp only [hrow, sum_const, smul_eq_mul]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The exact normalization of a phase subfamily is the number of dilations times
the height length divided by the phase modulus. -/
theorem phaseCellsCard (ds : Finset ℕ) (x₀ ell a : ℕ)
    {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hgL : g ∣ ell - x₀)
    (b : Fin g) :
    (phaseCells ds x₀ ell a g b).card = ds.card * ((ell - x₀) / g) := by
  have hlen : x₀ + g * ((ell - x₀) / g) = ell := by
    rw [Nat.mul_div_cancel' hgL, Nat.add_sub_of_le hx]
  simpa only [hlen] using phaseCellsCardBlock ds x₀ a ((ell - x₀) / g) hg b

end LambertDigits.Additive
