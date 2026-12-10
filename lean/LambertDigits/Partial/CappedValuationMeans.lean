import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.FiniteModel
import LambertDigits.Arithmetic.Model.Deletion
import LambertDigits.Resonance.ZeroBlocks.SupportDensityArithmetic
import LambertDigits.Collision.MarksAutocorrelation

/-! # Exact finite means of actual capped prime valuations

The cap k is represented by cappedValuation p (k+1), including the zero
residue. Its final atom has mass p^(-k), so it includes every valuation
at least k. The CRT application is a finite identity.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Partial
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the actual finite
valuation never exceeds its retained cap, including the zero residue.
-/
theorem cappedValuationLeCap {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n ≤ k := by
  by_cases hn : n = 0
  · simp [hn]
  · simpa only [LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_min hp hn,
      Nat.add_sub_cancel] using min_le_right (n.factorization p) k

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the retained valuation
threshold is exactly prime-power divisibility, also at residue zero.
-/
theorem ltCappedValuationIff {p : ℕ} (hp : p.Prime) {k i : ℕ}
    (hi : i < k) (n : ℕ) :
    i < LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n ↔ p ^ (i + 1) ∣ n := by
  by_cases hn : n = 0
  · simp [hn, hi]
  · rw [LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_min hp hn, Nat.add_sub_cancel,
      lt_min_iff, hp.pow_dvd_iff_le_factorization hn]
    omega

/-- Paper: eq:gaussian-unit-mass (Equation G.6), an arbitrary actual
local valuation test is a finite telescoping sum of divisibility tests.
-/
theorem cappedValuationTelescoping {p : ℕ} (hp : p.Prime) (k n : ℕ)
    (f : ℕ → ℝ) :
    f (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n) =
      f 0 + ∑ i ∈ range k, if p ^ (i + 1) ∣ n then f (i + 1) - f i else 0 := by
  let v := LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n
  have hv : v ≤ k := cappedValuationLeCap hp k n
  have hs : ∑ i ∈ range k, (if p ^ (i + 1) ∣ n then f (i + 1) - f i else 0) =
      ∑ i ∈ range v, (f (i + 1) - f i) := by
    calc
      _ = ∑ i ∈ range k, if i < v then f (i + 1) - f i else 0 := by
        apply sum_congr rfl
        intro i hi
        simp only [← ltCappedValuationIff hp (mem_range.mp hi) n, v]
      _ = ∑ i ∈ (range k).filter (fun i => i < v), (f (i + 1) - f i) := by
        rw [sum_filter]
      _ = _ := by
        have he : (range k).filter (fun i => i < v) = range v := by
          ext i
          simp only [mem_filter, mem_range]
          omega
        rw [he]
  rw [hs, sum_range_sub]
  dsimp [v]
  ring

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the exact finite
geometric valuation weights, with the entire tail in the last atom.
-/
def cappedGeometricMean (x : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 - x) * ∑ v ∈ range k, f v * x ^ v + f k * x ^ k

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the finite geometric
mean is the corresponding telescoped divisibility mean.
-/
theorem cappedGeometricMeanTelescoping (x : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    f 0 + ∑ i ∈ range k, (f (i + 1) - f i) * x ^ (i + 1) =
      cappedGeometricMean x f k := by
  induction k with
  | zero => simp [cappedGeometricMean]
  | succ k ih =>
      rw [sum_range_succ, ← add_assoc, ih]
      simp only [cappedGeometricMean, sum_range_succ, pow_succ]
      ring

/-- Paper: eq:gaussian-unit-mass (Equation G.6), exact divisibility
mass in a complete positive multiple of the divisor.
-/
theorem residueAverageDivisibility {Q d : ℕ} (hQ : 0 < Q) (hd : 0 < d)
    (hdQ : d ∣ Q) (a : ℝ) :
    LambertDigits.Arithmetic.Model.residueAverage Q (fun n => if d ∣ n then a else 0) = a / d := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcount : (((range Q).filter (fun n => d ∣ n)).card : ℝ) * (d : ℝ) = Q := by
    rw [LambertDigits.Arithmetic.Model.range_dvd_card_of_dvd hd hdQ]
    exact_mod_cast Nat.div_mul_cancel hdQ
  unfold LambertDigits.Arithmetic.Model.residueAverage
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * a) hcount]

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the exact full-period
mean of every real local valuation observable, with the entire capped
tail of mass p^(-k) rather than the single valuation k.
-/
theorem cappedValuationMean {p : ℕ} (hp : p.Prime) (k : ℕ) (f : ℕ → ℝ) :
    LambertDigits.Arithmetic.Model.residueAverage (p ^ (k + 1))
      (fun n => f (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)) =
      cappedGeometricMean (p : ℝ)⁻¹ f k := by
  have hQ : 0 < p ^ (k + 1) := pow_pos hp.pos _
  have hQr : ((p ^ (k + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have he : LambertDigits.Arithmetic.Model.residueAverage (p ^ (k + 1))
      (fun n => f (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)) =
      f 0 + ∑ i ∈ range k, LambertDigits.Arithmetic.Model.residueAverage (p ^ (k + 1))
        (fun n => if p ^ (i + 1) ∣ n then f (i + 1) - f i else 0) := by
    simp_rw [cappedValuationTelescoping hp k]
    unfold LambertDigits.Arithmetic.Model.residueAverage
    rw [sum_add_distrib, add_div, sum_comm, sum_div]
    simp only [sum_const, card_range, nsmul_eq_mul]
    simp only [← sum_div]
    field_simp
  rw [he]
  rw [← cappedGeometricMeanTelescoping]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hik : i < k := mem_range.mp hi
  rw [residueAverageDivisibility hQ (pow_pos hp.pos _)
    (pow_dvd_pow p (by omega : i + 1 ≤ k + 1))]
  simp only [Nat.cast_pow, div_eq_mul_inv, inv_pow]

/-- Paper: eq:gaussian-unit-mass (Equation G.6), the literal residue
average is the uniform finite mean on the same ZMod space.
-/
theorem residueAverageZMod {Q : ℕ} [NeZero Q] (f : ℕ → ℝ) :
    LambertDigits.Arithmetic.Model.residueAverage Q f =
      LambertDigits.Averages.uniformMean (fun a : ZMod Q => f a.val) := by
  unfold LambertDigits.Arithmetic.Model.residueAverage LambertDigits.Averages.uniformMean
  simp only [ZMod.card]
  congr 1
  rw [LambertDigits.Collision.sum_zmod_eq_sum_fin]
  calc
    _ = ∑ a : Fin Q, f a.val := (Fin.sum_univ_eq_sum_range f Q).symm
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]

/-- Paper: eq:gaussian-unit-mass (Equation G.6), periodic local means
factor through an actual ring equivalence of the finite residue spaces.
-/
theorem residueAverageRingEquivProduct {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) {Q : ℕ} (hQ : 0 < Q)
    (e : ZMod Q ≃+* ∀ i, ZMod (q i))
    (f : ι → ℕ → ℝ)
    (hperiod : ∀ i m n, Nat.ModEq (q i) m n → f i m = f i n) :
    LambertDigits.Arithmetic.Model.residueAverage Q (fun n => ∏ i, f i n) =
      ∏ i, LambertDigits.Arithmetic.Model.residueAverage (q i) (f i) := by
  letI : ∀ i, NeZero (q i) := fun i => ⟨(hq i).ne'⟩
  letI : NeZero Q := ⟨hQ.ne'⟩
  rw [residueAverageZMod]
  calc
    _ = LambertDigits.Averages.uniformMean
        (fun a : ZMod Q => ∏ i, f i (e a i).val) := by
      apply congrArg LambertDigits.Averages.uniformMean
      funext a
      apply prod_congr rfl
      intro i hi
      have hc : e a i = (a.val : ZMod (q i)) := by
        calc
          _ = e (a.val : ZMod Q) i :=
            congrArg (fun z => e z i) (ZMod.natCast_zmod_val a).symm
          _ = (a.val : ∀ i, ZMod (q i)) i := congrFun (map_natCast e a.val) i
          _ = _ := rfl
      have hm : Nat.ModEq (q i) (e a i).val a.val :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp
          ((ZMod.natCast_zmod_val (e a i)).trans hc)
      exact hperiod i _ _ hm.symm
    _ = LambertDigits.Averages.uniformMean
        (fun a : ∀ i, ZMod (q i) => ∏ i, f i (a i).val) :=
      LambertDigits.Averages.uniformMean_equiv e.toEquiv
        (fun a : ∀ i, ZMod (q i) => ∏ i, f i (a i).val)
    _ = ∏ i, LambertDigits.Averages.uniformMean (fun a : ZMod (q i) => f i a.val) :=
      LambertDigits.Averages.uniformMean_pi_prod
        (fun i (a : ZMod (q i)) => f i a.val)
    _ = _ := by
      apply prod_congr rfl
      intro i hi
      exact (residueAverageZMod (f i)).symm

/-- Paper: eq:gaussian-unit-mass (Equation G.6), actual periodic
observables on pairwise coprime coordinate moduli factor exactly over
one complete product period. This is the finite CRT, with no
probabilistic independence assumption.
-/
theorem residueAverageCoprimeProduct {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (f : ι → ℕ → ℝ)
    (hperiod : ∀ i m n, Nat.ModEq (q i) m n → f i m = f i n) :
    LambertDigits.Arithmetic.Model.residueAverage (∏ i, q i) (fun n => ∏ i, f i n) =
      ∏ i, LambertDigits.Arithmetic.Model.residueAverage (q i) (f i) :=
  residueAverageRingEquivProduct q hq (prod_pos (fun i _ => hq i))
    (ZMod.prodEquivPi q hcop) f hperiod

end LambertDigits.Partial
