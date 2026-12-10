import LambertDigits.Divisors.PolynomialDisplacement

/-! # One-sided returns and repeated initial digit blocks

The strictly positive actual displacement gives the one-sided return.
The block conclusion is expressed by all truncated radix prefixes,
so it retains the larger continuation and every digit of the block.
-/

noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical BigOperators Topology
namespace LambertDigits.Divisors

/-- Small actual displacements give infinitely many strict right returns. -/
theorem right_returns_of_small_displacements {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : CoefficientPolynomialBound c)
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0}) (hpos : ∀ a, 0 ≤ c a)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ H : ℕ,
      ∃ N : ℕ, H ≤ N ∧ thinMajorant B c N < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      1 ≤ N ∧ ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ z : ℤ,
        (B : ℝ)^N * lambertSeries B c = lambertSeries B c + δ + z := by
  intro ε hε
  apply frequently_atTop.mpr
  intro H
  obtain ⟨N,hN,hsmallN⟩ := hsmall ε hε (max H 1)
  have hN1 : 0 < N := (le_max_right H 1).trans hN
  have hD0 := thinDisplacement_pos_of_nonneg_tail hB hc hinf hN1
    (k := 0) (fun a ha => hpos a) (by intro a ha hak; omega)
  have hDε := (le_abs_self (thinDisplacement B c N)).trans
    (abs_thinDisplacement_le hB hc N)
  obtain ⟨z,hz⟩ := thin_displacement_integer hB hc N
  refine ⟨N,(le_max_left H 1).trans hN,hN1,thinDisplacement B c N,
    hD0,hDε.trans_lt hsmallN,z,?_⟩
  nlinarith [hz]

/-- A positive radius retains every truncated radix prefix up to length k. -/
theorem exists_right_block_radius {B : ℕ} (hB : 2 ≤ B) (x : ℝ) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 ≤ δ → δ < ε →
      Int.fract x + δ < 1 ∧ ∀ j : ℕ, j ≤ k →
        Int.floor ((B : ℝ)^j * (Int.fract x + δ)) =
          Int.floor ((B : ℝ)^j * Int.fract x) := by
  have hx0 := Int.fract_nonneg x
  have hx1 := Int.fract_lt_one x
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  induction k with
  | zero =>
    refine ⟨1-Int.fract x, by linarith, ?_⟩
    intro δ hδ0 hδ
    have hy1 : Int.fract x + δ < 1 := by linarith
    refine ⟨hy1,?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    simp only [hj0,pow_zero,one_mul]
    have hy : Int.floor (Int.fract x + δ) = 0 :=
      Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
    have hx : Int.floor (Int.fract x) = 0 :=
      Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
    rw [hy,hx]
  | succ k ih =>
    obtain ⟨ε,hε,hεspec⟩ := ih
    let b : ℝ := (B : ℝ)^(k+1)
    have hb : 0 < b := pow_pos hB0 _
    let η : ℝ := ((Int.floor (b*Int.fract x) : ℝ)+1-b*Int.fract x)/b
    have hη : 0 < η := div_pos (by linarith [Int.lt_floor_add_one (b*Int.fract x)]) hb
    refine ⟨min ε η, lt_min hε hη, ?_⟩
    intro δ hδ0 hδ
    obtain ⟨hfract,hblocks⟩ := hεspec δ hδ0 (hδ.trans_le (min_le_left _ _))
    refine ⟨hfract,?_⟩
    intro j hj
    by_cases hjk : j ≤ k
    · exact hblocks j hjk
    · have hje : j = k+1 := by omega
      rw [hje]
      apply Int.floor_eq_iff.mpr
      have hd : δ < η := hδ.trans_le (min_le_right _ _)
      have hdupper := (lt_div_iff₀ hb).mp hd
      have hdlower : 0 ≤ b*δ := mul_nonneg hb.le hδ0
      constructor
      · change (Int.floor (b*Int.fract x) : ℝ) ≤ b*(Int.fract x+δ)
        nlinarith [Int.floor_le (b*Int.fract x)]
      · change b*(Int.fract x+δ) < (Int.floor (b*Int.fract x) : ℝ)+1
        nlinarith

/-- The arithmetic right-return assertion entails recurrence of every
initial radix block with a strictly larger continuation. -/
theorem right_returns_initial_blocks {B : ℕ} (hB : 2 ≤ B) (x : ℝ)
    (hreturn : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      1 ≤ N ∧ ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ z : ℤ,
        (B : ℝ)^N*x = x+δ+z) (k : ℕ) :
    ∃ᶠ N : ℕ in atTop, 1 ≤ N ∧
      Int.fract x < Int.fract ((B : ℝ)^N*x) ∧
      ∀ j : ℕ, j ≤ k →
        Int.floor ((B : ℝ)^j*Int.fract ((B : ℝ)^N*x)) =
          Int.floor ((B : ℝ)^j*Int.fract x) := by
  obtain ⟨ε,hε,hblock⟩ := exists_right_block_radius hB x k
  apply (hreturn ε hε).mono
  intro N hN
  obtain ⟨hN,δ,hδ0,hδε,z,hz⟩ := hN
  obtain ⟨hf1,hprefix⟩ := hblock δ hδ0.le hδε
  have hf0 : 0 ≤ Int.fract x+δ := add_nonneg (Int.fract_nonneg x) hδ0.le
  have hfract : Int.fract ((B : ℝ)^N*x) = Int.fract x+δ := by
    have he : (B : ℝ)^N*x = Int.fract x+δ+((Int.floor x+z : ℤ) : ℝ) := by
      rw [Int.cast_add,Int.fract]
      linarith [hz]
    rw [he,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨hf0,hf1⟩]
  refine ⟨hN,?_,?_⟩
  · rw [hfract]
    linarith
  · simpa only [hfract] using hprefix

end LambertDigits.Divisors
#print axioms LambertDigits.Divisors.right_returns_of_small_displacements
#print axioms LambertDigits.Divisors.exists_right_block_radius
#print axioms LambertDigits.Divisors.right_returns_initial_blocks
