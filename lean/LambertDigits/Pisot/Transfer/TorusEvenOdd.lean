import LambertDigits.Pisot.Transfer.TorusImages

/-!
# Reassembling even and odd Haar-generic subsequences

The proof uses the actual finite Cesàro sums. In particular, no inference
from an arbitrary subsequence to a full orbit is assumed.
-/

noncomputable section
open Filter Finset MeasureTheory LambertDigits.Pisot.Geometry
open scoped Classical Topology BigOperators

namespace LambertDigits.Pisot.Transfer

theorem tendsto_of_double_and_double_add_one {α : Type*} {f : ℕ → α}
    {l : Filter α}
    (he : Tendsto (fun n => f (2 * n)) atTop l)
    (ho : Tendsto (fun n => f (2 * n + 1)) atTop l) :
    Tendsto f atTop l := by
  rw [tendsto_def] at he ho ⊢
  intro s hs
  obtain ⟨Ne, hNe⟩ := eventually_atTop.mp (he s hs)
  obtain ⟨No, hNo⟩ := eventually_atTop.mp (ho s hs)
  refine eventually_atTop.mpr ⟨2 * max Ne No + 2, fun n hn => ?_⟩
  have hne : Ne ≤ n / 2 := by omega
  have hno : No ≤ n / 2 := by omega
  have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm
  · have hn' : n = 2 * (n / 2) := by omega
    change f n ∈ s
    rw [hn']
    exact hNe (n / 2) hne
  · have hn' : n = 2 * (n / 2) + 1 := by omega
    change f n ∈ s
    rw [hn']
    exact hNo (n / 2) hno

theorem sum_range_double_even_odd (a : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range (2 * n), a i) =
      (∑ i ∈ range n, a (2 * i)) + (∑ i ∈ range n, a (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        sum_range_succ (f := a) (n := 2 * n + 1),
        sum_range_succ (f := a) (n := 2 * n), ih,
        sum_range_succ (f := fun i => a (2 * i)),
        sum_range_succ (f := fun i => a (2 * i + 1))]
      ring

theorem jointTorusCesaro_double {q : ℕ}
    (x : ℕ → UnitAddTorus (Fin q)) (F : C(UnitAddTorus (Fin q), ℂ)) (n : ℕ) :
    LambertDigits.Averages.jointTorusCesaro x F (2 * n) =
      (LambertDigits.Averages.jointTorusCesaro (fun i => x (2 * i)) F n +
        LambertDigits.Averages.jointTorusCesaro (fun i => x (2 * i + 1)) F n) / 2 := by
  by_cases hn : n = 0
  · simp [LambertDigits.Averages.jointTorusCesaro, hn]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [LambertDigits.Averages.jointTorusCesaro, sum_range_double_even_odd,
    Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hnC]

/-- A bounded continuous torus test loses only its last term when an
even Cesàro length is enlarged by one. -/
theorem jointTorusCesaro_odd_limit {q : ℕ}
    (x : ℕ → UnitAddTorus (Fin q)) (F : C(UnitAddTorus (Fin q), ℂ)) {c : ℂ}
    (he : Tendsto (fun n => LambertDigits.Averages.jointTorusCesaro x F (2 * n))
      atTop (𝓝 c)) :
    Tendsto (fun n => LambertDigits.Averages.jointTorusCesaro x F (2 * n + 1))
      atTop (𝓝 c) := by
  have hdouble : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b, fun n hn => by omega⟩
  have hden : Tendsto (fun n : ℕ => 1 / (((2 * n : ℕ) : ℂ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hdouble
  have hratio : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℂ) /
      ((2 * n + 1 : ℕ) : ℂ)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℂ))).sub hden
    simp only [sub_zero] at hh
    apply hh.congr' (Eventually.of_forall fun n => ?_)
    have hnC : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
    simp only [Nat.cast_add, Nat.cast_one] at hnC ⊢
    field_simp [hnC] <;> ring
  have hlast : Tendsto (fun n : ℕ => F (x (2 * n)) /
      ((2 * n + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => ‖F‖ / ((2 * n + 1 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      have hh := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hdouble).const_mul ‖F‖
      simpa only [Function.comp_def, mul_zero, mul_one_div, Nat.cast_add, Nat.cast_one] using hh
    apply squeeze_zero_norm (fun n => ?_) hb
    rw [norm_div, norm_natCast]
    exact div_le_div_of_nonneg_right (F.norm_coe_le_norm _)
      (Nat.cast_nonneg _)
  have hh := (hratio.mul he).add hlast
  simp only [one_mul, add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnC : ((2 * n : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : 2 * n ≠ 0)
  have hoddC : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
  simp only [LambertDigits.Averages.jointTorusCesaro, sum_range_succ]
  field_simp [hnC, hoddC] <;> ring

/-- Two genuine residue-class genericity statements imply ordinary
Haar genericity for the entire sequence. -/
theorem haarGeneric_of_even_odd {q : ℕ} (x : ℕ → UnitAddTorus (Fin q))
    (he : LambertDigits.Pisot.Geometry.HaarGeneric (fun n => x (2 * n)))
    (ho : LambertDigits.Pisot.Geometry.HaarGeneric (fun n => x (2 * n + 1))) :
    LambertDigits.Pisot.Geometry.HaarGeneric x := by
  intro F
  have hsum := ((he F).add (ho F)).div_const (2 : ℂ)
  have heven : Tendsto (fun n => LambertDigits.Averages.jointTorusCesaro x F (2 * n))
      atTop (𝓝 (∫ z, F z ∂LambertDigits.Averages.jointTorusHaar (Fin q))) := by
    convert hsum using 1
    · funext n
      exact jointTorusCesaro_double x F n
    · congr 1
      ring
  exact tendsto_of_double_and_double_add_one heven (jointTorusCesaro_odd_limit x F heven)

/-- For a nonsingular integer torus map, its odd orbit is the continuous
Haar-preserving image of its even orbit. Thus genericity of the even orbit
already gives genericity of the full orbit. -/
theorem haarGeneric_matrixOrbit_of_even {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (hA : A.det ≠ 0)
    (x : UnitAddTorus (Fin q))
    (he : LambertDigits.Pisot.Geometry.HaarGeneric (fun n => matrixOrbit A x (2 * n))) :
    LambertDigits.Pisot.Geometry.HaarGeneric (matrixOrbit A x) := by
  apply haarGeneric_of_even_odd _ he
  have himage := haarGeneric_integerTorusEndomorphism A hA he
  convert himage using 1
  funext n
  exact Function.iterate_succ_apply' _ (2 * n) x

theorem integerTorusEndomorphism_mul_apply {q : ℕ}
    (A B : Matrix (Fin q) (Fin q) ℤ) (x : UnitAddTorus (Fin q)) :
    LambertDigits.Pisot.Geometry.integerTorusEndomorphism (A * B) x =
      LambertDigits.Pisot.Geometry.integerTorusEndomorphism A (LambertDigits.Pisot.Geometry.integerTorusEndomorphism B x) := by
  obtain ⟨y, rfl⟩ := torusQuotient_surjective x
  rw [LambertDigits.Pisot.Geometry.integerTorusEndomorphism_torusQuotient,
    LambertDigits.Pisot.Geometry.integerTorusEndomorphism_torusQuotient,
    LambertDigits.Pisot.Geometry.integerTorusEndomorphism_torusQuotient,
    Matrix.map_mul, Matrix.mulVec_mulVec]

/-- Iteration by the squared integer matrix is literally the even-time
subsequence for the original matrix, with the same initial torus point. -/
theorem matrixOrbit_double_eq_square {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (x : UnitAddTorus (Fin q)) :
    (fun n => matrixOrbit A x (2 * n)) = matrixOrbit (A ^ 2) x := by
  have hsquare : (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[2] =
      LambertDigits.Pisot.Geometry.integerTorusEndomorphism (A ^ 2) := by
    funext z
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, pow_two] using
      (integerTorusEndomorphism_mul_apply A A z).symm
  funext n
  dsimp only [matrixOrbit]
  rw [Function.iterate_mul, hsquare]

theorem haarGeneric_matrixOrbit_of_square {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (hA : A.det ≠ 0)
    (x : UnitAddTorus (Fin q))
    (h : LambertDigits.Pisot.Geometry.HaarGeneric (matrixOrbit (A ^ 2) x)) :
    LambertDigits.Pisot.Geometry.HaarGeneric (matrixOrbit A x) := by
  apply haarGeneric_matrixOrbit_of_even A hA x
  rwa [matrixOrbit_double_eq_square]

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.tendsto_of_double_and_double_add_one
#print axioms LambertDigits.Pisot.Transfer.haarGeneric_of_even_odd
#print axioms LambertDigits.Pisot.Transfer.haarGeneric_matrixOrbit_of_even
#print axioms LambertDigits.Pisot.Transfer.haarGeneric_matrixOrbit_of_square
