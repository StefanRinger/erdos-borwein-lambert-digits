import LambertDigits.Resonance.Geometry.Converse.Diophantine

/-! # Triangular transfer of a polynomial linear-form bound

Both axiom lists contain only `propext`,
`Classical.choice`, and `Quot.sound`.

For x = A*u + E*v, y = D*v with A,D ≥ 1 and E ≤ 0, the approximation
denominator stays positive for a nonnegative numerator. Negative numerators
are handled by the fixed positive gap y. All heights are the unchanged
height `LambertDigits.Resonance.Geometry.Converse.logarithmicHeight`.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

open LambertDigits.Resonance.Geometry.Converse

/-- The transformed denominator is a positive natural number;
its height increases by at most the specified fixed factor. -/
theorem triangular_coefficient_height_bound
    {A D : ℕ} {E p : ℤ} {q : ℕ}
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hE : E ≤ 0)
    (hp : 0 ≤ p) (hq : 1 ≤ q) :
    ∃ q' : ℕ, 1 ≤ q' ∧
      (q' : ℝ) = (D : ℝ) * (q : ℝ) - (E : ℝ) * (p : ℝ) ∧
      logarithmicHeight ((A : ℤ) * p) q' ≤
        ((A : ℝ) + (D : ℝ) + |(E : ℝ)| + 2) * logarithmicHeight p q := by
  let z : ℤ := (D : ℤ) * (q : ℤ) - E * p
  have hDZ : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have hqZ : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hDq : (1 : ℤ) ≤ (D : ℤ) * (q : ℤ) :=
    one_le_mul_of_one_le_of_one_le hDZ hqZ
  have hEp : E * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hE hp
  have hz : 1 ≤ z := by dsimp [z]; omega
  have hzcast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have hq' : 1 ≤ z.toNat := by
    have h : (1 : ℤ) ≤ (z.toNat : ℤ) := by rw [hzcast]; exact hz
    exact_mod_cast h
  have hq'R : (z.toNat : ℝ) = (D : ℝ) * (q : ℝ) - (E : ℝ) * (p : ℝ) := by
    exact_mod_cast hzcast
  refine ⟨z.toNat, hq', hq'R, ?_⟩
  let H : ℝ := logarithmicHeight p q
  let M : ℝ := (A : ℝ) + (D : ℝ) + |(E : ℝ)| + 2
  have hH : 0 < H := logarithmicHeight_pos p q
  have hH2 : 2 ≤ H := le_max_right _ _
  have hpH : |(p : ℝ)| ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hqH : (q : ℝ) ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hER : (E : ℝ) ≤ 0 := by exact_mod_cast hE
  have hpR : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have hAM : (A : ℝ) ≤ M := by dsimp [M]; linarith [abs_nonneg (E : ℝ)]
  have hDM : (D : ℝ) + |(E : ℝ)| ≤ M := by dsimp [M]; linarith
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg (E : ℝ)]
  have hp'bound : |(((A : ℤ) * p : ℤ) : ℝ)| ≤ M * H := by
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg A)]
    exact (mul_le_mul_of_nonneg_left hpH (Nat.cast_nonneg A)).trans
      (mul_le_mul_of_nonneg_right hAM hH.le)
  have hq'bound : (z.toNat : ℝ) ≤ M * H := by
    calc
      (z.toNat : ℝ) = (D : ℝ) * (q : ℝ) + |(E : ℝ)| * |(p : ℝ)| := by
        rw [hq'R, abs_of_nonpos hER, abs_of_nonneg hpR]
        ring
      _ ≤ (D : ℝ) * H + |(E : ℝ)| * H :=
        add_le_add (mul_le_mul_of_nonneg_left hqH (Nat.cast_nonneg D))
          (mul_le_mul_of_nonneg_left hpH (abs_nonneg _))
      _ = ((D : ℝ) + |(E : ℝ)|) * H := by ring
      _ ≤ M * H := mul_le_mul_of_nonneg_right hDM hH.le
  have htwo : 2 ≤ M * H :=
    hH2.trans (le_mul_of_one_le_left hH.le hM1)
  change max (max |(((A : ℤ) * p : ℤ) : ℝ)| (z.toNat : ℝ)) 2 ≤ M * H
  exact max_le (max_le hp'bound hq'bound) htwo

/-- Transfer from the saturated pair to the original pair, with
unchanged polynomial exponent and a fixed positive factor. -/
theorem linearForm_lower_bound_of_triangular
    {x y u v : ℝ} {A D : ℕ} {E : ℤ}
    (hxpos : 0 < x) (hypos : 0 < y)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hE : E ≤ 0)
    (hx : x = (A : ℝ) * u + (E : ℝ) * v)
    (hy : y = (D : ℝ) * v)
    (hpair : ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
        c * logarithmicHeight p q ^ (-C) ≤
          |(q : ℝ) * v - (p : ℝ) * u|) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
        c * logarithmicHeight p q ^ (-C) ≤
          |(q : ℝ) * y - (p : ℝ) * x| := by
  obtain ⟨C, hC, c, hc, hpair⟩ := hpair
  let M : ℝ := (A : ℝ) + (D : ℝ) + |(E : ℝ)| + 2
  let c' : ℝ := min y (c * M ^ (-C))
  have hM : 0 < M := by
    dsimp [M]
    linarith [Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) D,
      abs_nonneg (E : ℝ)]
  have hc' : 0 < c' := lt_min hypos (mul_pos hc (Real.rpow_pos_of_pos hM _))
  refine ⟨C, hC, c', hc', ?_⟩
  intro p q hq
  have hH : 0 < logarithmicHeight p q := logarithmicHeight_pos p q
  by_cases hp : 0 ≤ p
  · obtain ⟨q', hq', hq'R, hheight⟩ :=
      triangular_coefficient_height_bound hA hD hE hp hq
    have hid : (q' : ℝ) * v - (((A : ℤ) * p : ℤ) : ℝ) * u =
        (q : ℝ) * y - (p : ℝ) * x := by
      rw [hq'R, hx, hy]
      push_cast
      ring
    have hraw := hpair ((A : ℤ) * p) q' hq'
    rw [hid] at hraw
    have hpower : (M * logarithmicHeight p q) ^ (-C) ≤
        logarithmicHeight ((A : ℤ) * p) q' ^ (-C) :=
      Real.rpow_le_rpow_of_nonpos (logarithmicHeight_pos _ _) hheight (by linarith)
    calc
      c' * logarithmicHeight p q ^ (-C) ≤
          (c * M ^ (-C)) * logarithmicHeight p q ^ (-C) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hH.le _)
      _ = c * (M * logarithmicHeight p q) ^ (-C) := by
        rw [Real.mul_rpow hM.le hH.le]
        ring
      _ ≤ c * logarithmicHeight ((A : ℤ) * p) q' ^ (-C) :=
        mul_le_mul_of_nonneg_left hpower hc.le
      _ ≤ _ := hraw
  · have hpR : (p : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hp)
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqy : y ≤ (q : ℝ) * y := le_mul_of_one_le_left hypos.le hqR
    have hpx : (p : ℝ) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpR.le hxpos.le
    have hlin : y ≤ (q : ℝ) * y - (p : ℝ) * x := by linarith
    have hH1 : 1 ≤ logarithmicHeight p q :=
      (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)
    have hpower : logarithmicHeight p q ^ (-C) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hH1 (show -C ≤ 0 by linarith)
      simpa only [Real.rpow_zero] using h
    calc
      c' * logarithmicHeight p q ^ (-C) ≤ c' * 1 :=
        mul_le_mul_of_nonneg_left hpower hc'.le
      _ = c' := mul_one _
      _ ≤ y := min_le_left _ _
      _ ≤ (q : ℝ) * y - (p : ℝ) * x := hlin
      _ ≤ _ := le_abs_self _

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.triangular_coefficient_height_bound
#print axioms LambertDigits.Transcendence.LinearForms.linearForm_lower_bound_of_triangular
