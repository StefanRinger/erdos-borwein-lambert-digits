import LambertDigits.Transcendence.LinearForms.Assumptions
import LambertDigits.Transcendence.LinearForms.KummerAlgebra
import LambertDigits.Transcendence.LinearForms.KummerCoefficients

/-! # Algebraic jet decomposition and the Kummer parity step

All moments are first defined in the given subfield b.K. The map to ℝ
and the finite parity decomposition are explicit. The unchanged `LambertDigits.Transcendence.LinearForms.kummerParitySeparation`
contract is fully established.
-/

noncomputable section

open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

/-- The weight is independent of the directional derivative order. -/
def cwAlgebraicWeight (b : BakerPair) (P : CWParameters) (J r s : ℕ)
    (c : CWCoefficients P) (t : Fin P.R × Fin P.M)
    (i j : Fin (P.L + 1)) : b.K :=
  (c t i j : b.K) *
    (((Polynomial.derivative^[r])
      (dyadicFeldmanBasis (F := b.K) P.R P.M t)).eval ((s : b.K) / (2 : b.K) ^ J)) *
    b.u ^ ((i : ℕ) * s) * b.v ^ ((j : ℕ) * s)

/-- Affine algebraic directional moments in the fixed given number field. -/
def cwAlgebraicMoment (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q J r k s : ℕ) (c : CWCoefficients P) (a shift : b.K) : b.K :=
  ∑ t, ∑ i, ∑ j, cwAlgebraicWeight b P J r s c t i j *
    (a * (((i : ℕ) : b.K) + ((j : ℕ) : b.K) * ((p : b.K) / (q : b.K))) + shift) ^ k

theorem cwAlgebraicWeight_coe (b : BakerPair) (P : CWParameters) (J r s : ℕ)
    (c : CWCoefficients P) (t : Fin P.R × Fin P.M) (i j : Fin (P.L + 1)) :
    (cwAlgebraicWeight b P J r s c t i j : ℝ) =
      (c t i j : ℝ) *
        (((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := ℝ) P.R P.M t)).eval ((s : ℝ) / (2 : ℝ) ^ J)) *
        (b.u : ℝ) ^ ((i : ℕ) * s) * (b.v : ℝ) ^ ((j : ℕ) * s) := by
  change b.K.subtype (cwAlgebraicWeight b P J r s c t i j) = _
  simp only [cwAlgebraicWeight, map_mul, map_pow, map_intCast, Subfield.subtype_apply,
    subfield_eval_iterate_derivative_dyadicFeldmanBasis]

theorem cwAlgebraicMoment_coe (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q J r k s : ℕ) (c : CWCoefficients P) (a shift : b.K) :
    (cwAlgebraicMoment b P p q J r k s c a shift : ℝ) =
      ∑ t, ∑ i, ∑ j,
        ((c t i j : ℝ) *
          (((Polynomial.derivative^[r])
            (dyadicFeldmanBasis (F := ℝ) P.R P.M t)).eval ((s : ℝ) / (2 : ℝ) ^ J)) *
          (b.u : ℝ) ^ ((i : ℕ) * s) * (b.v : ℝ) ^ ((j : ℕ) * s)) *
        ((a : ℝ) * (((i : ℕ) : ℝ) + ((j : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ))) +
          (shift : ℝ)) ^ k := by
  change b.K.subtype (cwAlgebraicMoment b P p q J r k s c a shift) = _
  simp only [cwAlgebraicMoment, map_sum, map_mul, map_pow, map_add, map_div₀,
    map_natCast, map_intCast, Subfield.subtype_apply, cwAlgebraicWeight_coe]

/-- The general affine moment transfer fits the CW weights exactly. -/
theorem cwAlgebraicMoment_affine_zero (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q J r k s : ℕ) (c : CWCoefficients P) (a shift : b.K) (ha : a ≠ 0)
    (h : ∀ n : ℕ, n ≤ k → cwAlgebraicMoment b P p q J r n s c a shift = 0) :
    cwAlgebraicMoment b P p q J r k s c 1 0 = 0 := by
  classical
  let I := (Fin P.R × Fin P.M) × (Fin (P.L + 1) × Fin (P.L + 1))
  let w : I → b.K := fun z => cwAlgebraicWeight b P J r s c z.1 z.2.1 z.2.2
  let x : I → b.K := fun z => ((z.2.1 : ℕ) : b.K) +
    ((z.2.2 : ℕ) : b.K) * ((p : b.K) / (q : b.K))
  have hm : ∀ n : ℕ, n ≤ k → ∑ z : I, w z * (a * x z + shift) ^ n = 0 := by
    intro n hn
    simpa only [I, w, x, Fintype.sum_prod_type, cwAlgebraicMoment] using h n hn
  have hz := weighted_moments_affine_zero w x a shift ha k hm
  simpa only [I, w, x, Fintype.sum_prod_type, cwAlgebraicMoment, one_mul, add_zero]
    using hz

/-- The actual jet at a natural-number point is the cast of the ordinary moment. -/
theorem cwJet_nat_eq_algebraicMoment (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q J r k s : ℕ) (c : CWCoefficients P) :
    cwJet b P p q J r k c (s : ℝ) =
      ((2 : ℝ) ^ (J * r))⁻¹ *
        (cwAlgebraicMoment b P p q J r k s c 1 0 : ℝ) := by
  rw [cwAlgebraicMoment_coe]
  unfold cwJet
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hexp : Real.exp ((((i : ℕ) : ℝ) * Real.log (b.u : ℝ) +
      ((j : ℕ) : ℝ) * Real.log (b.v : ℝ)) * (s : ℝ)) =
      (b.u : ℝ) ^ ((i : ℕ) * s) * (b.v : ℝ) ^ ((j : ℕ) * s) := by
    rw [show ((((i : ℕ) : ℝ) * Real.log (b.u : ℝ) +
      ((j : ℕ) : ℝ) * Real.log (b.v : ℝ)) * (s : ℝ)) =
      (((i : ℕ) * s : ℕ) : ℝ) * Real.log (b.u : ℝ) +
        (((j : ℕ) * s : ℕ) : ℝ) * Real.log (b.v : ℝ) by push_cast; ring]
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by linarith [b.u_gt_one]),
      Real.exp_log (by linarith [b.v_gt_one])]
  rw [hexp]
  simp only [Subfield.coe_one, Subfield.coe_zero, one_mul, add_zero]
  ring

/-- Exact decomposition of a half-lattice jet into the four given radical monomials. -/
theorem cwJet_half_eq_parity_moments (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q J r k m : ℕ) (c : CWCoefficients P) :
    cwJet b P p q J r k c (((2 * m + 1 : ℕ) : ℝ) / 2) =
      ((2 : ℝ) ^ (J * r))⁻¹ *
        ∑ e : Fin 2 × Fin 2,
          ((b.u ^ ((e.1 : ℕ) * m) * b.v ^ ((e.2 : ℕ) * m) *
            cwAlgebraicMoment b P p q (J + 1) r k (2 * m + 1)
              (cwParitySlice P c e.1 e.2) 2
              (((e.1 : ℕ) : b.K) + ((e.2 : ℕ) : b.K) * ((p : b.K) / (q : b.K))) :
            b.K) : ℝ) *
          ((Real.sqrt (b.u : ℝ)) ^ (e.1 : ℕ) *
            (Real.sqrt (b.v : ℝ)) ^ (e.2 : ℕ)) := by
  classical
  unfold cwJet
  congr 1
  rw [cw_sum_parity_slices P c (fun t i j =>
    (((Polynomial.derivative^[r])
      (dyadicFeldmanBasis (F := ℝ) P.R P.M t)).eval
      ((((2 * m + 1 : ℕ) : ℝ) / 2) / (2 : ℝ) ^ J)) *
      ((i : ℝ) + (j : ℝ) * ((p : ℝ) / (q : ℝ))) ^ k *
      Real.exp (((i : ℝ) * Real.log (b.u : ℝ) +
        (j : ℝ) * Real.log (b.v : ℝ)) * (((2 * m + 1 : ℕ) : ℝ) / 2)))]
  apply Finset.sum_congr rfl
  intro e _
  push_cast
  rw [cwAlgebraicMoment_coe]
  rw [show ((2 : b.K) : ℝ) = (2 : ℝ) by
    change b.K.subtype (2 : b.K) = (2 : ℝ)
    exact map_natCast b.K.subtype 2]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hpoint (z : ℝ) : (z / 2) / (2 : ℝ) ^ J = z / (2 : ℝ) ^ (J + 1) := by
    simp only [div_div, pow_succ, mul_comm]
  rw [hpoint]
  have hfreq : (2 * ((i : ℕ) : ℝ) + ((e.1 : ℕ) : ℝ)) +
      (2 * ((j : ℕ) : ℝ) + ((e.2 : ℕ) : ℝ)) * ((p : ℝ) / (q : ℝ)) =
      2 * (((i : ℕ) : ℝ) + ((j : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ))) +
        (((e.1 : ℕ) : ℝ) + ((e.2 : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ))) := by ring
  rw [hfreq]
  have hexp := exp_odd_half_parity_two (b.u : ℝ) (b.v : ℝ)
    (by linarith [b.u_gt_one]) (by linarith [b.v_gt_one])
    (i : ℕ) (j : ℕ) (e.1 : ℕ) (e.2 : ℕ) m
  push_cast at hexp
  rw [hexp]
  ring

/-- The given Kummer independence separates each of the four moment equations. -/
theorem cwAlgebraicMoment_parity_zero (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q J r k m : ℕ) (c : CWCoefficients P)
    (hjet : cwJet b P p q J r k c (((2 * m + 1 : ℕ) : ℝ) / 2) = 0)
    (e : Fin 2 × Fin 2) :
    cwAlgebraicMoment b P p q (J + 1) r k (2 * m + 1)
      (cwParitySlice P c e.1 e.2) 2
      (((e.1 : ℕ) : b.K) + ((e.2 : ℕ) : b.K) * ((p : b.K) / (q : b.K))) = 0 := by
  classical
  let A : Fin 2 × Fin 2 → b.K := fun e =>
    b.u ^ ((e.1 : ℕ) * m) * b.v ^ ((e.2 : ℕ) * m) *
      cwAlgebraicMoment b P p q (J + 1) r k (2 * m + 1)
        (cwParitySlice P c e.1 e.2) 2
        (((e.1 : ℕ) : b.K) + ((e.2 : ℕ) : b.K) * ((p : b.K) / (q : b.K)))
  have hs : ∑ e : Fin 2 × Fin 2, A e •
      ((Real.sqrt (b.u : ℝ)) ^ (e.1 : ℕ) *
        (Real.sqrt (b.v : ℝ)) ^ (e.2 : ℕ)) = 0 := by
    rw [cwJet_half_eq_parity_moments] at hjet
    have hfactor : ((2 : ℝ) ^ (J * r))⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero _ (by norm_num))
    have hz := (mul_eq_zero.mp hjet).resolve_left hfactor
    simpa only [A, Subfield.smul_def, smul_eq_mul] using hz
  have hc := (Fintype.linearIndependent_iff.mp b.root_independent) A hs e
  have hu : b.u ≠ 0 := by
    intro hu
    have h := b.u_gt_one
    rw [hu] at h
    norm_num at h
  have hv : b.v ≠ 0 := by
    intro hv
    have h := b.v_gt_one
    rw [hv] at h
    norm_num at h
  exact (mul_eq_zero.mp hc).resolve_left
    (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv))

/-- Every parity slice satisfies all new jet equations simultaneously. -/
theorem cwParitySlice_integerJets (b : BakerPair) (P : CWParameters) (p : ℤ)
    (q J : ℕ) (c : CWCoefficients P)
    (hhalf : cwHalfIntegerJets b P p q J c) (ε δ : Fin 2) :
    cwIntegerJets b P p q (J + 1) (cwParitySlice P c ε δ) := by
  intro r k s hord hs hodd
  obtain ⟨m, rfl⟩ := hodd
  have hm : ∀ n : ℕ, n ≤ k →
      cwAlgebraicMoment b P p q (J + 1) r n (2 * m + 1)
        (cwParitySlice P c ε δ) 2
        (((ε : ℕ) : b.K) + ((δ : ℕ) : b.K) * ((p : b.K) / (q : b.K))) = 0 := by
    intro n hn
    have horder : (r + n) * 2 ^ (J + 1) < P.T :=
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left hn r)).trans_lt hord
    exact cwAlgebraicMoment_parity_zero b P p q J r n m c
      (hhalf r n (2 * m + 1) horder hs (odd_two_mul_add_one m)) (ε, δ)
  have hz := cwAlgebraicMoment_affine_zero b P p q (J + 1) r k (2 * m + 1)
    (cwParitySlice P c ε δ) 2
    (((ε : ℕ) : b.K) + ((δ : ℕ) : b.K) * ((p : b.K) / (q : b.K)))
    (by norm_num) hm
  rw [cwJet_nat_eq_algebraicMoment, hz, Subfield.coe_zero, mul_zero]

/-- The complete unchanged Kummer contract, without an additional assumption. -/
theorem kummer_parity_separation : kummerParitySeparation := by
  intro b P p q _hq J c K hsupport hc hbound hhalf
  obtain ⟨ε, δ, hs, hn, hb⟩ :=
    cw_exists_nonzero_parity_slice P J c K hsupport hc hbound
  exact ⟨cwParitySlice P c ε δ, hs, hn, hb,
    cwParitySlice_integerJets b P p q J c hhalf ε δ⟩

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwAlgebraicWeight_coe
#print axioms LambertDigits.Transcendence.LinearForms.cwAlgebraicMoment_coe
#print axioms LambertDigits.Transcendence.LinearForms.cwAlgebraicMoment_affine_zero
#print axioms LambertDigits.Transcendence.LinearForms.cwJet_nat_eq_algebraicMoment
#print axioms LambertDigits.Transcendence.LinearForms.cwJet_half_eq_parity_moments
#print axioms LambertDigits.Transcendence.LinearForms.cwAlgebraicMoment_parity_zero
#print axioms LambertDigits.Transcendence.LinearForms.cwParitySlice_integerJets
#print axioms LambertDigits.Transcendence.LinearForms.kummer_parity_separation
