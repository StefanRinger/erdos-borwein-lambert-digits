import LambertDigits.Pisot.Transfer.CubeStrip

/-!
# Finite strip covering with one expanding eigenline

The spectral data are given by an explicit linear decomposition. A
bounded orbit of the complementary part suffices; the geometric proof
needs no further asymptotic assumption.
-/

noncomputable section
open Finset LambertDigits.Pisot.Geometry
open scoped Classical

namespace LambertDigits.Pisot.Transfer

variable {q : ℕ}

structure StableEigenlinesDecomposition
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) where
  eigenvector : Fin q → ℝ
  coordinate : (Fin q → ℝ) →ₗ[ℝ] ℝ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  eigen : realMatrixMap A eigenvector = β • eigenvector
  stable : ∀ k : ℕ, ∀ x : Fin q → ℝ,
    ‖realMatrixOrbit A (x - coordinate x • eigenvector) k‖ ≤ bound * ‖x‖

def unitLiftCube (q : ℕ) : Set (Fin q → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i < 1}

abbrev UnitLiftCube (q : ℕ) := ↥(unitLiftCube q)

theorem unitLiftCube_norm_le_one (x : UnitLiftCube q) : ‖x.val‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (x.property i).1]
  exact (x.property i).2.le

theorem linear_coordinate_bound_on_unitCube (L : (Fin q → ℝ) →ₗ[ℝ] ℝ)
    (x : UnitLiftCube q) : |L x.val| ≤ ‖L.toContinuousLinearMap‖ := by
  simpa only [Real.norm_eq_abs, LinearMap.coe_toContinuousLinearMap'] using
    L.toContinuousLinearMap.unit_le_opNorm x.val (unitLiftCube_norm_le_one x)

theorem natFloor_eq_abs_sub_lt_one (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x⌋₊ = ⌊y⌋₊) : |x - y| < 1 := by
  have hxl := Nat.floor_le hx
  have hxu := Nat.lt_floor_add_one x
  have hyl := Nat.floor_le hy
  have hyu := Nat.lt_floor_add_one y
  rw [h] at hxl hxu
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

def unitGridIndex (K : ℕ) (hK : 0 < K) (x : UnitLiftCube q) : Fin q → Fin K :=
  fun i => ⟨⌊(K : ℝ) * x.val i⌋₊, by
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    apply (Nat.floor_lt (mul_nonneg hKr.le (x.property i).1)).mpr
    simpa only [mul_one] using mul_lt_mul_of_pos_left (x.property i).2 hKr⟩

def unitStripCount (K : ℕ) (L β : ℝ) (r : ℕ) : ℕ :=
  ⌊2 * (K : ℝ) * L * β ^ r⌋₊ + 1

def unitStripIndex (K : ℕ) (L β : ℝ) (r : ℕ)
    (hβ : 0 ≤ β) (coordinate : (Fin q → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ x : UnitLiftCube q, |coordinate x.val| ≤ L)
    (x : UnitLiftCube q) : Fin (unitStripCount K L β r) :=
  ⟨⌊(K : ℝ) * β ^ r * (coordinate x.val + L)⌋₊, by
    have hm : 0 ≤ (K : ℝ) * β ^ r := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ _)
    have hb := mul_le_mul_of_nonneg_left (abs_le.mp (hL x)).2 hm
    have ht : (K : ℝ) * β ^ r * (coordinate x.val + L) ≤
        2 * (K : ℝ) * L * β ^ r := by nlinarith
    have hf := Nat.floor_mono ht
    exact lt_of_le_of_lt hf (Nat.lt_succ_self _)⟩

def unitQuantizedCell (K : ℕ) (hK : 0 < K) (L β : ℝ) (r : ℕ)
    (hβ : 0 ≤ β) (coordinate : (Fin q → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ x : UnitLiftCube q, |coordinate x.val| ≤ L)
    (x : UnitLiftCube q) :
    (Fin q → Fin K) × Fin (unitStripCount K L β r) :=
  (unitGridIndex K hK x, unitStripIndex K L β r hβ coordinate hL x)

theorem unitGridIndex_norm_sub_lt (K : ℕ) (hK : 0 < K)
    (x y : UnitLiftCube q) (h : unitGridIndex K hK x = unitGridIndex K hK y) :
    ‖x.val - y.val‖ < 1 / (K : ℝ) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  apply (pi_norm_lt_iff (one_div_pos.mpr hKr)).mpr
  intro i
  have hf : ⌊(K : ℝ) * x.val i⌋₊ = ⌊(K : ℝ) * y.val i⌋₊ :=
    congrArg (fun f : Fin q → Fin K => (f i).val) h
  have hh := natFloor_eq_abs_sub_lt_one ((K : ℝ) * x.val i) ((K : ℝ) * y.val i)
    (mul_nonneg hKr.le (x.property i).1) (mul_nonneg hKr.le (y.property i).1) hf
  rw [← mul_sub, abs_mul, abs_of_pos hKr] at hh
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  apply (lt_div_iff₀ hKr).mpr
  simpa only [mul_comm] using hh

theorem unitStripIndex_coordinate_sub_lt (K : ℕ) (hK : 0 < K)
    (L β : ℝ) (hβ : 0 < β) (r : ℕ)
    (coordinate : (Fin q → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ x : UnitLiftCube q, |coordinate x.val| ≤ L)
    (x y : UnitLiftCube q)
    (h : unitStripIndex K L β r hβ.le coordinate hL x =
      unitStripIndex K L β r hβ.le coordinate hL y) :
    |coordinate x.val - coordinate y.val| < 1 / ((K : ℝ) * β ^ r) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hm : 0 < (K : ℝ) * β ^ r := mul_pos hKr (pow_pos hβ _)
  have hx : 0 ≤ coordinate x.val + L := by linarith [(abs_le.mp (hL x)).1]
  have hy : 0 ≤ coordinate y.val + L := by linarith [(abs_le.mp (hL y)).1]
  have hf : ⌊(K : ℝ) * β ^ r * (coordinate x.val + L)⌋₊ =
      ⌊(K : ℝ) * β ^ r * (coordinate y.val + L)⌋₊ := congrArg Fin.val h
  have hh := natFloor_eq_abs_sub_lt_one _ _ (mul_nonneg hm.le hx) (mul_nonneg hm.le hy) hf
  have hid : (K : ℝ) * β ^ r * (coordinate x.val + L) -
      (K : ℝ) * β ^ r * (coordinate y.val + L) =
    ((K : ℝ) * β ^ r) * (coordinate x.val - coordinate y.val) := by ring
  rw [hid, abs_mul, abs_of_pos hm] at hh
  apply (lt_div_iff₀ hm).mpr
  simpa only [mul_comm] using hh

theorem realMatrixOrbit_split_sub_bound
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 0 ≤ β)
    (D : StableEigenlinesDecomposition A β) (x y : Fin q → ℝ) (k : ℕ) :
    ‖realMatrixOrbit A x k - realMatrixOrbit A y k‖ ≤
      |D.coordinate x - D.coordinate y| * β ^ k * ‖D.eigenvector‖ +
        D.bound * ‖x - y‖ := by
  have hdiff : realMatrixOrbit A x k - realMatrixOrbit A y k =
      realMatrixOrbit A (x - y) k := (map_sub (realMatrixMap A ^ k) x y).symm
  have hsplit : realMatrixOrbit A (x - y) k =
      ((D.coordinate x - D.coordinate y) * β ^ k) • D.eigenvector +
        realMatrixOrbit A ((x - y) - D.coordinate (x - y) • D.eigenvector) k := by
    have hid : x - y = D.coordinate (x - y) • D.eigenvector +
        ((x - y) - D.coordinate (x - y) • D.eigenvector) := by abel
    nth_rw 1 [hid]
    change (realMatrixMap A ^ k) (_ + _) = _
    rw [map_add, map_smul]
    change D.coordinate (x - y) • realMatrixOrbit A D.eigenvector k + _ = _
    rw [realMatrixOrbit_eigen A β D.eigenvector D.eigen, map_sub, smul_smul]
    rfl
  rw [hdiff, hsplit]
  calc
    _ ≤ ‖((D.coordinate x - D.coordinate y) * β ^ k) • D.eigenvector‖ +
        ‖realMatrixOrbit A ((x - y) - D.coordinate (x - y) • D.eigenvector) k‖ := norm_add_le _ _
    _ = |D.coordinate x - D.coordinate y| * β ^ k * ‖D.eigenvector‖ +
        ‖realMatrixOrbit A ((x - y) - D.coordinate (x - y) • D.eigenvector) k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ _)]
    _ ≤ _ := add_le_add le_rfl (D.stable k (x - y))

theorem unitQuantizedCell_orbit_dist_le
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 ≤ β)
    (D : StableEigenlinesDecomposition A β)
    (K : ℕ) (hK : 0 < K) (L : ℝ) (r : ℕ)
    (hL : ∀ x : UnitLiftCube q, |D.coordinate x.val| ≤ L)
    (x y : UnitLiftCube q)
    (hcell : unitQuantizedCell K hK L β r (le_trans zero_le_one hβ) D.coordinate hL x =
      unitQuantizedCell K hK L β r (le_trans zero_le_one hβ) D.coordinate hL y)
    (k : ℕ) (hk : k ≤ r) :
    ‖realMatrixOrbit A x.val k - realMatrixOrbit A y.val k‖ ≤
      (‖D.eigenvector‖ + D.bound) / (K : ℝ) := by
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hgrid := unitGridIndex_norm_sub_lt K hK x y (congrArg Prod.fst hcell)
  have hstrip := unitStripIndex_coordinate_sub_lt K hK L β hβ0 r D.coordinate hL x y
    (congrArg Prod.snd hcell)
  have hexpand : |D.coordinate x.val - D.coordinate y.val| * β ^ k ≤ 1 / (K : ℝ) := by
    apply (le_div_iff₀ hKr).mpr
    have hp : β ^ k ≤ β ^ r := pow_le_pow_right₀ hβ hk
    have hh := (lt_div_iff₀ (mul_pos hKr (pow_pos hβ0 _))).mp hstrip
    have hm := mul_le_mul_of_nonneg_left hp (abs_nonneg (D.coordinate x.val - D.coordinate y.val))
    nlinarith [mul_le_mul_of_nonneg_right hm hKr.le]
  calc
    _ ≤ |D.coordinate x.val - D.coordinate y.val| * β ^ k * ‖D.eigenvector‖ +
        D.bound * ‖x.val - y.val‖ := realMatrixOrbit_split_sub_bound A β hβ0.le D x.val y.val k
    _ ≤ (1 / (K : ℝ)) * ‖D.eigenvector‖ + D.bound * (1 / (K : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_right hexpand (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hgrid.le D.bound_nonneg)
    _ = _ := by ring

theorem cubeWordsOn_unitLiftCube_quantized_bound
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 ≤ β)
    (D : StableEigenlinesDecomposition A β)
    (J : ℕ) (hJ : 0 < J) (K : ℕ) (hK : 0 < K)
    (hsmall : (‖D.eigenvector‖ + D.bound) / (K : ℝ) < 1 / (J : ℝ))
    (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ x : UnitLiftCube q, |D.coordinate x.val| ≤ L)
    (r : ℕ) (θ : Fin q → ℝ) :
    ((cubeWordsOn A J hJ θ r (unitLiftCube q)).card : ℝ) ≤
      (K : ℝ) ^ q * (2 * (K : ℝ) * L + 1) * β ^ r *
        (((q : ℝ) + 1) * (2 * (r : ℝ) * q + 1) ^ q) := by
  let N := unitStripCount K L β r
  let C := (Fin q → Fin K) × Fin N
  let cell : UnitLiftCube q → C :=
    unitQuantizedCell K hK L β r (le_trans zero_le_one hβ) D.coordinate hL
  let zeroLift : UnitLiftCube q := ⟨0, fun _ => by simp⟩
  let cellReal : (Fin q → ℝ) → C := fun x =>
    if hx : x ∈ unitLiftCube q then cell ⟨x, hx⟩ else cell zeroLift
  let reference : C → (Fin q → ℝ) := fun c =>
    if hc : ∃ x : UnitLiftCube q, cell x = c then (Classical.choose hc).val else 0
  have hclose : ∀ x ∈ unitLiftCube q, ∀ k : Fin r,
      ‖realMatrixOrbit A x k.val - realMatrixOrbit A (reference (cellReal x)) k.val‖ <
        1 / (J : ℝ) := by
    intro x hx k
    let x' : UnitLiftCube q := ⟨x, hx⟩
    have hex : ∃ y : UnitLiftCube q, cell y = cell x' := ⟨x', rfl⟩
    have hchosen : cell (Classical.choose hex) = cell x' := Classical.choose_spec hex
    have hreference : reference (cellReal x) = (Classical.choose hex).val := by
      have hcx : cellReal x = cell x' := by simp only [cellReal, dif_pos hx]; rfl
      rw [hcx]
      dsimp only [reference]
      rw [dif_pos hex]
    rw [hreference]
    exact (unitQuantizedCell_orbit_dist_le A β hβ D K hK L r hL x'
      (Classical.choose hex) hchosen.symm k.val k.isLt.le).trans_lt hsmall
  have hcount := cubeWordsOn_card_le_cell_cover A J hJ θ (unitLiftCube q)
    cellReal reference hclose
  have hcardC : Fintype.card C = K ^ q * N := by
    simp only [C, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [hcardC] at hcount
  have hcountR : ((cubeWordsOn A J hJ θ r (unitLiftCube q)).card : ℝ) ≤
      ((K : ℝ) ^ q * (N : ℝ)) * (((q : ℝ) + 1) * (2 * (r : ℝ) * q + 1) ^ q) := by
    exact_mod_cast hcount
  have hN : (N : ℝ) ≤ (2 * (K : ℝ) * L + 1) * β ^ r := by
    have hfloor := Nat.floor_le (show 0 ≤ 2 * (K : ℝ) * L * β ^ r by positivity)
    have hp : 1 ≤ β ^ r := one_le_pow₀ hβ
    dsimp [N, unitStripCount]
    push_cast
    nlinarith
  calc
    _ ≤ ((K : ℝ) ^ q * (N : ℝ)) *
        (((q : ℝ) + 1) * (2 * (r : ℝ) * q + 1) ^ q) := hcountR
    _ ≤ ((K : ℝ) ^ q * ((2 * (K : ℝ) * L + 1) * β ^ r)) *
        (((q : ℝ) + 1) * (2 * (r : ℝ) * q + 1) ^ q) := by
      gcongr
    _ = _ := by ring

/-- The paper's polynomial exponent q and exponential rate β follow from
the explicit stable splitting, uniformly in all partition translations. -/
theorem cubeWordsOn_growth_of_stableSplit
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (D : StableEigenlinesDecomposition A β) (J : ℕ) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ∀ θ : Fin q → ℝ,
      ((cubeWordsOn A J hJ θ r (unitLiftCube q)).card : ℝ) ≤
        C * ((q : ℝ) * r + 1) ^ q * β ^ r := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hnorm : 0 ≤ ‖D.eigenvector‖ + D.bound := add_nonneg (norm_nonneg _) D.bound_nonneg
  obtain ⟨K, hKbig⟩ := exists_nat_gt ((J : ℝ) * (‖D.eigenvector‖ + D.bound) + 1)
  have hKr : (0 : ℝ) < K := by nlinarith [mul_nonneg hJr.le hnorm]
  have hK : 0 < K := by exact_mod_cast hKr
  have hsmall : (‖D.eigenvector‖ + D.bound) / (K : ℝ) < 1 / (J : ℝ) := by
    apply (div_lt_div_iff₀ hKr hJr).mpr
    nlinarith
  let L := ‖D.coordinate.toContinuousLinearMap‖
  have hL0 : 0 ≤ L := norm_nonneg _
  have hL : ∀ x : UnitLiftCube q, |D.coordinate x.val| ≤ L :=
    linear_coordinate_bound_on_unitCube D.coordinate
  let C := (K : ℝ) ^ q * (2 * (K : ℝ) * L + 1) * ((q : ℝ) + 1) * 2 ^ q
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro r θ
  have hraw := cubeWordsOn_unitLiftCube_quantized_bound A β hβ.le D J hJ K hK hsmall
    L hL0 hL r θ
  have hpoly : (2 * (r : ℝ) * q + 1) ^ q ≤ 2 ^ q * ((q : ℝ) * r + 1) ^ q := by
    calc
      _ ≤ (2 * ((q : ℝ) * r + 1)) ^ q := by
        gcongr
        nlinarith
      _ = _ := mul_pow _ _ _
  calc
    _ ≤ (K : ℝ) ^ q * (2 * (K : ℝ) * L + 1) * β ^ r *
        (((q : ℝ) + 1) * (2 * (r : ℝ) * q + 1) ^ q) := hraw
    _ ≤ (K : ℝ) ^ q * (2 * (K : ℝ) * L + 1) * β ^ r *
        (((q : ℝ) + 1) * (2 ^ q * ((q : ℝ) * r + 1) ^ q)) := by
      gcongr
    _ = C * ((q : ℝ) * r + 1) ^ q * β ^ r := by dsimp [C]; ring

/-- The actual nonempty joined atoms on the whole torus, including those
that consist entirely of boundary points. -/
def cubeTorusWords (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (r : ℕ) : Finset (Fin r → Fin q → Fin J) :=
  univ.filter (fun w => (cubeItineraryAtom A J hJ θ r w).Nonempty)

theorem cubeTorusWords_eq_unitLiftCube
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (r : ℕ) :
    cubeTorusWords A J hJ θ r = cubeWordsOn A J hJ θ r (unitLiftCube q) := by
  ext w
  simp only [cubeTorusWords, mem_filter, mem_univ, true_and, mem_cubeWordsOn,
    cubeItineraryAtom, Set.nonempty_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx⟩
    let lift : Fin q → ℝ := fun i => LambertDigits.Digits.Laws.circleRep (x i)
    have hlift : lift ∈ unitLiftCube q := fun i => LambertDigits.Digits.Laws.circleRep_mem (x i)
    have hquot : torusQuotient lift = x := by
      funext i
      exact LambertDigits.Digits.Laws.coe_circleRep (x i)
    exact ⟨lift, hlift, by rw [hquot]; exact hx⟩
  · rintro ⟨x, _hx, hword⟩
    exact ⟨torusQuotient x, hword⟩

theorem cubeTorusWords_growth_of_stableSplit
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (D : StableEigenlinesDecomposition A β) (J : ℕ) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ∀ θ : Fin q → ℝ,
      ((cubeTorusWords A J hJ θ r).card : ℝ) ≤
        C * ((q : ℝ) * r + 1) ^ q * β ^ r := by
  simpa only [cubeTorusWords_eq_unitLiftCube] using
    cubeWordsOn_growth_of_stableSplit A β hβ D J hJ

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.unitQuantizedCell_orbit_dist_le
#print axioms LambertDigits.Pisot.Transfer.cubeTorusWords_growth_of_stableSplit
