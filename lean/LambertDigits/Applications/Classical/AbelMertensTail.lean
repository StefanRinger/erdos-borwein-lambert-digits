import LambertDigits.Applications.Classical.AbelMertensHead
import Mathlib.NumberTheory.Chebyshev

/-!
# The universal prime tail in the Abel--Mertens transfer

A dyadic decomposition uses only Chebyshev's proved prime-counting bound.
The resulting geometric sum is uniformly bounded at σ = 1/log x. This is
the discrete form of the partial-summation step in the paper.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical
namespace LambertDigits.Applications.Classical

/-- The finite dyadic block `(x·2^k,x·2^(k+1)]`. -/
def primeAbelDyadicBlock (P : Set ℕ) (x σ : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Ioc ⌊x * (2 : ℝ)^k⌋₊ ⌊x * (2 : ℝ)^(k+1)⌋₊,
    selectedPrimeDirichletTerm P (1+σ) n

private theorem dyadic_weight_identity {x : ℝ} (hx : 0 < x) (σ : ℝ) (k : ℕ) :
    (x * (2 : ℝ)^(k+1)) * (x * (2 : ℝ)^k)^(-(1+σ)) =
      2 * x^(-σ) * ((2 : ℝ)^(-σ))^k := by
  have hz : 0 < x * (2 : ℝ)^k := by positivity
  have hid : (x * (2 : ℝ)^k) * (x * (2 : ℝ)^k)^(-(1+σ)) =
      (x * (2 : ℝ)^k)^(-σ) := by
    nth_rw 1 [← Real.rpow_one (x * (2 : ℝ)^k)]
    rw [← Real.rpow_add hz]
    congr 1
    ring
  calc
    _ = 2 * ((x * (2 : ℝ)^k) * (x * (2 : ℝ)^k)^(-(1+σ))) := by
      rw [pow_succ]
      ring
    _ = 2 * (x * (2 : ℝ)^k)^(-σ) := by rw [hid]
    _ = 2 * (x^(-σ) * ((2 : ℝ)^k)^(-σ)) := by
      rw [Real.mul_rpow hx.le (by positivity)]
    _ = _ := by rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Chebyshev's count bounds one entire dyadic block, uniformly in the prime subset. -/
theorem primeAbelDyadicBlock_le (P : Set ℕ) {C X x σ : ℝ}
    (hC : 0 ≤ C)
    (hcount : ∀ y : ℝ, X ≤ y → (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ C * y / Real.log y)
    (hxX : X ≤ x) (hx1 : 1 < x) (hσ : 0 < σ) (k : ℕ) :
    primeAbelDyadicBlock P x σ k ≤
      (2 * C * x^(-σ) / Real.log x) * ((2 : ℝ)^(-σ))^k := by
  let l : ℝ := x * (2 : ℝ)^k
  let u : ℝ := x * (2 : ℝ)^(k+1)
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hl0 : 0 < l := by dsimp [l]; positivity
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hxu : x ≤ u := by
    dsimp [u]
    exact le_mul_of_one_le_right hx0.le (one_le_pow₀ (by norm_num))
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogu : Real.log x ≤ Real.log u := Real.log_le_log hx0 hxu
  let S := (Ioc ⌊l⌋₊ ⌊u⌋₊).filter (fun n : ℕ => n.Prime ∧ n ∈ P)
  have hsub : S ⊆ (⌊u⌋₊).primesLE := by
    intro n hn
    obtain ⟨hnI, hnprime, _⟩ := mem_filter.mp hn
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp hnI).2, hnprime⟩
  have hcard : (S.card : ℝ) ≤ (Nat.primeCounting ⌊u⌋₊ : ℝ) := by
    exact_mod_cast (show S.card ≤ Nat.primeCounting ⌊u⌋₊ by
      simpa only [Nat.primesLE_card_eq_primeCounting] using card_le_card hsub)
  have hcount' : (Nat.primeCounting ⌊u⌋₊ : ℝ) ≤ C * u / Real.log x := by
    calc
      _ ≤ C * u / Real.log u := hcount u (hxX.trans hxu)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hC hu0.le) hlogx hlogu
  calc
    primeAbelDyadicBlock P x σ k = ∑ n ∈ S, (n : ℝ)^(-(1+σ)) := by
      simp only [primeAbelDyadicBlock, S, l, u, sum_filter, selectedPrimeDirichletTerm]
    _ ≤ ∑ _n ∈ S, l^(-(1+σ)) := by
      apply sum_le_sum
      intro n hn
      have hln : l < (n : ℝ) :=
        (Nat.floor_lt hl0.le).mp (mem_Ioc.mp (mem_filter.mp hn).1).1
      exact Real.rpow_le_rpow_of_nonpos hl0 hln.le (by linarith)
    _ = (S.card : ℝ) * l^(-(1+σ)) := by simp
    _ ≤ (C * u / Real.log x) * l^(-(1+σ)) :=
      mul_le_mul_of_nonneg_right (hcard.trans hcount') (Real.rpow_nonneg hl0.le _)
    _ = (C / Real.log x) * (u * l^(-(1+σ))) := by ring
    _ = (C / Real.log x) * (2 * x^(-σ) * ((2 : ℝ)^(-σ))^k) := by
      rw [show u * l^(-(1+σ)) = _ from dyadic_weight_identity hx0 σ k]
    _ = _ := by ring

/-- The dyadic blocks partition the complete finite tail. -/
theorem sum_primeAbelDyadicBlock (P : Set ℕ) {x : ℝ} (hx : 0 ≤ x) (σ : ℝ) (N : ℕ) :
    (∑ k ∈ range N, primeAbelDyadicBlock P x σ k) =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊x*(2 : ℝ)^N⌋₊, selectedPrimeDirichletTerm P (1+σ) n := by
  induction N with
  | zero => simp [primeAbelDyadicBlock]
  | succ N ih =>
    rw [sum_range_succ, ih]
    apply sum_Ioc_consecutive
    · apply Nat.floor_mono
      exact le_mul_of_one_le_right hx (one_le_pow₀ (by norm_num))
    · apply Nat.floor_mono
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hx

private theorem sum_geometric_le_reciprocal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ k ∈ range N, r^k) ≤ 1 / (1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
  have hid := geom_sum_mul r N
  nlinarith [pow_nonneg hr0 N]

/-- The full infinite tail is bounded by the explicit geometric expression. -/
theorem primeAbelTail_le_dyadic (P : Set ℕ) {C X x σ : ℝ}
    (hC : 0 ≤ C)
    (hcount : ∀ y : ℝ, X ≤ y → (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ C*y/Real.log y)
    (hxX : X ≤ x) (hx1 : 1 < x) (hσ : 0 < σ) :
    primeAbelTail P x σ ≤
      (2*C*x^(-σ)/Real.log x) / (1-(2 : ℝ)^(-σ)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hr0 : 0 ≤ (2 : ℝ)^(-σ) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2 : ℝ)^(-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hcoef : 0 ≤ 2*C*x^(-σ)/Real.log x := by positivity
  unfold primeAbelTail
  apply Real.tsum_le_of_sum_range_le
  · intro n
    split_ifs <;> first | exact le_rfl | exact selectedPrimeDirichletTerm_nonneg _ _ _
  · intro T
    obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop ((T : ℝ)/x)).exists
    have hTN : (T : ℝ) < x*(2 : ℝ)^N := by
      have hh := (div_lt_iff₀ hx0).mp hN
      simpa only [mul_comm] using hh
    let S := (range T).filter (fun n : ℕ => x < (n : ℝ))
    have hsub : S ⊆ Ioc ⌊x⌋₊ ⌊x*(2 : ℝ)^N⌋₊ := by
      intro n hn
      obtain ⟨hnT, hnx⟩ := mem_filter.mp hn
      apply mem_Ioc.mpr
      constructor
      · exact (Nat.floor_lt hx0.le).mpr hnx
      · apply Nat.le_floor
        exact (by exact_mod_cast (mem_range.mp hnT) : (n : ℝ) < T).le.trans hTN.le
    calc
      (∑ n ∈ range T, if x < (n : ℝ) then
          selectedPrimeDirichletTerm P (1+σ) n else 0) =
          ∑ n ∈ S, selectedPrimeDirichletTerm P (1+σ) n := by
            simp only [S, sum_filter]
      _ ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊x*(2 : ℝ)^N⌋₊,
          selectedPrimeDirichletTerm P (1+σ) n :=
        sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => selectedPrimeDirichletTerm_nonneg _ _ _)
      _ = ∑ k ∈ range N, primeAbelDyadicBlock P x σ k :=
        (sum_primeAbelDyadicBlock P hx0.le σ N).symm
      _ ≤ ∑ k ∈ range N,
          (2*C*x^(-σ)/Real.log x)*((2 : ℝ)^(-σ))^k :=
        sum_le_sum (fun k _ => primeAbelDyadicBlock_le P hC hcount hxX hx1 hσ k)
      _ = (2*C*x^(-σ)/Real.log x) * ∑ k ∈ range N, ((2 : ℝ)^(-σ))^k := by rw [mul_sum]
      _ ≤ (2*C*x^(-σ)/Real.log x) * (1/(1-(2 : ℝ)^(-σ))) :=
        mul_le_mul_of_nonneg_left (sum_geometric_le_reciprocal hr0 hr1 N) hcoef
      _ = _ := by ring

/-- The geometric denominator is bounded below linearly in a small exponent. -/
theorem one_sub_two_rpow_neg_ge {σ : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    σ * Real.log 2 / 2 ≤ 1-(2 : ℝ)^(-σ) := by
  have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hexp : 1 + σ * Real.log 2 ≤ (2 : ℝ)^σ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    simpa only [mul_comm, add_comm] using Real.add_one_le_exp (σ * Real.log 2)
  have hhalf : (1/2 : ℝ) ≤ (2 : ℝ)^(-σ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : (-1 : ℝ) ≤ -σ)
    simpa only [Real.rpow_neg_one, one_div] using hh
  have hmul : (2 : ℝ)^σ * (2 : ℝ)^(-σ) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hprod := mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-σ))
  have hlow := mul_le_mul_of_nonneg_left hhalf (mul_nonneg hσ hlog)
  nlinarith

/-- Uniform tail bound at the paper's exact choice σ=1/log x. -/
theorem primeAbelTail_le (P : Set ℕ) {C X x : ℝ}
    (hC : 0 ≤ C)
    (hcount : ∀ y : ℝ, X ≤ y → (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ C*y/Real.log y)
    (hxX : X ≤ x) (hxe : Real.exp 1 ≤ x) :
    primeAbelTail P x (1/Real.log x) ≤ 4*C/Real.log 2 := by
  have he : 1 < Real.exp (1 : ℝ) := by simpa using Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num)
  have hx1 : 1 < x := he.trans_le hxe
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hlog : 0 < Real.log x := zero_lt_one.trans_le hlog1
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hσ : 0 < 1/Real.log x := one_div_pos.mpr hlog
  have hσ1 : 1/Real.log x ≤ 1 := (div_le_one hlog).mpr hlog1
  have hden := one_sub_two_rpow_neg_ge hσ.le hσ1
  have hden0 : 0 < (1/Real.log x)*Real.log 2/2 := by positivity
  have hxp : x^(-(1/Real.log x)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith)
  calc
    _ ≤ (2*C*x^(-(1/Real.log x))/Real.log x)/(1-(2 : ℝ)^(-(1/Real.log x))) :=
      primeAbelTail_le_dyadic P hC hcount hxX hx1 hσ
    _ ≤ (2*C/Real.log x)/((1/Real.log x)*Real.log 2/2) := by
      apply div_le_div₀ (by positivity) ?_ hden0 hden
      apply div_le_div_of_nonneg_right _ hlog.le
      nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC]
    _ = _ := by field_simp; ring

/-- Chebyshev supplies a single constant and cutoff for every selected prime set. -/
theorem exists_uniform_primeAbelTail_bound :
    ∃ C X : ℝ, 0 ≤ C ∧ Real.exp 1 ≤ X ∧
      ∀ (P : Set ℕ) (x : ℝ), X ≤ x → primeAbelTail P x (1/Real.log x) ≤ C := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  refine ⟨4*(Real.log 4+1)/Real.log 2, max X₀ (Real.exp 1), by positivity,
    le_max_right _ _, ?_⟩
  intro P x hx
  exact primeAbelTail_le P (by positivity) hX₀
    ((le_max_left _ _).trans hx) ((le_max_right _ _).trans hx)

/-- The compact initial range can also be included: one bound works for every x≥e. -/
theorem exists_uniform_primeAbelTail_bound_from_e :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Set ℕ) (x : ℝ), Real.exp 1 ≤ x →
      primeAbelTail P x (1/Real.log x) ≤ C := by
  obtain ⟨C₀, X, hC₀, hX, hlarge⟩ := exists_uniform_primeAbelTail_bound
  have he : 1 < Real.exp (1 : ℝ) := by
    simpa using Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num)
  have hX1 : 1 < X := he.trans_le hX
  have hlogX : 0 < Real.log X := Real.log_pos hX1
  let σ₀ := 1/Real.log X
  let g : ℕ → ℝ := fun n => (n : ℝ)^(-(1+σ₀))
  have hσ₀ : 0 < σ₀ := one_div_pos.mpr hlogX
  have hg : Summable g := Real.summable_nat_rpow.mpr (by linarith)
  have hg0 (n : ℕ) : 0 ≤ g n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine ⟨C₀ + ∑' n : ℕ, g n, add_nonneg hC₀ (tsum_nonneg hg0), ?_⟩
  intro P x hx
  by_cases hXx : X ≤ x
  · exact (hlarge P x hXx).trans (le_add_of_nonneg_right (tsum_nonneg hg0))
  · have hx1 : 1 < x := he.trans_le hx
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hσ : 0 < 1/Real.log x := one_div_pos.mpr hlogx
    have hσorder : σ₀ ≤ 1/Real.log x :=
      one_div_le_one_div_of_le hlogx
        (Real.log_le_log (zero_lt_one.trans hx1) (lt_of_not_ge hXx).le)
    have hdom (n : ℕ) :
        (if x < (n : ℝ) then selectedPrimeDirichletTerm P (1+1/Real.log x) n else 0) ≤
          g n := by
      split_ifs with hnx
      · unfold selectedPrimeDirichletTerm
        split_ifs with hp
        · exact Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast hp.1.one_lt.le) (by linarith)
        · exact hg0 n
      · exact hg0 n
    have hle := (summable_primeAbelTail_terms P x hσ).tsum_le_tsum hdom hg
    exact hle.trans (le_add_of_nonneg_left hC₀)

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.primeAbelDyadicBlock_le
#print axioms LambertDigits.Applications.Classical.primeAbelTail_le_dyadic
#print axioms LambertDigits.Applications.Classical.exists_uniform_primeAbelTail_bound

#print axioms LambertDigits.Applications.Classical.exists_uniform_primeAbelTail_bound_from_e
