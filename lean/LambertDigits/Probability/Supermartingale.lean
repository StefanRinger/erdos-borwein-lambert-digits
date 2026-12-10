import LambertDigits.Probability.Prefixes

/-!
# Finite exponential supermartingales

An analytic and probabilistic component for `prop:inc-dilution`
(Paper 3.7, lines 556–575) and `prop:inc-void`
(Paper 3.11, lines 896–930). The modulus of the Laplace variable allows
both signs. Every bound on random values is required only at points
of positive actual mass.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Probability

/-- Monotonicity of finite expectations on the actual support. -/
theorem expectation_mono_on_support {α : Type*} [Fintype α]
    {p f g : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hfg : ∀ a, p a ≠ 0 → f a ≤ g a) :
    expectation p f ≤ expectation p g := by
  unfold expectation
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : p a = 0
  · simp [ha]
  · exact mul_le_mul_of_nonneg_left (hfg a ha) (hp a)

/-- The elementary exponential estimate used in the paper. -/
theorem exp_le_quadratic {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := (le_abs_self (Real.exp u - 1 - u)).trans
    (Real.abs_exp_sub_one_sub_id_le hu)
  linarith

/-- A single bounded nonnegative increment. Its compensated exponential
moment is at most one; both signs are covered together by `|θ| * C ≤ 1`. -/
theorem exp_compensated_one_step {α : Type*} [Fintype α]
    (p : Law α) (X : α → ℝ) (C θ : ℝ)
    (hX : ∀ a, p.mass a ≠ 0 → 0 ≤ X a ∧ X a ≤ C)
    (hθ : |θ| * C ≤ 1) :
    expectation p.mass (fun a =>
      Real.exp (θ * (X a - expectation p.mass X) -
        θ ^ 2 * C * expectation p.mass X)) ≤ 1 := by
  let μ := expectation p.mass X
  let t := θ * μ + θ ^ 2 * C * μ
  have hpunkt (a : α) (ha : p.mass a ≠ 0) :
      Real.exp (θ * X a) ≤ 1 + θ * X a + θ ^ 2 * C * X a := by
    obtain ⟨hXa, hXC⟩ := hX a ha
    have habs : |θ * X a| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hXa]
      exact (mul_le_mul_of_nonneg_left hXC (abs_nonneg θ)).trans hθ
    have hsq : X a ^ 2 ≤ C * X a := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg θ)
    have hexp := exp_le_quadratic habs
    nlinarith
  have hmittel : expectation p.mass (fun a => Real.exp (θ * X a)) ≤ 1 + t := by
    calc
      _ ≤ expectation p.mass (fun a => 1 + θ * X a + θ ^ 2 * C * X a) :=
        expectation_mono_on_support p.nonneg hpunkt
      _ = 1 + t := by
        rw [expectation_add, expectation_add, expectation_constant,
          expectation_const_mul, expectation_const_mul]
        dsimp [t, μ]
        ring
  calc
    _ = Real.exp (-t) * expectation p.mass (fun a => Real.exp (θ * X a)) := by
      rw [← expectation_const_mul p.mass (fun a => Real.exp (θ * X a))
        (Real.exp (-t))]
      unfold expectation
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      dsimp only
      rw [← Real.exp_add]
      congr 1
      dsimp [t, μ, expectation]
      ring
    _ ≤ Real.exp (-t) * (1 + t) :=
      mul_le_mul_of_nonneg_left hmittel (Real.exp_pos _).le
    _ ≤ Real.exp (-t) * Real.exp t := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa only [add_comm] using Real.add_one_le_exp t
    _ = 1 := by rw [← Real.exp_add]; simp

private theorem sm_sum_div {β : Type*} (T : Finset β) (f : β → ℝ) (b : ℝ) :
    (∑ a ∈ T, f a / b) = (∑ a ∈ T, f a) / b := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

variable {α : Type*} [Fintype α] {k : ℕ}

/-- The actual law normalized on a positive prefix fiber.
No product reference replaces the past. -/
def prefixLaw (P : Law (Fin k → α)) (n : ℕ) (x : Fin k → α)
    (hx : prefixMass P.mass n x ≠ 0) : Law (Fin k → α) where
  mass y := if equalTo n x y then P.mass y / prefixMass P.mass n x else 0
  nonneg y := by
    split_ifs
    · exact div_nonneg (P.nonneg y) (prefix_mass_nonneg P.nonneg n x)
    · exact le_rfl
  sum_eq_one := by
    calc
      _ = ∑ y, (if equalTo n x y then P.mass y else 0) /
          prefixMass P.mass n x := by
        apply Finset.sum_congr rfl
        intro y _
        split_ifs <;> simp
      _ = (∑ y, if equalTo n x y then P.mass y else 0) /
          prefixMass P.mass n x := sm_sum_div _ _ _
      _ = 1 := div_self hx

/-- The expectation bridge between the normalized prefix law and
the finite conditional-expectation operator. -/
theorem prefix_law_expectation (P : Law (Fin k → α)) (n : ℕ)
    (x : Fin k → α) (hx : prefixMass P.mass n x ≠ 0)
    (f : (Fin k → α) → ℝ) :
    expectation (prefixLaw P n x hx).mass f =
      conditionalExpectation P.mass n f x := by
  unfold expectation conditionalExpectation
  rw [← sm_sum_div]
  apply Finset.sum_congr rfl
  intro y _
  dsimp only [prefixLaw]
  split_ifs <;> simp [div_mul_eq_mul_div]

theorem prefix_law_support (P : Law (Fin k → α)) (n : ℕ)
    (x : Fin k → α) (hx : prefixMass P.mass n x ≠ 0)
    {y : Fin k → α} (hy : (prefixLaw P n x hx).mass y ≠ 0) :
    P.mass y ≠ 0 := by
  intro h
  apply hy
  simp [prefixLaw, h]

/-- The conditional one-step theorem, evaluated only at positive actual
path mass. The compensator is known before the step. -/
theorem conditional_exp_compensated (P : Law (Fin k → α)) (n : ℕ)
    (X μ : (Fin k → α) → ℝ) (C θ : ℝ)
    (hμ : predictable n μ)
    (hX : ∀ y, P.mass y ≠ 0 → 0 ≤ X y ∧ X y ≤ C)
    (hmittel : ∀ y, P.mass y ≠ 0 → conditionalExpectation P.mass n X y = μ y)
    (hθ : |θ| * C ≤ 1) (x : Fin k → α) (hx : P.mass x ≠ 0) :
    conditionalExpectation P.mass n (fun y =>
      Real.exp (θ * (X y - μ y) - θ ^ 2 * C * μ y)) x ≤ 1 := by
  have hm : prefixMass P.mass n x ≠ 0 := (prefix_mass_pos P.nonneg n hx).ne'
  let p := prefixLaw P n x hm
  have he : expectation p.mass X = μ x :=
    (prefix_law_expectation P n x hm X).trans (hmittel x hx)
  have hb := exp_compensated_one_step p X C θ
    (fun y hy => hX y (prefix_law_support P n x hm hy)) hθ
  rw [he] at hb
  rw [← prefix_law_expectation P n x hm (fun y =>
    Real.exp (θ * (X y - μ y) - θ ^ 2 * C * μ y))]
  calc
    _ = expectation p.mass (fun y => Real.exp (θ * (X y - μ x) - θ ^ 2 * C * μ x)) := by
      unfold expectation
      apply Finset.sum_congr rfl
      intro y _
      dsimp only
      by_cases hxy : equalTo n x y
      · rw [hμ x y hxy]
      · simp [p, prefixLaw, hxy]
    _ ≤ 1 := hb

/-- The exponential supermartingale before insertion of a deterministic
path bound. The compensation contains the actual predictable compensator.
`θ` may be positive or negative. -/
theorem finite_exponential_supermartingale
    (P : Law (Fin k → α)) (X μ : Fin k → (Fin k → α) → ℝ)
    (C θ : ℝ)
    (hXad : ∀ i, predictable (i.val + 1) (X i))
    (hμ : ∀ i, predictable i.val (μ i))
    (hX : ∀ i x, P.mass x ≠ 0 → 0 ≤ X i x ∧ X i x ≤ C)
    (hmittel : ∀ i x, P.mass x ≠ 0 →
      conditionalExpectation P.mass i.val (X i) x = μ i x)
    (hθ : |θ| * C ≤ 1) :
    expectation P.mass (fun x => Real.exp
      (θ * (∑ i, (X i x - μ i x)) - θ ^ 2 * C * (∑ i, μ i x))) ≤ 1 := by
  let d (i : Fin k) (x : Fin k → α) := θ * (X i x - μ i x) - θ ^ 2 * C * μ i x
  let Z (n : ℕ) (x : Fin k → α) :=
    Real.exp (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < n), d i x)
  have hZvor (n : ℕ) : predictable n (Z n) := by
    intro x y hxy
    dsimp only [Z]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hin := (Finset.mem_filter.mp hi).2
    dsimp only [d]
    rw [hXad i x y (hxy.mono (Nat.succ_le_of_lt hin)),
      hμ i x y (hxy.mono (Nat.le_of_lt hin))]
  have hfilter (i : Fin k) :
      Finset.univ.filter (fun j : Fin k => j.val < i.val + 1) =
        insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  have hZsucc (i : Fin k) (x : Fin k → α) :
      Z (i.val + 1) x = Z i.val x * Real.exp (d i x) := by
    have hi : i ∉ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by simp
    dsimp only [Z]
    rw [hfilter, Finset.sum_insert hi, Real.exp_add]
    ring
  have hs (i : Fin k) (x : Fin k → α) (hx : P.mass x ≠ 0) :
      conditionalExpectation P.mass i.val (Z (i.val + 1)) x ≤ Z i.val x := by
    have he : Z (i.val + 1) = fun y => Z i.val y * Real.exp (d i y) :=
      funext (hZsucc i)
    rw [he, conditional_expectation_mul_predictable P.mass i.val
      (fun y => Real.exp (d i y)) (Z i.val) (hZvor i.val)]
    have hb := conditional_exp_compensated P i.val (X i) (μ i) C θ
      (hμ i) (hX i) (hmittel i) hθ x hx
    calc
      _ ≤ Z i.val x * 1 := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = Z i.val x := mul_one _
  have hiter := supermartingale_iteration P.nonneg Z hs
  have hfull : Finset.univ.filter (fun i : Fin k => i.val < k) = Finset.univ := by
    ext i
    simp
  calc
    _ = expectation P.mass (Z k) := by
      unfold expectation
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      dsimp only [Z, d]
      rw [hfull]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ expectation P.mass (Z 0) := hiter
    _ = 1 := by simp [Z, expectation, P.sum_eq_one]

/-- The path bound `∑ μ ≤ V` is inserted only after supermartingale
iteration. This is exactly the transition supporting both stopped
dilution and the void measure change. -/
theorem exponential_moment_with_path_bound
    (P : Law (Fin k → α)) (X μ : Fin k → (Fin k → α) → ℝ)
    (C θ V : ℝ) (hC : 0 ≤ C)
    (hXad : ∀ i, predictable (i.val + 1) (X i))
    (hμ : ∀ i, predictable i.val (μ i))
    (hX : ∀ i x, P.mass x ≠ 0 → 0 ≤ X i x ∧ X i x ≤ C)
    (hmittel : ∀ i x, P.mass x ≠ 0 →
      conditionalExpectation P.mass i.val (X i) x = μ i x)
    (hθ : |θ| * C ≤ 1)
    (hV : ∀ x, P.mass x ≠ 0 → (∑ i, μ i x) ≤ V) :
    expectation P.mass (fun x => Real.exp (θ * (∑ i, (X i x - μ i x)))) ≤
      Real.exp (θ ^ 2 * C * V) := by
  have hcomp := finite_exponential_supermartingale P X μ C θ
    hXad hμ hX hmittel hθ
  calc
    _ ≤ expectation P.mass (fun x => Real.exp (θ ^ 2 * C * V) *
        Real.exp (θ * (∑ i, (X i x - μ i x)) - θ ^ 2 * C * (∑ i, μ i x))) := by
      apply expectation_mono_on_support P.nonneg
      intro x hx
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left (hV x hx) (mul_nonneg (sq_nonneg θ) hC)
      linarith
    _ = Real.exp (θ ^ 2 * C * V) * expectation P.mass (fun x =>
        Real.exp (θ * (∑ i, (X i x - μ i x)) - θ ^ 2 * C * (∑ i, μ i x))) :=
      expectation_const_mul _ _ _
    _ ≤ Real.exp (θ ^ 2 * C * V) * 1 :=
      mul_le_mul_of_nonneg_left hcomp (Real.exp_pos _).le
    _ = Real.exp (θ ^ 2 * C * V) := mul_one _

/-- Centered increments retain mean zero after finite summation. -/
theorem innovation_sum_mean_zero
    (P : Law (Fin k → α)) (X μ : Fin k → (Fin k → α) → ℝ)
    (hmittel : ∀ i x, P.mass x ≠ 0 →
      conditionalExpectation P.mass i.val (X i) x = μ i x) :
    expectation P.mass (fun x => ∑ i, (X i x - μ i x)) = 0 := by
  have he (i : Fin k) : expectation P.mass (μ i) = expectation P.mass (X i) := by
    calc
      _ = expectation P.mass (conditionalExpectation P.mass i.val (X i)) := by
        unfold expectation
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : P.mass x = 0
        · simp [hx]
        · rw [hmittel i x hx]
      _ = expectation P.mass (X i) := conditional_expectation_expectation P.nonneg _ _
  calc
    _ = ∑ i, (expectation P.mass (X i) - expectation P.mass (μ i)) := by
      simp only [expectation, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_comm, Finset.sum_comm (f := fun x i => P.mass x * μ i x)]
    _ = 0 := by simp [he]

#print axioms exp_compensated_one_step
#print axioms finite_exponential_supermartingale
#print axioms exponential_moment_with_path_bound
#print axioms innovation_sum_mean_zero

end LambertDigits.Probability
