import LambertDigits.Probability.Antipinning
import LambertDigits.Probability.VoidPath

/-!
# The void density process on the actual finite prefix tree

All rates come from `F.P s`; zero extension after k is deterministic.
Predictable tests are weighted by the current density.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability
namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

def pNat (s : S) (a : Fin J) (n : ℕ) (x : path J k) : ℝ :=
  if h : n < k then F.p s ⟨n, h⟩ x a else 0

def hitNat (_F : ReadField S J k) (a : Fin J) (n : ℕ) (x : path J k) : ℝ :=
  if h : n < k then hits x ⟨n, h⟩ a else 0

def densityState (B : ℝ) (s : S) (a : Fin J) (n : ℕ) (x : path J k) : VoidState :=
  voidPath B (fun j => F.pNat s a j x) (fun j => F.hitNat a j x) n

def L (B : ℝ) (s : S) (a : Fin J) (n : ℕ) (x : path J k) : ℝ :=
  (F.densityState B s a n x).density

def weightV (B : ℝ) (s : S) (a : Fin J) (n : ℕ) (x : path J k) : ℝ :=
  voidWeight B (fun j => F.pNat s a j x) (fun j => F.hitNat a j x) n

@[simp] theorem pNat_fin (s : S) (a : Fin J) (i : Fin k) (x : path J k) :
    F.pNat s a i.val x = F.p s i x a := by simp [pNat, i.isLt]

@[simp] theorem hitNat_fin (a : Fin J) (i : Fin k) (x : path J k) :
    F.hitNat a i.val x = hits x i a := by simp [hitNat, i.isLt]

theorem pNat_nonneg (s : S) (a : Fin J) (n : ℕ) (x : path J k) :
    0 ≤ F.pNat s a n x := by
  unfold pNat
  split_ifs
  · exact F.p_nonneg _ _ _ _
  · exact le_rfl

theorem p_nat_le_one (s : S) (a : Fin J) (n : ℕ) (x : path J k) :
    F.pNat s a n x ≤ 1 := by
  unfold pNat
  split_ifs
  · exact F.p_le_one _ _ _ _
  · norm_num

theorem hit_nat_binary (a : Fin J) (n : ℕ) (x : path J k) :
    F.hitNat a n x = 0 ∨ F.hitNat a n x = 1 := by
  unfold hitNat
  split_ifs
  · exact hits_zero_or_one _ _ _
  · exact Or.inl rfl

theorem p_nat_predictable (s : S) (a : Fin J) (n : ℕ) :
    predictable n (F.pNat s a n) := by
  unfold pNat
  split_ifs with hn
  · exact F.p_predictable s ⟨n, hn⟩ a
  · exact predictable.constant n 0

theorem hit_nat_adapted (a : Fin J) (n : ℕ) :
    predictable (n + 1) (F.hitNat a n) := by
  intro x y hxy
  unfold hitNat
  split_ifs with hn
  · simp only [hits, hxy ⟨n, hn⟩ (Nat.lt_succ_self n)]
  · rfl

theorem density_state_predictable (B : ℝ) (s : S) (a : Fin J) (n : ℕ) :
    predictable n (F.densityState B s a n) := by
  induction n with
  | zero => intro x y _; rfl
  | succ n ih =>
    intro x y hxy
    change voidStep B (F.pNat s a n x) (F.hitNat a n x) (F.densityState B s a n x) =
      voidStep B (F.pNat s a n y) (F.hitNat a n y) (F.densityState B s a n y)
    rw [ih x y (hxy.mono (Nat.le_succ n)),
      F.p_nat_predictable s a n x y (hxy.mono (Nat.le_succ n)),
      F.hit_nat_adapted a n x y hxy]

theorem l_predictable (B : ℝ) (s : S) (a : Fin J) (n : ℕ) :
    predictable n (F.L B s a n) :=
  (F.density_state_predictable B s a n).comp VoidState.density

theorem weight_v_predictable (B : ℝ) (s : S) (a : Fin J) (n : ℕ) :
    predictable n (F.weightV B s a n) := by
  intro x y hxy
  change (if voidActive B (F.pNat s a n x) (F.densityState B s a n x)
    then F.L B s a n x / (1 - F.pNat s a n x) else 0) =
    (if voidActive B (F.pNat s a n y) (F.densityState B s a n y)
    then F.L B s a n y / (1 - F.pNat s a n y) else 0)
  rw [F.density_state_predictable B s a n x y hxy,
    F.p_nat_predictable s a n x y hxy, F.l_predictable B s a n x y hxy]

@[simp] theorem L_null (B : ℝ) (s : S) (a : Fin J) (x : path J k) :
    F.L B s a 0 x = 1 := rfl

theorem L_nonneg (B : ℝ) (s : S) (a : Fin J) (n : ℕ) (x : path J k) :
    0 ≤ F.L B s a n x :=
  void_density_nonneg B _ _ (fun j => F.hit_nat_binary a j x) n

theorem L_le {B : ℝ} (hB : 1 ≤ B) (s : S) (a : Fin J) (n : ℕ) (x : path J k) :
    F.L B s a n x ≤ 2 * B :=
  void_density_le B _ _ hB (fun j => F.hit_nat_binary a j x) n

theorem weight_v_nonneg (B : ℝ) (s : S) (a : Fin J) (n : ℕ) (x : path J k) :
    0 ≤ F.weightV B s a n x :=
  void_weight_nonneg B _ _ (fun j => F.hit_nat_binary a j x) n

theorem weight_v_le {B : ℝ} (hB : 0 ≤ B) (s : S) (a : Fin J) (n : ℕ) (x : path J k) :
    F.weightV B s a n x ≤ 2 * B := void_weight_le B _ _ hB n

theorem weight_v_path_bound {B : ℝ} (hB : 1 ≤ B)
    (s : S) (a : Fin J) (n : ℕ) (x : path J k) :
    ∑ j ∈ Finset.range n, F.weightV B s a j x * F.pNat s a j x ≤ 2 * B :=
  void_path_bound B _ _ hB (fun j => F.pNat_nonneg s a j x)
    (fun j => F.hit_nat_binary a j x) n

theorem l_increment (B : ℝ) (s : S) (a : Fin J) (n : ℕ) (x : path J k) :
    F.L B s a (n + 1) x - F.L B s a n x =
      F.weightV B s a n x * (F.pNat s a n x - F.hitNat a n x) :=
  void_increment B _ _ n

/-- A Bernoulli innovation against a predictable real test. -/
theorem void_hits_innovation_test (s : S) (a : Fin J) (i : Fin k)
    (g : path J k → ℝ) (hg : predictable i.val g) :
    expectation (F.P s) (fun x => g x * (hits x i a - F.p s i x a)) = 0 := by
  simpa only [hits, p, w, mul_ite, mul_one, mul_zero] using
    innovation_test_null (F.q s) (F.P_nonneg s) i
      (fun _ z => if a ∈ z then (1 : ℝ) else 0)
      (fun _ => predictable.constant i.val _) g hg

/-- The finite martingale property in the form supporting the terminal density test. -/
theorem l_martingale_test (B : ℝ) (s : S) (a : Fin J) (i : Fin k)
    (g : path J k → ℝ) (hg : predictable i.val g) :
    expectation (F.P s) (fun x => g x * F.L B s a (i.val + 1) x) =
      expectation (F.P s) (fun x => g x * F.L B s a i.val x) := by
  have ht := F.void_hits_innovation_test s a i
    (fun x => g x * F.weightV B s a i.val x) (hg.mul (F.weight_v_predictable B s a i.val))
  have he : expectation (F.P s) (fun x => g x * F.L B s a (i.val + 1) x) -
      expectation (F.P s) (fun x => g x * F.L B s a i.val x) =
      -expectation (F.P s) (fun x => (g x * F.weightV B s a i.val x) *
        (hits x i a - F.p s i x a)) := by
    rw [← expectation_sub]
    unfold expectation
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have h := F.l_increment B s a i.val x
    simp only [pNat_fin, hitNat_fin] at h
    have hh := congrArg (fun t : ℝ => F.P s x * g x * t) h
    nlinarith only [hh]
  rw [ht, neg_zero] at he
  exact sub_eq_zero.mp he

/-- Testing with terminal density: for every test known before time n,
L_n is the correct weight, not a new entropy reference. -/
theorem L_terminal_test (B : ℝ) (s : S) (a : Fin J) (n : ℕ) (hn : n ≤ k)
    (g : path J k → ℝ) (hg : predictable n g) :
    expectation (F.P s) (fun x => g x * F.L B s a k x) =
      expectation (F.P s) (fun x => g x * F.L B s a n x) := by
  have hsteps : ∀ j, n ≤ j → j ≤ k →
      expectation (F.P s) (fun x => g x * F.L B s a j x) =
        expectation (F.P s) (fun x => g x * F.L B s a n x) := by
    intro j hnj hjk
    induction j, hnj using Nat.le_induction with
    | base => rfl
    | succ j hnj ih =>
      have hj : j < k := lt_of_lt_of_le (Nat.lt_succ_self j) hjk
      exact (F.l_martingale_test B s a ⟨j, hj⟩ g (hg.mono hnj)).trans
        (ih (Nat.le_of_succ_le hjk))
  exact hsteps k hn le_rfl

/-- The cell marginal and initial marginal are preserved by the measure change. -/
theorem l_mean_one (B : ℝ) (s : S) (a : Fin J) :
    expectation (F.P s) (F.L B s a k) = 1 := by
  have h := F.L_terminal_test B s a 0 (Nat.zero_le k) (fun _ => 1)
    (predictable.constant 0 1)
  simpa [expectation, F.P_sum] using h

end ReadField
end LambertDigits.Probability
