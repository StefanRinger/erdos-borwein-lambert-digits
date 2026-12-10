import LambertDigits.Resonance.ZeroBlocks.ClassesError

/-! # The finite residue-class estimate with the constants printed in 

The finite Bonferroni theorem is independent of the coefficient class. It
therefore applies unchanged to the divergence class once the actual tuple
comparisons are supplied. The absolute remainder is kept explicit.
-/

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Classical Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:zero:class (Lemma F.24), the exact number of unmarked and
marked subset tests, including the Markov divisor.
-/
def zeroClassTestCount (J : Finset ℕ) (k : ℕ) (M : ℝ) : ℝ :=
  (∑ m ∈ range (2 * k), (J.card.choose m : ℝ)) +
    (∑ j ∈ J, ∑ m ∈ range (2 * k - 2 + 1),
      ((J.erase j).card.choose m : ℝ)) / M

/-- Paper: lem:zero:class (Lemma F.24), the finite inequality with the
paper's two error coefficients and its literal absolute remainder.
-/
theorem zeroClass
    (s J : Finset ℕ) (w : ℕ → ℝ)
    (H : ℕ → ℕ → Prop) (V : ℕ → ℕ → ℝ)
    (p v : ℕ → ℝ) (k : ℕ) (ε R M Φ : ℝ)
    (hk : 2 ≤ k) (hM : 0 < M) (hε : 0 ≤ ε)
    (hw : ∀ n ∈ s, 0 ≤ w n)
    (hV : ∀ j ∈ J, ∀ n ∈ s, 0 ≤ V j n ∧ V j n ≤ 1)
    (hdisjoint : ∀ j ∈ J, ∀ n ∈ s, 0 < V j n → ¬H n j)
    (hp0 : ∀ j ∈ J, 0 ≤ p j)
    (hpquarter : ∀ j ∈ J, p j ≤ 1 / 4)
    (hv : ∀ j ∈ J, 0 ≤ v j)
    (hmean : (∑ j ∈ J, p j) ≤ (k : ℝ) / 10)
    (hΦ : (∑ j ∈ J, v j) ≤ Φ)
    (hraw : ∀ T ⊆ J, T.card ≤ 2 * k →
      |classJointHitMass s w H T - ∏ j ∈ T, p j| ≤
        ε * (∏ j ∈ T, p j) + R)
    (hmarked : ∀ j ∈ J, ∀ T ⊆ J.erase j, T.card + 1 ≤ 2 * k →
      |classJointHitMass s (fun n => w n * V j n) H T -
          v j * ∏ i ∈ T, p i| ≤
        ε * v j * (∏ i ∈ T, p i) + R) :
    (∏ j ∈ J, (1 - p j)) * (1 - 4 * Φ / (3 * M)) -
      (1 + Φ / M) *
        (2 * Real.exp (-((2 * k - 2 : ℕ) : ℝ)) +
          2 * ε * Real.exp ((k : ℝ) / 10)) -
      R * zeroClassTestCount J k M ≤
      classGoodMass s J w H V M := by
  have hbase := LambertDigits.Resonance.ZeroBlocks.class_good_mass_explicit
    s J w H V p v k ε R M Φ hk hM hε hw hV hdisjoint
    hp0 hpquarter hv hmean hΦ hraw hmarked
  have hΦ0 : 0 ≤ Φ := (sum_nonneg hv).trans hΦ
  have herror : 0 ≤ (1 + Φ / M) *
      (Real.exp (-((2 * k - 2 : ℕ) : ℝ)) +
        ε * Real.exp ((k : ℝ) / 10)) := by
    positivity
  dsimp only [zeroClassTestCount]
  nlinarith only [hbase, herror]

/-- Paper: lem:zero:class (Lemma F.24), the actual finite probability
of no hits and a strict bound on the sum of inserted weights.
-/
def zeroClassProbability (s J : Finset ℕ) (H : ℕ → ℕ → Prop)
    (V : ℕ → ℕ → ℝ) (M : ℝ) : ℝ :=
  ((s.filter (fun n => classHitCount J H n = 0 ∧
    (∑ j ∈ J, V j n) < M)).card : ℝ) / s.card

/-- Paper: lem:zero:class (Lemma F.24), normalized counting is precisely
the finite class mass; the strict inequality in the event is unchanged.
-/
theorem zeroClassProbability_eq (s J : Finset ℕ) (H : ℕ → ℕ → Prop)
    (V : ℕ → ℕ → ℝ) (M : ℝ) :
    classGoodMass s J (fun _ => 1 / (s.card : ℝ)) H V M =
      zeroClassProbability s J H V M := by
  simp only [classGoodMass, zeroClassProbability, sum_const, nsmul_eq_mul]
  ring

/-- Paper: lem:zero:class (Lemma F.24), nonnegativity of the explicit
absolute error multiplier.
-/
theorem zeroClassTestCount_nonneg (J : Finset ℕ) (k : ℕ) {M : ℝ}
    (hM : 0 ≤ M) : 0 ≤ zeroClassTestCount J k M := by
  unfold zeroClassTestCount
  positivity

/-- Paper: lem:zero:class (Lemma F.24), only a fixed polynomial in the
actual number of sites is lost when all subset tests are summed.
-/
theorem zeroClassTestCount_le_polynomial (J : Finset ℕ) {k : ℕ} (hk : 1 ≤ k)
    {M : ℝ} (hM : 0 < M) :
    zeroClassTestCount J k M ≤
      (2 * (k : ℝ) * (1 + 1 / M)) * ((J.card : ℝ) + 1) ^ (2 * k + 1) := by
  have hJ : J.card = J.card := rfl
  have hchoose {n m : ℕ} (hn : n ≤ J.card) (hm : m ≤ 2 * k) :
      (n.choose m : ℝ) ≤ ((J.card : ℝ) + 1) ^ (2 * k) := by
    have hnat : n.choose m ≤ (J.card + 1) ^ (2 * k) :=
      (Nat.choose_le_pow n m).trans
        ((Nat.pow_le_pow_left (by omega : n ≤ J.card + 1) m).trans
          (Nat.pow_le_pow_right (by omega : 0 < J.card + 1) hm))
    exact_mod_cast hnat
  have hC0 : (∑ m ∈ range (2 * k), (J.card.choose m : ℝ)) ≤
      (2 * (k : ℝ)) * ((J.card : ℝ) + 1) ^ (2 * k) := by
    calc
      _ ≤ ∑ _m ∈ range (2 * k), ((J.card : ℝ) + 1) ^ (2 * k) := by
        apply sum_le_sum
        intro m hm
        exact hchoose hJ.le (by have := mem_range.mp hm; omega)
      _ = _ := by simp
  have hC1 : (∑ j ∈ J, ∑ m ∈ range (2 * k - 2 + 1), ((J.erase j).card.choose m : ℝ)) ≤
      (J.card : ℝ) * (2 * (k : ℝ)) * ((J.card : ℝ) + 1) ^ (2 * k) := by
    have hinner (j : ℕ) :
        (∑ m ∈ range (2 * k - 2 + 1), ((J.erase j).card.choose m : ℝ)) ≤
          (2 * (k : ℝ)) * ((J.card : ℝ) + 1) ^ (2 * k) := by
      calc
        _ ≤ ∑ _m ∈ range (2 * k - 2 + 1), ((J.card : ℝ) + 1) ^ (2 * k) := by
          apply sum_le_sum
          intro m hm
          exact hchoose ((card_le_card (erase_subset j J)).trans hJ.le)
            (by have := mem_range.mp hm; omega)
        _ = ((2 * k - 2 + 1 : ℕ) : ℝ) * ((J.card : ℝ) + 1) ^ (2 * k) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show 2 * k - 2 + 1 ≤ 2 * k by omega)) (by positivity)
    calc
      _ ≤ ∑ _j ∈ J, (2 * (k : ℝ)) * ((J.card : ℝ) + 1) ^ (2 * k) :=
        sum_le_sum (fun j _ => hinner j)
      _ = _ := by simp [hJ]; ring
  have hbase : (0 : ℝ) ≤ ((J.card : ℝ) + 1) ^ (2 * k) := by positivity
  have hC0' : (∑ m ∈ range (2 * k), (J.card.choose m : ℝ)) ≤
      (2 * (k : ℝ)) * ((J.card : ℝ) + 1) ^ (2 * k + 1) := by
    apply hC0.trans
    have hh := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (J.card : ℝ) + 1 by
      have hs : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
      linarith)
      (show 0 ≤ 2 * (k : ℝ) * ((J.card : ℝ) + 1) ^ (2 * k) by positivity)
    simpa only [mul_one, pow_succ, mul_assoc] using hh
  have hC1' : (∑ j ∈ J, ∑ m ∈ range (2 * k - 2 + 1), ((J.erase j).card.choose m : ℝ)) ≤
      (2 * (k : ℝ)) * ((J.card : ℝ) + 1) ^ (2 * k + 1) := by
    apply hC1.trans
    have hh := mul_le_mul_of_nonneg_left (show (J.card : ℝ) ≤ (J.card : ℝ) + 1 by linarith)
      (show 0 ≤ 2 * (k : ℝ) * ((J.card : ℝ) + 1) ^ (2 * k) by positivity)
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hh
  unfold zeroClassTestCount
  change _ + _ / M ≤ _
  have hdiv := div_le_div_of_nonneg_right hC1' hM.le
  calc
    _ ≤ (2 * (k : ℝ)) * ((J.card : ℝ) + 1) ^ (2 * k + 1) +
        ((2 * (k : ℝ)) * ((J.card : ℝ) + 1) ^ (2 * k + 1)) / M := add_le_add hC0' hdiv
    _ = _ := by ring

/-- Paper: lem:zero:class (Lemma F.24), the exact finite local hypotheses.
The two comparison fields concern tuple tests, including one inserted
weight, rather than the conclusion about the good event.
-/
structure ZeroClassConditions
    (s J : Finset ℕ) (w : ℕ → ℝ)
    (H : ℕ → ℕ → Prop) (V : ℕ → ℕ → ℝ)
    (p v : ℕ → ℝ) (k : ℕ) (ε R Φ : ℝ) : Prop where
  weight_nonneg : ∀ n ∈ s, 0 ≤ w n
  site_bounds : ∀ j ∈ J, ∀ n ∈ s, 0 ≤ V j n ∧ V j n ≤ 1
  disjoint : ∀ j ∈ J, ∀ n ∈ s, 0 < V j n → ¬H n j
  probability_nonneg : ∀ j ∈ J, 0 ≤ p j
  probability_quarter : ∀ j ∈ J, p j ≤ 1 / 4
  model_weight_nonneg : ∀ j ∈ J, 0 ≤ v j
  small_mean : (∑ j ∈ J, p j) ≤ (k : ℝ) / 10
  total_weight : (∑ j ∈ J, v j) ≤ Φ
  unmarked_comparison : ∀ T ⊆ J, T.card ≤ 2 * k →
    |classJointHitMass s w H T - ∏ j ∈ T, p j| ≤
      ε * (∏ j ∈ T, p j) + R
  marked_comparison : ∀ j ∈ J, ∀ T ⊆ J.erase j, T.card + 1 ≤ 2 * k →
    |classJointHitMass s (fun n => w n * V j n) H T -
        v j * ∏ i ∈ T, p i| ≤
      ε * v j * (∏ i ∈ T, p i) + R

/-- Paper: lem:zero:class (Lemma F.24), polynomial decay of the actual
tuple remainder makes the complete finite absolute error vanish.
-/
theorem zeroClassRemainder_tendsto_zero
    (J : ℕ → Finset ℕ) (R : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {M : ℝ} (hM : 0 < M)
    (hR : ∀ᶠ N in atTop, 0 ≤ R N)
    (hsmall : Tendsto (fun N => R N * (((J N).card : ℝ) + 1) ^ (2 * k + 1))
      atTop (𝓝 0)) :
    Tendsto (fun N => R N * zeroClassTestCount (J N) k M) atTop (𝓝 0) := by
  have hlim := hsmall.const_mul (2 * (k : ℝ) * (1 + 1 / M))
  simp only [mul_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hR] with N hRN
    exact mul_nonneg hRN (zeroClassTestCount_nonneg (J N) k hM.le)
  · filter_upwards [hR] with N hRN
    have h := mul_le_mul_of_nonneg_left
      (zeroClassTestCount_le_polynomial (J N) hk hM) hRN
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h

/-- Paper: lem:zero:class (Lemma F.24), the printed inequality with
an error tending to zero uniformly over every residue class. All inputs
are the underlying finite tuple tests and a residue-independent remainder.
-/
theorem zeroClassUniform
    (Q : ℕ → ℕ) (s : (N : ℕ) → Fin (Q N) → Finset ℕ)
    (J : ℕ → Finset ℕ) (w : (N : ℕ) → Fin (Q N) → ℕ → ℝ)
    (H : (N : ℕ) → Fin (Q N) → ℕ → ℕ → Prop)
    (V : (N : ℕ) → Fin (Q N) → ℕ → ℕ → ℝ)
    (p v : (N : ℕ) → Fin (Q N) → ℕ → ℝ)
    (Φ : (N : ℕ) → Fin (Q N) → ℝ) (R : ℕ → ℝ)
    {k : ℕ} (hk : 2 ≤ k) {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hR : ∀ᶠ N in atTop, 0 ≤ R N)
    (hsmall : Tendsto (fun N => R N * (((J N).card : ℝ) + 1) ^ (2 * k + 1))
      atTop (𝓝 0))
    (hconditions : ∀ᶠ N in atTop, ∀ b : Fin (Q N),
      ZeroClassConditions (s N b) (J N) (w N b) (H N b) (V N b)
        (p N b) (v N b) k ε (R N) (Φ N b)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, ∀ b : Fin (Q N),
      (∏ j ∈ J N, (1 - p N b j)) * (1 - 4 * Φ N b / (3 * M)) -
        (1 + Φ N b / M) *
          (2 * Real.exp (-((2 * k - 2 : ℕ) : ℝ)) +
            2 * ε * Real.exp ((k : ℝ) / 10)) - δ ≤
        classGoodMass (s N b) (J N) (w N b) (H N b) (V N b) M := by
  have hlim := zeroClassRemainder_tendsto_zero J R (by omega : 1 ≤ k) hM hR hsmall
  intro δ hδ
  filter_upwards [hconditions, hlim.eventually (gt_mem_nhds hδ)] with N hN herror
  intro b
  have h := hN b
  have hfinite := zeroClass (s N b) (J N) (w N b) (H N b) (V N b)
    (p N b) (v N b) k ε (R N) M (Φ N b) hk hM hε
    h.weight_nonneg h.site_bounds h.disjoint h.probability_nonneg
    h.probability_quarter h.model_weight_nonneg h.small_mean h.total_weight
    h.unmarked_comparison h.marked_comparison
  linarith

#check zeroClass
#check zeroClassProbability_eq
#check zeroClassTestCount_nonneg
#check zeroClassTestCount_le_polynomial
#check zeroClassRemainder_tendsto_zero
#check zeroClassUniform
#print axioms zeroClassTestCount
#print axioms zeroClass
#print axioms zeroClassProbability
#print axioms zeroClassProbability_eq
#print axioms zeroClassTestCount_nonneg
#print axioms zeroClassTestCount_le_polynomial
#print axioms zeroClassRemainder_tendsto_zero
#print axioms zeroClassUniform

end LambertDigits.Normality.Divergence
