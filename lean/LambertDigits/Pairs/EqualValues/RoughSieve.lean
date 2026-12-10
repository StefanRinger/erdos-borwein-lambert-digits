import LambertDigits.Sieve.GeneralSieve
import LambertDigits.Sieve.GeneralProgressionCounting
import LambertDigits.Sieve.AffineResidueClasses
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite sieve adapter for two forms

The existing sieve chain is applied to two affine forms whose slopes
may differ. Their two forbidden residue classes are used directly;
no large global CRT shifts are introduced.

This adapter gives an actual finite upper sieve bound with explicit
relative and absolute errors. Evaluating the Euler product, choosing
the divisibility progression, and absorbing the absolute error are
separate arithmetic steps.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues
open LambertDigits.Sieve LambertDigits.Sieve.RelativeSieve LambertDigits.Arithmetic.Model.ModelBandExpansion

/-- The fixed parameter 16 suffices for two forbidden classes. -/
theorem sieve_epsilon_two_sixteen_le : sieveEpsilon 2 16 ≤ 1 := by
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have he4 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by
    simpa using Real.exp_nat_mul (1 : ℝ) 4
  have hp4 : Real.exp 1 ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ he0 he3 4
  have hdiv : Real.exp 1 / 8 ≤ (3 : ℝ) / 8 :=
    div_le_div_of_nonneg_right he3 (by norm_num)
  have hp16 : (Real.exp 1 / 8) ^ 16 ≤ ((3 : ℝ) / 8) ^ 16 :=
    pow_le_pow_left₀ (by positivity) hdiv 16
  have hnorm : Real.exp 1 * (2 : ℝ) / 16 = Real.exp 1 / 8 := by ring
  simp only [sieveEpsilon, Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num,
    he4, hnorm]
  calc
    4 * Real.exp 1 ^ 4 * (Real.exp 1 / 8) ^ 16 ≤
        4 * (3 : ℝ) ^ 4 * ((3 : ℝ) / 8) ^ 16 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp4 (by norm_num)) hp16
        (by positivity) (by positivity)
    _ ≤ 1 := by norm_num

/-- A relative sieve for any two distinct residue classes per prime.
The comparison mass X is the exact number of index values. -/
theorem two_residue_sieve (N z : ℝ)
    (hN : 1 ≤ N) (hlog : 2 ≤ Real.log N) (hz : 1 ≤ z)
    (k : ℕ) (hk : Even k) (hk4 : 4 ≤ k) (hε : sieveEpsilon 2 k ≤ 1)
    (hupper : z ≤ N ^ ((8 * (k : ℝ) + 16)⁻¹))
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ max 4 sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ z)
    (X : ℕ) (r : ∀ p : ↥P, Fin 2 → Fin p.val)
    (hr : ∀ p, Function.Injective (r p)) :
    |(((range X).filter (fun n => ∀ p ∈ P,
          ¬residueClassesHits P r n p)).card : ℝ) -
      (X : ℝ) * ∏ p ∈ P, (1 - (2 : ℝ) / p)| ≤
        (sieveEpsilon 2 k / 2) * (X : ℝ) *
          (∏ p ∈ P, (1 - (2 : ℝ) / p)) +
            N ^ (1 / 4 : ℝ) * (Real.log N) ^ 3 := by
  have hcnt (S : Finset ℕ) (hSP : S ⊆ P) :
      |(∑ n ∈ range X, allHits S (residueClassesHits P r n)) -
        (X : ℝ) * ∏ p ∈ S, ((2 : ℝ) / p)| ≤ (2 : ℝ) ^ S.card := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      all_hits_residue_classes_sum_error X P S (fun p hp => (hP p hp).1) hSP r hr
  have hP' : ∀ p ∈ P, p.Prime ∧
      max (2 * (2 : ℝ)) sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ z := by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using hP
  simpa only [Nat.cast_ofNat, Nat.reduceAdd] using
    sieve_window N z hN hlog hz k hk 2 (by decide) hk4 hε hupper P hP'
      (range X) (residueClassesHits P r) (X : ℝ) (Nat.cast_nonneg X) hcnt

/-- An affine form on the unchanged natural-number index interval. -/
def affineValue (A : Fin 2 → ℕ) (b : Fin 2 → ℤ) (j : ℕ) (i : Fin 2) : ℤ :=
  b i + (A i : ℤ) * (j : ℤ)

/-- The determinant controls whether the two roots coincide. -/
def affineDet (A : Fin 2 → ℕ) (b : Fin 2 → ℤ) : ℤ :=
  (A 0 : ℤ) * b 1 - (A 1 : ℤ) * b 0

/-- Elimination of the index term is an exact ring identity. -/
theorem affineDet_eq_combination (A : Fin 2 → ℕ) (b : Fin 2 → ℤ) (j : ℕ) :
    affineDet A b = (A 0 : ℤ) * affineValue A b j 1 -
      (A 1 : ℤ) * affineValue A b j 0 := by
  unfold affineDet affineValue
  ring

/-- The individual roots; each coordinate may have its own slope. -/
def affineRoots (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A : Fin 2 → ℕ) (b : Fin 2 → ℤ)
    (hcop : ∀ p ∈ P, ∀ i : Fin 2, p.Coprime (A i)) :
    ∀ p : ↥P, Fin 2 → Fin p.val :=
  fun p i => AffineResidueClasses.site p.val (A i) (hP p.val p.property)
    (hcop p.val p.property i) (b i) (fun _ : Fin 2 => 0) i

/-- Exact divisibility characterization of each individual affine form. -/
theorem affineValue_dvd_iff (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A : Fin 2 → ℕ) (b : Fin 2 → ℤ)
    (hcop : ∀ p ∈ P, ∀ i : Fin 2, p.Coprime (A i))
    (p : ↥P) (j : ℕ) (i : Fin 2) :
    (p.val : ℤ) ∣ affineValue A b j i ↔
      j % p.val = (affineRoots P hP A b hcop p i).val := by
  simpa only [affineValue, affineRoots, add_zero] using
    AffineResidueClasses.divisible_iff p.val (A i) (hP p.val p.property)
      (hcop p.val p.property i) (b i) (fun _ : Fin 2 => 0) j i

/-- The canonical representative is an actual root. -/
theorem affineRoot_satisfies (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A : Fin 2 → ℕ) (b : Fin 2 → ℤ)
    (hcop : ∀ p ∈ P, ∀ i : Fin 2, p.Coprime (A i))
    (p : ↥P) (i : Fin 2) :
    (p.val : ℤ) ∣ affineValue A b (affineRoots P hP A b hcop p i).val i := by
  simpa only [affineValue, affineRoots, add_zero] using
    AffineResidueClasses.site_satisfies p.val (A i) (hP p.val p.property)
      (hcop p.val p.property i) (b i) (fun _ : Fin 2 => 0) i

/-- A determinant not divisible by p rules out a common root. -/
theorem affineRoots_zero_ne_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A : Fin 2 → ℕ) (b : Fin 2 → ℤ)
    (hcop : ∀ p ∈ P, ∀ i : Fin 2, p.Coprime (A i))
    (p : ↥P) (hdet : ¬(p.val : ℤ) ∣ affineDet A b) :
    affineRoots P hP A b hcop p 0 ≠ affineRoots P hP A b hcop p 1 := by
  intro heq
  have h0 := affineRoot_satisfies P hP A b hcop p 0
  have h1 := affineRoot_satisfies P hP A b hcop p 1
  rw [← heq] at h1
  apply hdet
  rw [affineDet_eq_combination A b (affineRoots P hP A b hcop p 0).val]
  exact dvd_sub (dvd_mul_of_dvd_right h1 (A 0 : ℤ))
    (dvd_mul_of_dvd_right h0 (A 1 : ℤ))

/-- The two coordinates give an injective family of residue classes. -/
theorem affineRoots_injective (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A : Fin 2 → ℕ) (b : Fin 2 → ℤ)
    (hcop : ∀ p ∈ P, ∀ i : Fin 2, p.Coprime (A i))
    (hdet : ∀ p ∈ P, ¬(p : ℤ) ∣ affineDet A b) :
    ∀ p : ↥P, Function.Injective (affineRoots P hP A b hcop p) := by
  intro p i j hij
  have h01 := affineRoots_zero_ne_one P hP A b hcop p (hdet p.val p.property)
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (h01 hij)
  · exact False.elim (h01 hij.symm)
  · rfl

/-- The sieve comparison applies directly to two affine forms.
No bound on their constants or determinant is needed. -/
theorem affine_pair_sieve (N z : ℝ)
    (hN : 1 ≤ N) (hlog : 2 ≤ Real.log N) (hz : 1 ≤ z)
    (k : ℕ) (hk : Even k) (hk4 : 4 ≤ k) (hε : sieveEpsilon 2 k ≤ 1)
    (hupper : z ≤ N ^ ((8 * (k : ℝ) + 16)⁻¹))
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ max 4 sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ z)
    (X : ℕ) (A : Fin 2 → ℕ) (b : Fin 2 → ℤ)
    (hcop : ∀ p ∈ P, ∀ i : Fin 2, p.Coprime (A i))
    (hdet : ∀ p ∈ P, ¬(p : ℤ) ∣ affineDet A b) :
    |(((range X).filter (fun j => ∀ p ∈ P, ∀ i : Fin 2,
          ¬(p : ℤ) ∣ affineValue A b j i)).card : ℝ) -
      (X : ℝ) * ∏ p ∈ P, (1 - (2 : ℝ) / p)| ≤
        (sieveEpsilon 2 k / 2) * (X : ℝ) *
          (∏ p ∈ P, (1 - (2 : ℝ) / p)) +
            N ^ (1 / 4 : ℝ) * (Real.log N) ^ 3 := by
  let hp : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  let r := affineRoots P hp A b hcop
  have hr : ∀ p, Function.Injective (r p) :=
    affineRoots_injective P hp A b hcop hdet
  have hs := two_residue_sieve N z hN hlog hz k hk hk4 hε hupper P hP X r hr
  have havoid (j : ℕ) : (∀ p ∈ P, ¬residueClassesHits P r j p) ↔
      ∀ p ∈ P, ∀ i : Fin 2, ¬(p : ℤ) ∣ affineValue A b j i := by
    constructor
    · intro h p hpP i hd
      apply h p hpP
      apply (residue_classes_hits_val P r j ⟨p, hpP⟩).mpr
      exact ⟨i, (affineValue_dvd_iff P hp A b hcop ⟨p, hpP⟩ j i).mp hd⟩
    · intro h p hpP hh
      obtain ⟨i, hi⟩ := (residue_classes_hits_val P r j ⟨p, hpP⟩).mp hh
      exact h p hpP i ((affineValue_dvd_iff P hp A b hcop ⟨p, hpP⟩ j i).mpr hi)
  have hcard : ((range X).filter (fun j => ∀ p ∈ P,
      ¬residueClassesHits P r j p)).card =
      ((range X).filter (fun j => ∀ p ∈ P, ∀ i : Fin 2,
        ¬(p : ℤ) ∣ affineValue A b j i)).card := by
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j hj
    exact havoid j
  rw [hcard] at hs
  exact hs

/-- A fixed actual upper-sieve adapter with factor 3/2 and an absolute error.
The remaining arithmetic evaluations are not assumed here. -/
theorem affine_pair_upper_sieve (N z : ℝ)
    (hN : 1 ≤ N) (hlog : 2 ≤ Real.log N) (hz : 1 ≤ z)
    (hupper : z ≤ N ^ (1 / 144 : ℝ))
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ max 4 sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ z)
    (X : ℕ) (A : Fin 2 → ℕ) (b : Fin 2 → ℤ)
    (hcop : ∀ p ∈ P, ∀ i : Fin 2, p.Coprime (A i))
    (hdet : ∀ p ∈ P, ¬(p : ℤ) ∣ affineDet A b) :
    (((range X).filter (fun j => ∀ p ∈ P, ∀ i : Fin 2,
        ¬(p : ℤ) ∣ affineValue A b j i)).card : ℝ) ≤
      (3 / 2 : ℝ) * (X : ℝ) * (∏ p ∈ P, (1 - (2 : ℝ) / p)) +
        N ^ (1 / 4 : ℝ) * (Real.log N) ^ 3 := by
  have hz16 : z ≤ N ^ ((8 * (16 : ℝ) + 16)⁻¹) := by
    norm_num at hupper ⊢
    exact hupper
  have hs := affine_pair_sieve N z hN hlog hz 16 (by decide) (by decide)
    sieve_epsilon_two_sixteen_le hz16 P hP X A b hcop hdet
  have hV : 0 ≤ ∏ p ∈ P, (1 - (2 : ℝ) / p) := by
    apply prod_nonneg
    intro p hp
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (hP p hp).1.pos
    have hp4 : (4 : ℝ) < p := (le_max_left _ _).trans_lt (hP p hp).2.1
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hp0).mpr
    linarith
  have hmass : 0 ≤ (X : ℝ) * (∏ p ∈ P, (1 - (2 : ℝ) / p)) :=
    mul_nonneg (Nat.cast_nonneg X) hV
  have hrel : (sieveEpsilon 2 16 / 2) * (X : ℝ) *
        (∏ p ∈ P, (1 - (2 : ℝ) / p)) ≤
      (1 / 2 : ℝ) * (X : ℝ) * (∏ p ∈ P, (1 - (2 : ℝ) / p)) := by
    have hh := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right sieve_epsilon_two_sixteen_le (by norm_num : (0 : ℝ) ≤ 2))
      hmass
    simpa only [mul_assoc] using hh
  have hu := (abs_le.mp hs).2
  linarith

/-- Two sources with the same two divisibilities lie in one lcm residue class. -/
theorem common_residue_of_two_divisibilities (a b h n m : ℕ)
    (han : a ∣ n) (ham : a ∣ m) (hbn : b ∣ n + h) (hbm : b ∣ m + h) :
    Nat.ModEq (Nat.lcm a b) n m := by
  apply Nat.mod_lcm
  · exact han.modEq_zero_nat.trans ham.zero_modEq_nat
  · apply Nat.ModEq.add_right_cancel' h
    exact hbn.modEq_zero_nat.trans hbm.zero_modEq_nat

/-- An existing source residue represents the same divisibilities.
No additional CRT existence assumption is needed. -/
theorem residue_satisfies_divisibilities (a b h n : ℕ)
    (han : a ∣ n) (hbn : b ∣ n + h) :
    a ∣ n % Nat.lcm a b ∧ b ∣ n % Nat.lcm a b + h := by
  have hmod := Nat.mod_modEq n (Nat.lcm a b)
  have ha := Nat.ModEq.of_dvd (Nat.dvd_lcm_left a b) hmod
  have hb := Nat.ModEq.of_dvd (Nat.dvd_lcm_right a b) hmod
  constructor
  · exact Nat.modEq_zero_iff_dvd.mp (ha.trans han.modEq_zero_nat)
  · exact Nat.modEq_zero_iff_dvd.mp ((hb.add_right h).trans hbn.modEq_zero_nat)

/-- Reconstruction of a source from its residue and quotient index. -/
theorem source_eq_residue_add_period_mul {L n r : ℕ} (hmod : Nat.ModEq L n r) :
    n = r % L + L * (n / L) := by
  calc
    n = n % L + L * (n / L) := (Nat.mod_add_div n L).symm
    _ = r % L + L * (n / L) := by
      have hrem : n % L = r % L := hmod
      rw [hrem]

/-- On a fixed residue class, the quotient index is injective. -/
theorem quotient_injective_on_residue (L r : ℕ) :
    Set.InjOn (fun n : ℕ => n / L) {n | Nat.ModEq L n r} := by
  intro n hn m hm heq
  change n / L = m / L at heq
  rw [source_eq_residue_add_period_mul hn, source_eq_residue_add_period_mul hm, heq]

/-- General finite transport into an unchanged index interval.
The interval may extend above the last actual source. -/
theorem source_card_le_index_filter (S : Finset ℕ) (N L r : ℕ)
    (hS : ∀ n ∈ S, n ≤ N ∧ Nat.ModEq L n r) (P : ℕ → Prop)
    (hP : ∀ n ∈ S, P (n / L)) :
    S.card ≤ ((range (N / L + 1)).filter P).card := by
  apply Finset.card_le_card_of_injOn (fun n => n / L)
  · intro n hn
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, hP n hn⟩
    have hdiv : n / L ≤ N / L := Nat.div_le_div_right (hS n hn).1
    change n / L < N / L + 1
    omega
  · intro n hn m hm heq
    exact quotient_injective_on_residue L r (hS n hn).2 (hS m hm).2 heq

/-- The enlarged index range costs at most a factor of two.
This holds directly for every real source bound x≥L. -/
theorem index_count_le_twice_real_length (x : ℝ) (L : ℕ)
    (hL : 0 < L) (hLx : (L : ℝ) ≤ x) :
    ((⌊x⌋₊ / L + 1 : ℕ) : ℝ) ≤ 2 * (x / (L : ℝ)) := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hx0 : 0 ≤ x := (Nat.cast_nonneg L).trans hLx
  have hdiv : ((⌊x⌋₊ / L : ℕ) : ℝ) ≤ x / (L : ℝ) :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hx0) hLr.le)
  have hone : (1 : ℝ) ≤ x / (L : ℝ) :=
    (le_div_iff₀ hLr).mpr (by simpa using hLx)
  push_cast
  linarith

/-- The two reduced slopes of a divisibility progression. -/
def residualSlopes (a b d : ℕ) : Fin 2 → ℕ :=
  fun i => if i = 0 then b / d else a / d

/-- The two positive residual factors at the start of the progression. -/
def residualStarts (u v : ℕ) : Fin 2 → ℤ :=
  fun i => if i = 0 then (u : ℤ) else (v : ℤ)

/-- The two formulas for the period agree when d|a and d|b. -/
theorem residual_period_comm (a b d : ℕ) (hda : d ∣ a) (hdb : d ∣ b) :
    a * (b / d) = b * (a / d) := by
  calc
    a * (b / d) = (d * (a / d)) * (b / d) :=
      congrArg (fun t : ℕ => t * (b / d)) (Nat.mul_div_cancel' hda).symm
    _ = (d * (b / d)) * (a / d) := by ring
    _ = b * (a / d) :=
      congrArg (fun t : ℕ => t * (a / d)) (Nat.mul_div_cancel' hdb)

/-- The elimination determinant is h/d, in a division-free integer form. -/
theorem residual_det_mul (a b d u v h : ℕ)
    (hda : d ∣ a) (hdb : d ∣ b) (heq : a * u + h = b * v) :
    (d : ℤ) * affineDet (residualSlopes a b d) (residualStarts u v) = (h : ℤ) := by
  have ha : (d : ℤ) * (a / d : ℕ) = (a : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hda
  have hb : (d : ℤ) * (b / d : ℕ) = (b : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdb
  have hh : (a : ℤ) * (u : ℤ) + (h : ℤ) = (b : ℤ) * (v : ℤ) := by
    exact_mod_cast heq
  simp only [affineDet, residualSlopes, residualStarts, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  calc
    (d : ℤ) * ((b / d : ℕ) * (v : ℤ) - (a / d : ℕ) * (u : ℤ)) =
        ((d : ℤ) * (b / d : ℕ)) * (v : ℤ) -
          ((d : ℤ) * (a / d : ℕ)) * (u : ℤ) := by ring
    _ = (b : ℤ) * (v : ℤ) - (a : ℤ) * (u : ℤ) := by rw [ha, hb]
    _ = (h : ℤ) := by linarith

/-- First residual form: multiplying back gives the actual source progression. -/
theorem residual_source_left (a b d u v j : ℕ) :
    (a : ℤ) * affineValue (residualSlopes a b d) (residualStarts u v) j 0 =
      (a * u : ℕ) + (a * (b / d) : ℕ) * (j : ℤ) := by
  simp [affineValue, residualSlopes, residualStarts, Nat.cast_mul]
  ring

/-- Second residual form: the same period and exactly the shift h. -/
theorem residual_source_right (a b d u v h j : ℕ)
    (hda : d ∣ a) (hdb : d ∣ b) (heq : a * u + h = b * v) :
    (b : ℤ) * affineValue (residualSlopes a b d) (residualStarts u v) j 1 =
      (a * u : ℕ) + (a * (b / d) : ℕ) * (j : ℤ) + (h : ℤ) := by
  have hperiod : (a : ℤ) * (b / d : ℕ) = (b : ℤ) * (a / d : ℕ) := by
    exact_mod_cast residual_period_comm a b d hda hdb
  have hh : (a : ℤ) * (u : ℤ) + (h : ℤ) = (b : ℤ) * (v : ℤ) := by
    exact_mod_cast heq
  simp only [affineValue, residualSlopes, residualStarts, show (1 : Fin 2) ≠ 0 by decide,
    ↓reduceIte, Nat.cast_mul]
  calc
    (b : ℤ) * ((v : ℤ) + (a / d : ℕ) * (j : ℤ)) =
        (b : ℤ) * (v : ℤ) + ((b : ℤ) * (a / d : ℕ)) * (j : ℤ) := by ring
    _ = ((a : ℤ) * (u : ℤ) + (h : ℤ)) +
        ((a : ℤ) * (b / d : ℕ)) * (j : ℤ) := by rw [← hh, ← hperiod]
    _ = (a : ℤ) * (u : ℤ) + ((a : ℤ) * (b / d : ℕ)) * (j : ℤ) + (h : ℤ) := by ring

/-- A concrete two-form adapter for the residual factors of n and n+h.
The unsieved prime divisors of a, b, and h are explicitly excluded. -/
theorem residual_pair_upper_sieve (N z : ℝ)
    (hN : 1 ≤ N) (hlog : 2 ≤ Real.log N) (hz : 1 ≤ z)
    (hupper : z ≤ N ^ (1 / 144 : ℝ))
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ max 4 sieveThreshold < (p : ℝ) ∧ (p : ℝ) ≤ z)
    (X a b d u v h : ℕ) (hda : d ∣ a) (hdb : d ∣ b)
    (heq : a * u + h = b * v)
    (havoid : ∀ p ∈ P, ¬p ∣ a ∧ ¬p ∣ b ∧ ¬p ∣ h) :
    (((range X).filter (fun j => ∀ p ∈ P, ∀ i : Fin 2,
        ¬(p : ℤ) ∣ affineValue (residualSlopes a b d) (residualStarts u v) j i)).card : ℝ) ≤
      (3 / 2 : ℝ) * (X : ℝ) * (∏ p ∈ P, (1 - (2 : ℝ) / p)) +
        N ^ (1 / 4 : ℝ) * (Real.log N) ^ 3 := by
  have hcop : ∀ p ∈ P, ∀ i : Fin 2, p.Coprime (residualSlopes a b d i) := by
    intro p hp i
    apply (hP p hp).1.coprime_iff_not_dvd.mpr
    unfold residualSlopes
    split_ifs with hi
    · intro hd
      exact (havoid p hp).2.1 (hd.trans (Nat.div_dvd_of_dvd hdb))
    · intro hd
      exact (havoid p hp).1 (hd.trans (Nat.div_dvd_of_dvd hda))
  have hdet : ∀ p ∈ P, ¬(p : ℤ) ∣
      affineDet (residualSlopes a b d) (residualStarts u v) := by
    intro p hp hd
    have hdh : (p : ℤ) ∣ (h : ℤ) := by
      rw [← residual_det_mul a b d u v h hda hdb heq]
      exact dvd_mul_of_dvd_right hd (d : ℤ)
    apply (havoid p hp).2.2
    exact_mod_cast hdh
  exact affine_pair_upper_sieve N z hN hlog hz hupper P hP X
    (residualSlopes a b d) (residualStarts u v) hcop hdet

#check @LambertDigits.Pairs.EqualValues.affine_pair_upper_sieve
#check @LambertDigits.Pairs.EqualValues.residual_pair_upper_sieve

#print axioms affine_pair_upper_sieve
#print axioms residual_pair_upper_sieve

end LambertDigits.Pairs.EqualValues
