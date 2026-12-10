import LambertDigits.Resonance.Geometry.Converse.Diophantine
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The literal mantissa cell estimate

The early endpoint separates two concrete remaining obligations: finite
Dirichlet-block counting and the purely numerical paper scales. They are
propositions, never axioms, and are discharged by the later lemmas.
All intervals are closed; this also bounds any interval contained in them.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Resonance.Geometry.Converse

def xi (α : ℝ) (j : ℤ) : ℝ := (⌈(j : ℝ) * α⌉ : ℝ) - (j : ℝ) * α

def phaseCount (α s : ℝ) (Δ : ℕ) (x η : ℝ) : ℝ :=
  (((range Δ).filter (fun h : ℕ => x ≤ Int.fract (s - (h : ℝ) * α) ∧
    Int.fract (s - (h : ℝ) * α) ≤ x + η)).card : ℝ)

def mantissaCount (α : ℝ) (j₀ : ℤ) (Δ : ℕ) (x η : ℝ) : ℝ :=
  (((range Δ).filter (fun h : ℕ => x ≤ xi α (j₀ + (h : ℤ)) ∧
    xi α (j₀ + (h : ℤ)) ≤ x + η)).card : ℝ)

def cellDenominator (κ : ℝ) (Δ : ℕ) : ℕ := ⌊(Δ : ℝ) ^ ((κ - 1) / κ)⌋₊

def cellWidth (κ : ℝ) (Δ : ℕ) : ℝ := (Δ : ℝ) ^ (-1 / (2 * κ))

/-- The finite counting conclusion before any Diophantine or asymptotic
specialization. The same p,q,Q occur in its hypotheses and its error. -/
def OrbitCountingEstimate (α : ℝ) : Prop :=
  ∀ p : ℤ, ∀ q Q : ℕ, 0 < q → q ≤ Q → p.natAbs.Coprime q →
    |α - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * Q) →
    ∀ Δ : ℕ, ∀ s x η : ℝ, 0 ≤ η →
      phaseCount α s Δ x η ≤ (Δ : ℝ) * η + 4 * (Δ : ℝ) / q + q

/-- Only scalar powers and the literal natural floor occur in this
obligation; it contains no orbit, event or mantissa count. -/
def CellScaleEstimate (κ c₀ : ℝ) : Prop :=
  ∀ᶠ Δ : ℕ in atTop, 1 ≤ cellDenominator κ Δ ∧
    ∀ q : ℕ, q ≤ cellDenominator κ Δ →
      (c₀ * (cellDenominator κ Δ : ℝ)) ^ (1 / (κ - 1)) ≤ (q : ℝ) →
      4 * (Δ : ℝ) / q + q ≤ (Δ : ℝ) * cellWidth κ Δ

theorem xi_eq_fract (α : ℝ) (j : ℤ) :
    xi α j = Int.fract (-((j : ℝ) * α)) := by
  unfold xi Int.fract
  rw [Int.floor_neg, Int.cast_neg]
  ring

theorem mantissaCount_eq_phaseCount (α : ℝ) (j₀ : ℤ) (Δ : ℕ) (x η : ℝ) :
    mantissaCount α j₀ Δ x η = phaseCount α (-((j₀ : ℝ) * α)) Δ x η := by
  unfold mantissaCount phaseCount
  apply congrArg (fun T : Finset ℕ => (T.card : ℝ))
  ext h
  simp only [mem_filter, xi_eq_fract, Int.cast_add, Int.cast_natCast]
  have heq : -(((j₀ : ℝ) + (h : ℝ)) * α) = -((j₀ : ℝ) * α) - (h : ℝ) * α := by ring
  rw [heq]

/-- The paper's exact delta-star conclusion, initially with the two
separate finite-count/numerical obligations exposed in the theorem head. -/
theorem cells_of_estimates {α κ c₀ : ℝ}
    (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|)
    (hcount : OrbitCountingEstimate α) (hscales : CellScaleEstimate κ c₀) :
    ∀ᶠ Δ : ℕ in atTop, ∀ j₀ : ℤ, ∀ x η : ℝ, 0 ≤ η → η ≤ cellWidth κ Δ →
      mantissaCount α j₀ Δ x η ≤ 2 * (Δ : ℝ) * cellWidth κ Δ := by
  filter_upwards [hscales] with Δ hΔ
  obtain ⟨p, q, hq, hqQ, hcop, happ, hlower⟩ :=
    exists_reduced_approximation_with_lower hκ hc₀ htype hΔ.1
  intro j₀ x η hη hwidth
  rw [mantissaCount_eq_phaseCount]
  have hfinite := hcount p q (cellDenominator κ Δ) (by omega) hqQ hcop happ
    Δ (-((j₀ : ℝ) * α)) x η hη
  have herr := hΔ.2 q hqQ hlower
  have hmain := mul_le_mul_of_nonneg_left hwidth (Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ)
  nlinarith

theorem cells_literal_of_estimates {α κ c₀ : ℝ}
    (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|)
    (hcount : OrbitCountingEstimate α) (hscales : CellScaleEstimate κ c₀) :
    ∃ Δ₀ : ℕ, ∀ Δ : ℕ, Δ₀ ≤ Δ → ∀ j₀ : ℤ, ∀ x η : ℝ,
      0 ≤ η → η ≤ (Δ : ℝ) ^ (-1 / (2 * κ)) →
      (((range Δ).filter (fun h : ℕ => x ≤ (⌈((j₀ + (h : ℤ) : ℤ) : ℝ) * α⌉ : ℝ) -
          ((j₀ + (h : ℤ) : ℤ) : ℝ) * α ∧
        (⌈((j₀ + (h : ℤ) : ℤ) : ℝ) * α⌉ : ℝ) -
          ((j₀ + (h : ℤ) : ℤ) : ℝ) * α ≤ x + η)).card : ℝ) ≤
        2 * (Δ : ℝ) * (Δ : ℝ) ^ (-1 / (2 * κ)) := by
  obtain ⟨Δ₀, hΔ₀⟩ := eventually_atTop.1 (cells_of_estimates hκ hc₀ htype hcount hscales)
  exact ⟨Δ₀, fun Δ hΔ j₀ x η hη hwidth => hΔ₀ Δ hΔ j₀ x η hη hwidth⟩

/-- A finite interval of integers occupies at most its real length plus one. -/
theorem integer_interval_card_le (u v : ℝ) (huv : u ≤ v) :
    ((Icc ⌈u⌉ ⌊v⌋).card : ℝ) ≤ v - u + 1 := by
  by_cases h : ⌈u⌉ ≤ ⌊v⌋ + 1
  · have hc := Int.card_Icc_of_le ⌈u⌉ ⌊v⌋ h
    have hcR : ((Icc ⌈u⌉ ⌊v⌋).card : ℝ) = (⌊v⌋ : ℝ) + 1 - (⌈u⌉ : ℝ) := by
      exact_mod_cast hc
    rw [hcR]
    linarith [Int.floor_le v, Int.le_ceil u]
  · have hempty : Icc ⌈u⌉ ⌊v⌋ = (∅ : Finset ℤ) := Icc_eq_empty_of_lt (by omega)
    rw [hempty, card_empty, Nat.cast_zero]
    linarith

/-- Integer labels of the perturbed rational grid. The true floor is used. -/
def gridIndex (p : ℤ) (q : ℕ) (α s : ℝ) (h : ℕ) : ℤ :=
  -(h : ℤ) * p - (q : ℤ) * ⌊s - (h : ℝ) * α⌋

theorem gridIndex_injOn {p : ℤ} {q : ℕ} (hcop : p.natAbs.Coprime q)
    (α s : ℝ) : Set.InjOn (gridIndex p q α s) (range q) := by
  intro h hh k hk heq
  have hhq : h < q := mem_range.mp hh
  have hkq : k < q := mem_range.mp hk
  have hpq : IsCoprime (q : ℤ) p :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)
  have hdvd : (q : ℤ) ∣ p * ((h : ℤ) - k) := by
    refine ⟨⌊s - (k : ℝ) * α⌋ - ⌊s - (h : ℝ) * α⌋, ?_⟩
    unfold gridIndex at heq
    nlinarith
  have hd := hpq.dvd_of_dvd_mul_left hdvd
  rcases le_total h k with hhk | hkh
  · have hd' : (q : ℤ) ∣ (k : ℤ) - h := by simpa only [neg_sub] using dvd_neg.mpr hd
    have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ (k : ℤ) - h)
      (by omega : (k : ℤ) - h < q) hd'
    omega
  · have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ (h : ℤ) - k)
      (by omega : (h : ℤ) - k < q) hd
    omega

theorem gridIndex_cast (p : ℤ) {q : ℕ} (hq : 0 < q) (α s : ℝ) (h : ℕ) :
    (gridIndex p q α s h : ℝ) =
      (q : ℝ) * Int.fract (s - (h : ℝ) * α) - (q : ℝ) * s +
        (h : ℝ) * q * (α - (p : ℝ) / q) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold gridIndex Int.fract
  push_cast
  field_simp
  <;> ring

/-- Counting the same true phases using their injective integer grid labels. -/
theorem phaseCount_le_of_index_error {p : ℤ} {q : ℕ}
    (hq : 0 < q) (hcop : p.natAbs.Coprime q) (α s x η E : ℝ)
    (hη : 0 ≤ η) (hE : 0 ≤ E)
    (herr : ∀ h ∈ range q, |(h : ℝ) * q * (α - (p : ℝ) / q)| ≤ E) :
    phaseCount α s q x η ≤ (q : ℝ) * η + 2 * E + 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let u := (q : ℝ) * x - (q : ℝ) * s - E
  let v := (q : ℝ) * (x + η) - (q : ℝ) * s + E
  have huv : u ≤ v := by dsimp [u, v]; nlinarith
  have hmap : Set.MapsTo (gridIndex p q α s)
      ((range q).filter (fun h : ℕ => x ≤ Int.fract (s - (h : ℝ) * α) ∧
        Int.fract (s - (h : ℝ) * α) ≤ x + η)) (Icc ⌈u⌉ ⌊v⌋) := by
    intro h hh
    obtain ⟨hhq, hlo, hhi⟩ := mem_filter.mp hh
    have herror := abs_le.mp (herr h hhq)
    have hid := gridIndex_cast p hq α s h
    have hlo' := mul_le_mul_of_nonneg_left hlo hqR.le
    have hhi' := mul_le_mul_of_nonneg_left hhi hqR.le
    apply mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      dsimp [u]
      linarith
    · apply Int.le_floor.mpr
      dsimp [v]
      linarith
  have hcard := card_le_card_of_injOn (gridIndex p q α s) hmap
    ((gridIndex_injOn hcop α s).mono (by intro h hh; exact (mem_filter.mp hh).1))
  have hcardR : phaseCount α s q x η ≤ ((Icc ⌈u⌉ ⌊v⌋).card : ℝ) := by
    unfold phaseCount
    exact_mod_cast hcard
  have hbound := hcardR.trans (integer_interval_card_le u v huv)
  dsimp [u, v] at hbound
  nlinarith

theorem rational_grid_count {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : p.natAbs.Coprime q) (s x η : ℝ) (hη : 0 ≤ η) :
    phaseCount ((p : ℝ) / q) s q x η ≤ (q : ℝ) * η + 1 := by
  have h := phaseCount_le_of_index_error hq hcop ((p : ℝ) / q) s x η 0 hη
    (by norm_num) (by intro h hh; simp)
  simpa only [mul_zero, add_zero] using h

/-- The approximation error is bounded on every actual block index. -/
theorem index_error_le_one {α : ℝ} {p : ℤ} {q Q : ℕ}
    (hq : 0 < q) (hqQ : q ≤ Q)
    (happ : |α - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * Q))
    {h : ℕ} (hh : h ∈ range q) :
    |(h : ℝ) * q * (α - (p : ℝ) / q)| ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQR : (0 : ℝ) < Q := by exact_mod_cast (lt_of_lt_of_le hq hqQ)
  have hhQ : (h : ℝ) ≤ Q := by exact_mod_cast (mem_range.mp hh).le.trans hqQ
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg h), abs_of_pos hqR]
  calc
    _ ≤ (h : ℝ) * q * (1 / ((q : ℝ) * Q)) :=
      mul_le_mul_of_nonneg_left happ (by positivity)
    _ = (h : ℝ) / Q := by field_simp
    _ ≤ 1 := (div_le_one hQR).mpr hhQ

/-- A closed interval contains at most q*length+3 perturbed grid points;
in particular the paper's q*length+4 bound holds at every starting phase. -/
theorem dirichlet_block_count {α : ℝ} {p : ℤ} {q Q : ℕ}
    (hq : 0 < q) (hqQ : q ≤ Q) (hcop : p.natAbs.Coprime q)
    (happ : |α - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * Q))
    (s x η : ℝ) (hη : 0 ≤ η) :
    phaseCount α s q x η ≤ (q : ℝ) * η + 3 := by
  have h := phaseCount_le_of_index_error hq hcop α s x η 1 hη
    (by norm_num) (fun h hh => index_error_le_one hq hqQ happ hh)
  nlinarith

theorem phaseCount_eq_sum (α s : ℝ) (Δ : ℕ) (x η : ℝ) :
    phaseCount α s Δ x η = ∑ h ∈ range Δ,
      if x ≤ Int.fract (s - (h : ℝ) * α) ∧ Int.fract (s - (h : ℝ) * α) ≤ x + η
      then (1 : ℝ) else 0 := by
  simp only [phaseCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem phaseCount_add (α s : ℝ) (m n : ℕ) (x η : ℝ) :
    phaseCount α s (m + n) x η = phaseCount α s m x η +
      phaseCount α (s - (m : ℝ) * α) n x η := by
  rw [phaseCount_eq_sum, sum_range_add, phaseCount_eq_sum, phaseCount_eq_sum]
  congr 1
  apply sum_congr rfl
  intro h hh
  have heq : s - ((m + h : ℕ) : ℝ) * α = (s - (m : ℝ) * α) - (h : ℝ) * α := by
    push_cast
    ring
  rw [heq]

theorem phaseCount_le_length (α s : ℝ) (Δ : ℕ) (x η : ℝ) :
    phaseCount α s Δ x η ≤ Δ := by
  unfold phaseCount
  exact_mod_cast (card_filter_le (range Δ)
    (fun h : ℕ => x ≤ Int.fract (s - (h : ℝ) * α) ∧
      Int.fract (s - (h : ℝ) * α) ≤ x + η)).trans_eq (card_range Δ)

/-- Full q-blocks and the same final remainder give the finite inequality
printed in the proof of the mantissa lemma. -/
theorem orbitCountingEstimate (α : ℝ) : OrbitCountingEstimate α := by
  intro p q Q hq hqQ hcop happ Δ s x η hη
  have hblock (s' : ℝ) : phaseCount α s' q x η ≤ (q : ℝ) * η + 4 := by
    have h := dirichlet_block_count hq hqQ hcop happ s' x η hη
    linarith
  have hfull : ∀ m : ℕ, ∀ s' : ℝ,
      phaseCount α s' (m * q) x η ≤ (m : ℝ) * ((q : ℝ) * η + 4) := by
    intro m
    induction m with
    | zero => intro s'; simp [phaseCount]
    | succ m ih =>
      intro s'
      rw [Nat.succ_mul, phaseCount_add]
      have hfirst := ih s'
      have hlast := hblock (s' - ((m * q : ℕ) : ℝ) * α)
      push_cast at hlast ⊢
      nlinarith
  have hsplit := phaseCount_add α s ((Δ / q) * q) (Δ % q) x η
  rw [Nat.div_add_mod'] at hsplit
  rw [hsplit]
  have hfirst := hfull (Δ / q) s
  have hlast := phaseCount_le_length α (s - (((Δ / q) * q : ℕ) : ℝ) * α) (Δ % q) x η
  have hdiv : ((Δ / q : ℕ) : ℝ) ≤ (Δ : ℝ) / q := Nat.cast_div_le
  have hmul : ((Δ / q : ℕ) : ℝ) * (q : ℝ) ≤ Δ := by
    exact_mod_cast Nat.div_mul_le_self Δ q
  have hmulη := mul_le_mul_of_nonneg_right hmul hη
  have hrem : ((Δ % q : ℕ) : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt Δ hq).le
  have hfour := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 4)
  rw [← mul_div_assoc] at hfour
  nlinarith

/-- The literal floor and delta-star scales absorb both finite block errors. -/
theorem cellScaleEstimate {κ c₀ : ℝ} (hκ : 2 ≤ κ) (hc₀ : 0 < c₀) :
    CellScaleEstimate κ c₀ := by
  have hk : 0 < κ := by linarith
  have hkm : 0 < κ - 1 := by linarith
  let b : ℝ := (κ - 1) / κ
  let a : ℝ := 1 / (κ - 1)
  let g : ℝ := 1 / (2 * κ)
  let K : ℝ := (c₀ / 2) ^ a
  let C : ℝ := 4 / K + 1
  have hb : 0 < b := div_pos hkm hk
  have ha : 0 < a := one_div_pos.mpr hkm
  have hg : 0 < g := one_div_pos.mpr (mul_pos (by norm_num) hk)
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  have hexp : b * a = 1 / κ := by
    dsimp [b, a]
    field_simp
  have hexpb : 1 - 1 / κ = b := by
    dsimp [b]
    field_simp
  have hexpg : b + g = 1 - g := by
    dsimp [b, g]
    field_simp
    <;> ring
  have hpowb : Tendsto (fun Δ : ℕ => (Δ : ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have hpowg : Tendsto (fun Δ : ℕ => (Δ : ℝ) ^ g) atTop atTop :=
    (tendsto_rpow_atTop hg).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hpowb.eventually (eventually_ge_atTop 2),
    hpowg.eventually (eventually_ge_atTop C)] with Δ hΔ hΔb hΔg
  have hD : (0 : ℝ) < Δ := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hΔ)
  have hDb : (0 : ℝ) < (Δ : ℝ) ^ b := Real.rpow_pos_of_pos hD _
  have hQhi : (cellDenominator κ Δ : ℝ) ≤ (Δ : ℝ) ^ b := Nat.floor_le hDb.le
  have hQlo : (Δ : ℝ) ^ b / 2 ≤ (cellDenominator κ Δ : ℝ) := by
    have hf : (Δ : ℝ) ^ b < (cellDenominator κ Δ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hQone : 1 ≤ cellDenominator κ Δ := by
    have hQoneR : (1 : ℝ) ≤ (cellDenominator κ Δ : ℝ) := by linarith
    exact_mod_cast hQoneR
  refine ⟨hQone, ?_⟩
  intro q hqhi hqlo
  have hqhiR : (q : ℝ) ≤ (Δ : ℝ) ^ b :=
    (show (q : ℝ) ≤ (cellDenominator κ Δ : ℝ) by exact_mod_cast hqhi).trans hQhi
  have hqlo' : K * (Δ : ℝ) ^ (1 / κ) ≤ (q : ℝ) := by
    calc
      K * (Δ : ℝ) ^ (1 / κ) = ((c₀ / 2) * (Δ : ℝ) ^ b) ^ a := by
        rw [Real.mul_rpow (by positivity) hDb.le, ← Real.rpow_mul hD.le, hexp]
      _ ≤ (c₀ * (cellDenominator κ Δ : ℝ)) ^ a := by
        apply Real.rpow_le_rpow (by positivity) _ ha.le
        have h := mul_le_mul_of_nonneg_left hQlo hc₀.le
        nlinarith
      _ ≤ (q : ℝ) := hqlo
  have hden : 0 < K * (Δ : ℝ) ^ (1 / κ) :=
    mul_pos hK (Real.rpow_pos_of_pos hD _)
  have hqpos : (0 : ℝ) < q := hden.trans_le hqlo'
  have hratio : 4 * (Δ : ℝ) / q ≤ (4 / K) * (Δ : ℝ) ^ b := by
    calc
      4 * (Δ : ℝ) / q ≤ 4 * (Δ : ℝ) / (K * (Δ : ℝ) ^ (1 / κ)) :=
        div_le_div_of_nonneg_left (by positivity) hden hqlo'
      _ = (4 / K) * (Δ : ℝ) ^ b := by
        rw [← hexpb, Real.rpow_sub hD, Real.rpow_one]
        field_simp
  have hsmall : 4 * (Δ : ℝ) / q + q ≤ C * (Δ : ℝ) ^ b := by
    dsimp [C]
    nlinarith
  calc
    4 * (Δ : ℝ) / q + q ≤ C * (Δ : ℝ) ^ b := hsmall
    _ ≤ (Δ : ℝ) ^ g * (Δ : ℝ) ^ b := mul_le_mul_of_nonneg_right hΔg hDb.le
    _ = (Δ : ℝ) * cellWidth κ Δ := by
      rw [← Real.rpow_add hD]
      have hsum : g + b = 1 + (-g) := by linarith
      rw [hsum, Real.rpow_add hD, Real.rpow_one]
      congr 1
      unfold cellWidth
      congr 1
      dsimp [g]
      ring

/-- Lemma cells with the manuscript's exact delta-star and no counting or
scale assumption. The finite-type inequality is the sole Diophantine input. -/
theorem cells {α κ c₀ : ℝ} (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|) :
    ∀ᶠ Δ : ℕ in atTop, ∀ j₀ : ℤ, ∀ x η : ℝ, 0 ≤ η → η ≤ cellWidth κ Δ →
      mantissaCount α j₀ Δ x η ≤ 2 * (Δ : ℝ) * cellWidth κ Δ :=
  cells_of_estimates hκ hc₀ htype (orbitCountingEstimate α) (cellScaleEstimate hκ hc₀)

theorem cells_literal {α κ c₀ : ℝ}
    (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|) :
    ∃ Δ₀ : ℕ, ∀ Δ : ℕ, Δ₀ ≤ Δ → ∀ j₀ : ℤ, ∀ x η : ℝ,
      0 ≤ η → η ≤ (Δ : ℝ) ^ (-1 / (2 * κ)) →
      (((range Δ).filter (fun h : ℕ => x ≤ (⌈((j₀ + (h : ℤ) : ℤ) : ℝ) * α⌉ : ℝ) -
          ((j₀ + (h : ℤ) : ℤ) : ℝ) * α ∧
        (⌈((j₀ + (h : ℤ) : ℤ) : ℝ) * α⌉ : ℝ) -
          ((j₀ + (h : ℤ) : ℤ) : ℝ) * α ≤ x + η)).card : ℝ) ≤
        2 * (Δ : ℝ) * (Δ : ℝ) ^ (-1 / (2 * κ)) :=
  cells_literal_of_estimates hκ hc₀ htype (orbitCountingEstimate α) (cellScaleEstimate hκ hc₀)

#print axioms cells_literal_of_estimates
#print axioms gridIndex_injOn
#print axioms rational_grid_count
#print axioms dirichlet_block_count
#print axioms orbitCountingEstimate
#print axioms cellScaleEstimate
#print axioms cells_literal

end LambertDigits.Resonance.Geometry.Converse
