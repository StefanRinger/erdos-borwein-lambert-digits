import LambertDigits.Resonance.HeightMass
import LambertDigits.Resonance.CoverageBands

/-! # Probabilities of the strips retained before decoding the remainder -/

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.Digits.Foundation.EntropyTransfer

def stripConstant (t : ℕ) (d : ℝ) := d * fixedRadiusPoissonConstant 4 / (8 * t)

theorem stripConstant_pos {t : ℕ} (ht : 0 < t) {d : ℝ} (hd : 0 < d) :
    0 < stripConstant t d :=
  div_pos (mul_pos hd (fixedRadiusPoissonConstant_pos 4)) (by positivity)

theorem stripMass (t : ℕ) (ht : 1 ≤ t) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ μ : ℝ in atTop, ∀ (H b x w : ℝ) (r j : ℕ) (v : ℤ),
      d * Real.sqrt μ ≤ H → H ≤ Real.sqrt μ →
      b ≤ (t : ℝ) * (μ + v) - j * (r : ℝ) →
      (t : ℝ) * (μ + v) - j * (r : ℝ) < b + H →
      b - 2 * H ≤ x → x + w ≤ b + H → 2 * (t : ℝ) ≤ w →
      2 * stripConstant t d * w / H ≤
        weightedEventMass (poissonProductWeight (fun _ : Fin 1 => μ))
          {z | x ≤ (cardSize t r v j (z 0) : ℝ) ∧ (cardSize t r v j (z 0) : ℝ) < x + w} := by
  filter_upwards [heightBandMass, eventually_gt_atTop (0 : ℝ)] with μ hm hμ
  intro H b x w r j v hH hH' hp hp' hx hx' hw
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hw0 : 0 < w := by linarith
  have hH0 : 0 < H := (mul_pos hd (Real.sqrt_pos.mpr hμ)).trans_le hH
  let p : ℝ := (t : ℝ) * v - j * (r : ℝ)
  have e : p + t * μ = (t : ℝ) * (μ + v) - j * (r : ℝ) := by dsimp [p]; ring
  have he (n : ℕ) : (cardSize t r v j n : ℝ) = p + (t : ℝ) * n := by
    unfold cardSize p
    push_cast
    ring
  simp_rw [he]
  refine le_trans ?_ (hm t H b p x w ht' hH' (e.symm ▸ hp) (e.symm ▸ hp') hx hx' hw)
  have hroot := Real.sqrt_pos.mpr hμ
  have hc := fixedRadiusPoissonConstant_pos 4
  unfold stripConstant
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hH (mul_pos hc hw0).le]

theorem profileStripHits (t : ℕ) (ht : 1 ≤ t) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ μ : ℝ in atTop, ∀ (H b k : ℝ) (r j L : ℕ) (v : ℤ),
      d * Real.sqrt μ ≤ H → H ≤ Real.sqrt μ →
      b ≤ (t : ℝ) * (μ + v) - j * (r : ℝ) →
      (t : ℝ) * (μ + v) - j * (r : ℝ) < b + H →
      2 * t ≤ L → 8 * (t : ℝ) * L ≤ H → 0 ≤ k →
      (∀ i : ℕ, ((i : ℝ)+1) * (k + (4 * (t : ℝ)+1)*L) ≤ H →
        stripConstant t d * L / H ≤
        weightedEventMass (poissonProductWeight (fun _ : Fin 1 => μ))
          {z | some (cardSize t r v j (z 0)) ∈ modelBottom b k t L i}) ∧
      stripConstant t d ≤
        weightedEventMass (poissonProductWeight (fun _ : Fin 1 => μ))
          {z | some (cardSize t r v j (z 0)) ∈ modelReserve b H t L} := by
  filter_upwards [stripMass t ht d hd, eventually_gt_atTop (0 : ℝ)] with μ h hμ
  intro H b k r j L v hH hH' hp hp' hL hL' hk
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hL0 : 2 * (t : ℝ) ≤ L := by exact_mod_cast hL
  have hc := stripConstant_pos ht hd
  have hH0 : 0 < H := (mul_pos hd (Real.sqrt_pos.mpr hμ)).trans_le hH
  have htL : 0 ≤ (t : ℝ) * L := by positivity
  constructor
  · intro i hi
    let x := b + (i : ℝ) * (k + (4 * (t : ℝ) + 1) * L) + 2 * (t : ℝ) * L
    have h0 : 0 ≤ (i : ℝ) * (k + (4 * (t : ℝ) + 1) * L) := by positivity
    have h1 := h H b x L r j v hH hH' hp hp'
      (by dsimp [x]; linarith) (by dsimp [x]; linarith) hL0
    simp only [modelBottom, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
    refine le_trans ?_ h1
    apply div_le_div_of_nonneg_right _ hH0.le
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · let x := b - 2 * H + 2 * (t : ℝ) * L
    let w := H - 4 * (t : ℝ) * L
    have he : x + w = b - H - 2 * (t : ℝ) * L := by dsimp [x,w]; ring
    have h1 := h H b x w r j v hH hH' hp hp'
      (by dsimp [x]; linarith) (by rw [he]; linarith) (by
        dsimp [w]
        nlinarith [mul_le_mul_of_nonneg_right ht0 (Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
    simp_rw [he] at h1
    simp only [modelReserve, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
    refine le_trans ?_ h1
    apply (le_div_iff₀ hH0).mpr
    have hw : H ≤ 2*w := by dsimp [w]; linarith
    linarith [mul_le_mul_of_nonneg_left hw hc.le]

#print axioms profileStripHits
end LambertDigits.Resonance.Lattice
