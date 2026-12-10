import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceJointPairMeans
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # The original mean excess with the positive parts omitted -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the original
unit-class and dilation mean with the positive parts omitted. -/
def signedPaperExcess {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (r R : ℕ) (Y : ℝ) : ℝ :=
  (∑ a ∈ words Y (1 / 2), ∑ γ ∈ d.unitClasses r R,
    (d.collision r R γ ((D Y : ℝ) * Y / a) - d.collisionConstant r R γ)) /
      M Y (1 / 2)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), exact finite
identification of the signed original mean. -/
theorem signedPaperExcessEqMeans {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (r R : ℕ) (Y : ℝ) :
    signedPaperExcess d r R Y = ∑ γ ∈ d.unitClasses r R,
      (d.collisionMean r R γ (1 / 2) Y - d.collisionConstant r R γ) := by
  have hM : (M Y (1 / 2) : ℝ) ≠ 0 := by
    exact_mod_cast (M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).ne'
  unfold signedPaperExcess
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro γ hγ
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  change ((∑ a ∈ words Y (1 / 2), d.collision r R γ ((D Y : ℝ) * Y / a)) -
    (M Y (1 / 2) : ℝ) * d.collisionConstant r R γ) / M Y (1 / 2) =
    (∑ a ∈ words Y (1 / 2), d.collision r R γ ((D Y : ℝ) * Y / a)) /
      M Y (1 / 2) - d.collisionConstant r R γ
  field_simp

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the impossible
nonunit classes contribute exactly zero to the signed mean. -/
theorem signedPaperExcessEqAll {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (r R : ℕ) (hr : 0 < r) (hR : 0 < R) (Y : ℝ) :
    signedPaperExcess d r R Y =
      (∑ γ : Fin ((c ^ r) ^ R), d.collisionMean r R γ.val (1 / 2) Y) -
        ∑ γ : Fin ((c ^ r) ^ R), d.collisionConstant r R γ.val := by
  rw [signedPaperExcessEqMeans, sum_sub_distrib]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun γ => d.collisionMean r R γ (1 / 2) Y) ((c ^ r) ^ R)]
    apply sum_subset (filter_subset _ _)
    intro γ hγ hn
    exact d.collisionMean_eq_zero_of_not_coprime r R γ hr hR
      (fun hc => hn (mem_filter.mpr ⟨hγ, hc⟩)) (1 / 2) Y
  · rw [Fin.sum_univ_eq_sum_range (fun γ => d.collisionConstant r R γ) ((c ^ r) ^ R)]
    apply sum_subset (filter_subset _ _)
    intro γ hγ hn
    exact d.collisionConstant_eq_zero_of_not_coprime r R γ hr hR
      (fun hc => hn (mem_filter.mpr ⟨hγ, hc⟩))

/-- A finite family of genuine lower bounds and one aggregate upper
bound force convergence of the aggregate, without pointwise excesses. -/
theorem finiteSumTendstoOfLowerUpper {ι α : Type*} [Fintype ι]
    {l : Filter α} (f : ι → α → ℝ) (v : ι → ℝ)
    (hlower : ∀ i ε, 0 < ε → ∀ᶠ x in l, v i - ε ≤ f i x)
    (hupper : ∀ ε, 0 < ε → ∀ᶠ x in l, (∑ i, f i x) ≤ (∑ i, v i) + ε) :
    Tendsto (fun x => ∑ i, f i x) l (𝓝 (∑ i, v i)) := by
  have hlo (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ x in l, (∑ i, v i) - ε ≤ ∑ i, f i x := by
    let δ := ε / (Fintype.card ι + 1 : ℝ)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hall : ∀ᶠ x in l, ∀ i, v i - δ ≤ f i x := by
      rw [eventually_all]
      exact fun i => hlower i δ hδ
    filter_upwards [hall] with x hx
    have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hx i)
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
    have heq : δ * (Fintype.card ι + 1 : ℝ) = ε :=
      div_mul_cancel₀ _ (by positivity : (Fintype.card ι + 1 : ℝ) ≠ 0)
    nlinarith
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hlo (ε / 2) (by positivity), hupper (ε / 2) (by positivity)]
    with x hl hu
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the literal
signed limsup hypothesis gives the required genuine aggregate pair mean
on the same arbitrary filter of real scales. -/
theorem collisionSumTendstoOfSignedMeanUpper {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (r R : ℕ) (hr : 0 < r) (hR : 0 < R)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hupper : limsup (fun Y : ℝ => (signedPaperExcess d r R Y : EReal)) l ≤ 0) :
    Tendsto (fun Y => ∑ γ : Fin ((c ^ r) ^ R), d.collisionMean r R γ.val (1 / 2) Y) l
      (𝓝 (∑ γ : Fin ((c ^ r) ^ R), d.collisionConstant r R γ.val)) := by
  apply finiteSumTendstoOfLowerUpper
    (fun γ : Fin ((c ^ r) ^ R) => d.collisionMean r R γ.val (1 / 2))
    (fun γ : Fin ((c ^ r) ^ R) => d.collisionConstant r R γ.val)
  · intro γ ε hε
    exact (d.collisionMean_lower r R γ.val hr (1 / 2) (by norm_num) le_rfl ε hε).filter_mono hl
  · intro ε hε
    have hlt : limsup (fun Y : ℝ => (signedPaperExcess d r R Y : EReal)) l < (ε : EReal) :=
      hupper.trans_lt (by exact_mod_cast hε)
    filter_upwards [eventually_lt_of_limsup_lt hlt] with Y hY
    have hY' : signedPaperExcess d r R Y < ε := EReal.coe_lt_coe_iff.mp hY
    rw [signedPaperExcessEqAll d r R hr hR] at hY'
    linarith

#print axioms collisionSumTendstoOfSignedMeanUpper
end LambertDigits.Pairs.Arithmetic
