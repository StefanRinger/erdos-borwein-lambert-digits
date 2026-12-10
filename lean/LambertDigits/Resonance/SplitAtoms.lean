import LambertDigits.Resonance.SplitWeights

/-! # Joint word atoms of the full two-class model -/

noncomputable section
open Finset Real
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice.SplitPoisson

variable {a : Fin 2 → ℕ} {d : MultiValueData a}
  {P : Grid} {D : Parameters} (C : ModelData d) (Y s : ℕ)
  (W : C.Dilation Y → Position (C.J Y) → PaperRestRecord 2 (C.D Y))
  (center : Fin 2 → ℤ)
  (F : SiteFunction C) (w : C.Remainder Y s)
  {c B : ℕ}

local notation "A" => picked P D C Y s W center
local notation "S" => selected P D C Y s W center
local notation "E" => pivotCounts P D C Y s W center

theorem code_injective (hB : 0 < B)
    (h : Geometry P D c B (C.L Y) (d.coeff 1))
    (ha : ∀ b, a b = c ^ P.t)
    (hF : ∀ r j z, Clean (W r j) r →
      F Y s w r j z = pureValue d 0 (fun n => (n : ℤ)) (W r j).outsideClassCount z)
    (x y : C.Source Y) (hr : raw D S y = raw D S x)
    (hcode : modelCode C F hB Y s w y = modelCode C F hB Y s w x) :
    y = x := by
  have hsh : shape D y = shape D x := congrArg Prod.fst hr
  have hd := selected_determined P D C Y s W center
  have he := selected_eligible P D C Y s W center x
  have hf (i : C.ReadOffset Y) (hi : i ∉ S x) : vector y i = vector x i := by
    simpa only [block, hi, ↓reduceIte, Set.mem_singleton_iff] using
      (raw_eq_iff hd he).mp hr i
  have hrw (r : C.Dilation Y) (j : Position (C.J Y)) (hj : j ∈ A x r) :
      vector y (C.site Y s r j) = vector x (C.site Y s r j) := by
    let V := view D C Y s x r
    let T := height P (W r) V
    let t := fun j => scale c (d.coeff 1) (T j)
    let g := fun (j : Position (C.J Y)) (u : C.Source Y) =>
      F Y s w r j (vector u (C.site Y s r j)) / (B : ℝ) ^ (j : ℕ)
    let f := fun j => g j y - g j x
    have hv (i : Position (C.J Y)) (hi : i ∈ A x r) :
        V i = some (total (vector x (C.site Y s r i))) :=
      (he _ ((picked_iff P D C Y s W center x r i).mpr hi)).1
    have hdist (i : Position (C.J Y)) (hi : i ∈ A x r) :
        |f i| = t i * |(y (C.site Y s r i, 0) : ℝ) - x (C.site Y s r i, 0)| := by
      have hclean := (mem_row P D s r (W r) center V hi).2.1
      dsimp only [f, g, t, T, height]
      rw [hF _ _ _ hclean, hF _ _ _ hclean, hv i hi, Option.getD_some]
      exact read_distance h ha _ _
        ((congrFun hsh _).trans (hv i hi)) (hv i hi)
    have hsp : Spaced D (A x r) t f := by
      refine ⟨fun i _ => h.pos _, ?_, ?_, ?_⟩
      · intro i hi j hj hne
        exact (row_gap P D s r (W r) center V h.valid hi hj hne).imp h.gap h.gap
      · intro i hi hn
        rw [hdist i hi]
        apply le_mul_of_one_le_right (h.pos _).le
        apply count_step (u := vector y (C.site Y s r i)) (v := vector x (C.site Y s r i))
        intro heq
        have hx : y (C.site Y s r i, 0) = x (C.site Y s r i, 0) := heq
        have hz := hdist i hi
        rw [hx, sub_self, abs_zero, mul_zero, abs_eq_zero] at hz
        exact hn hz
      · intro i hi
        rw [hdist i hi, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (h.pos _).le
        exact count_width ((congrFun hsh _).trans (hv i hi)) (hv i hi)
    have hsum : modelSum C F B Y s w y r - modelSum C F B Y s w x r = ∑ i ∈ A x r, f i := by
      unfold modelSum
      rw [← sum_sub_distrib]
      symm
      change ∑ i ∈ A x r, f i = ∑ i, f i
      apply sum_subset (subset_univ _)
      intro i _ hi
      dsimp only [f, g]
      rw [hf _ (mt (picked_iff P D C Y s W center x r i).mp hi), sub_self]
    have hb := fun i (hi : i ∈ A x r) => row_bounds P D s r (W r) center V h.valid hi
    have hz := hsp.decode hB hsum (congrFun hcode r)
      (fun i hi => h.lower (hb i hi).1) (fun i hi => h.upper (hb i hi).2) j hj
    have hh := hdist j hj
    rw [hz, abs_zero, eq_comm, mul_eq_zero, or_iff_right (h.pos _).ne', abs_eq_zero,
      sub_eq_zero, Nat.cast_inj] at hh
    have eq : total (vector y (C.site Y s r j)) = total (vector x (C.site Y s r j)) :=
      (visible_eq.mp ((congrFun hsh _).trans (hv j hj))).1
    rw [← pair_total (vector y _), ← pair_total (vector x _), eq]
    exact congrArg _ hh
  funext ⟨i, b⟩
  change vector y i b = vector x i b
  by_cases hi : i ∈ S x
  · obtain ⟨r, _, hi⟩ := mem_biUnion.mp hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact congrFun (hrw r j hj) b
  · exact congrFun (hf i hi) b

theorem local_atom (hB : 0 < B)
    (h : Geometry P D c B (C.L Y) (d.coeff 1))
    (ha : ∀ b, a b = c ^ P.t)
    (hF : ∀ r j z, Clean (W r j) r →
      F Y s w r j z = pureValue d 0 (fun n => (n : ℤ)) (W r j).outsideClassCount z)
    (h₀ : C.mean Y 0 = D.a) (h₁ : C.mean Y 1 = D.b) (hθ : C.theta Y = D.cap)
    (word : JointWordAlphabet B (C.L Y) (C.D Y)) (e : C.PivotRecord Y) :
    weightedEventMass (C.reference Y)
        {x | modelCode C F hB Y s w x = word ∧ E x = e} ≤
      weightedEventMass (C.reference Y) {x | E x = e} * exp (-C.score Y e) :=
  marginal h₀ h₁ (selected_determined P D C Y s W center)
    (selected_eligible P D C Y s W center) _ _ (pivot_determined P D C Y s W center)
    (code_injective C Y s W center F w hB h ha hF)
    (fun e => exp (-C.score Y e)) (fun x => exp_score P D C Y s W center x hθ) word e

end LambertDigits.Resonance.Lattice.SplitPoisson
