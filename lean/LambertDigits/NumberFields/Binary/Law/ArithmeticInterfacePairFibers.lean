import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.PairTransferArithmetic
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfacePairReading

/-!
# Actual source fibers and their pair statistics

The finite fiber count is independent of activity and additivity.
It is used with the actual physical height r*n-E(n). A filtered
source class enters solely through actual membership of the sources
being read.
-/

noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PairTransfer

def orderedPairs (height : ℕ → ℤ) (P : ℕ → Prop) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ height p.1 = height p.2 ∧ P p.1 ∧ P p.2)

theorem ordered_factor_two (height : ℕ → ℤ) (P : ℕ → Prop) (S : Finset ℕ) :
    (S.offDiag.filter (fun p => height p.1 = height p.2 ∧ P p.1 ∧ P p.2)).card =
      2 * (orderedPairs height P S).card := by
  have hh := LambertDigits.Poisson.Hits.symmetric_source_pairs_factor_two S
    (fun p q => height p = height q ∧ P p ∧ P q)
    (fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩)
  unfold orderedPairs
  convert hh using 1 <;> congr

theorem factorial_fibres_le (height : ℕ → ℤ) (P : ℕ → Prop)
    (S : Finset ℕ) (H : Finset ℤ) :
    (∑ h ∈ H, (((S.filter (fun n => height n = h ∧ P n)).card : ℝ) *
      (((S.filter (fun n => height n = h ∧ P n)).card : ℝ) - 1))) ≤
        2 * (orderedPairs height P S).card := by
  let T := S.filter P
  have hord : (T.offDiag.filter (fun p => height p.1 = height p.2)).card =
      2 * (orderedPairs height P S).card := by
    rw [← ordered_factor_two]
    congr 1
    ext p
    simp only [T, mem_filter, mem_offDiag]
    tauto
  have hf (h : ℤ) : T.filter (fun n => height n = h) =
      S.filter (fun n => height n = h ∧ P n) := by
    ext n
    simp only [T, mem_filter]
    tauto
  have hh := fiber_ordered_pairs_le T H height
  rw [hord] at hh
  simp_rw [hf] at hh
  simp_rw [nat_factorial_two_cast]
  exact_mod_cast hh

theorem shifted_fibres_le (height : ℕ → ℤ) (P : ℕ → Prop)
    (S : Finset ℕ) (lo hi : ℕ) (shift : ℤ) :
    (∑ z ∈ Ioc lo hi,
      (((S.filter (fun n => height n = shift + z ∧ P n)).card : ℝ) *
        (((S.filter (fun n => height n = shift + z ∧ P n)).card : ℝ) - 1))) ≤
      2 * (orderedPairs height P S).card := by
  have hh := factorial_fibres_le height P S ((Ioc lo hi).image (fun z : ℕ => shift + (z : ℤ)))
  rw [sum_image] at hh
  · exact hh
  · intro z hz z' hz' heq
    exact_mod_cast (add_left_cancel heq : (z : ℤ) = z')

end LambertDigits.NumberFields.Binary.Law.PairTransfer

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

def physicalHeight (r n : ℕ) : ℤ := (r : ℤ) * n - d.exponent n

def physicalCell (r C : ℕ) (Y η : ℝ) (a : Fin (cellCount r C Y η)) : ℕ × ℕ :=
  ((cellsEncoding (words Y η) (r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (r * ell Y)).symm a).val

theorem arithmetic_subpath_hits_le (r C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ)
    (hn : n % Q Y = s.val) (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (x : Fin (k C Y) → Finset (Fin (cellCount r C Y η))) (P : ℕ → Prop)
    (hsub : ∀ i, x i ⊆ arithmeticList d r C Y η good s n i)
    (hP : ∀ i a, a ∈ x i → P ((n + i.val) / (physicalCell r C Y η a).1))
    (a : Fin (cellCount r C Y η)) :
    ReadField.hits x a ≤
      ((Ioc (coverIndex (physicalCell r C Y η a).1 n)
        (coverIndex (physicalCell r C Y η a).1 n + LambertDigits.Additive.Model.TameParameters.LPrime C Y)).filter
        (fun q => physicalHeight d r q =
          (r : ℤ) * coverIndex (physicalCell r C Y η a).1 n +
            (physicalCell r C Y η a).2 ∧ P q)).card := by
  let A := (physicalCell r C Y η a).1
  have ha : A ∈ words Y η :=
    (mem_product.mp ((cellsEncoding (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y)).symm a).property).1
  have ha0 := dilations_pos ha
  have hnmod : Nat.ModEq (Q Y) n s.val := by
    change n % Q Y = s.val % Q Y
    rw [Nat.mod_eq_of_lt s.isLt, hn]
  have hsource (i : Fin (k C Y)) (hi : a ∈ x i) :
      ∃ j, 1 ≤ j ∧ j ≤ LambertDigits.Additive.Model.TameParameters.LPrime C Y ∧
        sourceShift A s.val j = i.val ∧
        (physicalCell r C Y η a).2 + d.exponent ((n + i.val) / A) = r * j := by
    have hraw := (mem_encode_list_iff _ a).mp (hsub i hi)
    obtain ⟨_, _, _, _, j, hj0, hj1, hji, hland⟩ := PureLists.mem_rawList_iff.mp hraw
    exact ⟨j, hj0, hj1, hji, by simpa only [mul_zero, add_zero, physicalCell, A] using hland⟩
  apply card_le_card_of_injOn (fun i : Fin (k C Y) => coverIndex A n + positionsIndex A s.val i.val)
  · intro i hi
    have hix := (mem_filter.mp hi).2
    obtain ⟨j, hj0, hj1, hji, hland⟩ := hsource i hix
    dsimp only
    rw [positions_index_eq ha0 hji]
    have hfull := fixed_shifts ha0 (hdQ A ha) hnmod j
    rw [hji] at hfull
    have hdiv : (n + i.val) / A = coverIndex A n + j := by
      rw [← hfull, Nat.mul_div_cancel_left _ ha0]
    have hbase : coverIndex A n = coverIndex (physicalCell r C Y η a).1 n := rfl
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [hdiv] at hland
      unfold physicalHeight
      have hlandI : ((physicalCell r C Y η a).2 : ℤ) +
          d.exponent (coverIndex A n + j) = (r : ℤ) * j := by exact_mod_cast hland
      push_cast
      nlinarith
    · have hp := hP i a hix
      change P ((n + i.val) / A) at hp
      simpa only [hdiv] using hp
  · intro i hi i' hi' heq
    obtain ⟨j, _, _, hji, _⟩ := hsource i (mem_filter.mp hi).2
    obtain ⟨j', _, _, hji', _⟩ := hsource i' (mem_filter.mp hi').2
    dsimp only at heq
    rw [positions_index_eq ha0 hji, positions_index_eq ha0 hji'] at heq
    have hjj' := Nat.add_left_cancel heq
    exact Fin.ext (hji.symm.trans ((congrArg (sourceShift A s.val) hjj').trans hji'))

theorem arithmetic_subpath_pair_le (r C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ)
    (hn : n % Q Y = s.val) (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (x : Fin (k C Y) → Finset (Fin (cellCount r C Y η))) (P : ℕ → Prop)
    (hsub : ∀ i, x i ⊆ arithmeticList d r C Y η good s n i)
    (hP : ∀ i a, a ∈ x i → P ((n + i.val) / (physicalCell r C Y η a).1)) :
    pairStatistic x ≤ 2 * ∑ a ∈ words Y η,
      ((PairTransfer.orderedPairs (physicalHeight d r) P
        (Ioc (coverIndex a n)
          (coverIndex a n + LambertDigits.Additive.Model.TameParameters.LPrime C Y))).card : ℝ) := by
  let F : ℕ × ℕ → ℝ := fun az =>
    (((Ioc (coverIndex az.1 n)
      (coverIndex az.1 n + LambertDigits.Additive.Model.TameParameters.LPrime C Y)).filter
      (fun q => physicalHeight d r q = (r : ℤ) * coverIndex az.1 n + az.2 ∧ P q)).card : ℝ) *
    ((((Ioc (coverIndex az.1 n)
      (coverIndex az.1 n + LambertDigits.Additive.Model.TameParameters.LPrime C Y)).filter
      (fun q => physicalHeight d r q = (r : ℤ) * coverIndex az.1 n + az.2 ∧ P q)).card : ℝ) - 1)
  calc
    _ ≤ ∑ a : Fin (cellCount r C Y η), F (physicalCell r C Y η a) := by
      unfold pairStatistic
      apply sum_le_sum
      intro a ha
      have hhit := arithmetic_subpath_hits_le d r C Y η good s n hn hdQ x P hsub hP a
      dsimp only [F]
      rw [nat_factorial_two_cast, nat_factorial_two_cast]
      exact_mod_cast Nat.mul_le_mul hhit (Nat.sub_le_sub_right hhit 1)
    _ = ∑ az ∈ cells (words Y η) (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y), F az :=
      sum_cells_encoding _ _ _ F
    _ ≤ _ := by
      simp only [cells, sum_product, F]
      rw [mul_sum]
      apply sum_le_sum
      intro a ha
      exact PairTransfer.shifted_fibres_le (physicalHeight d r) P
        (Ioc (coverIndex a n) (coverIndex a n + LambertDigits.Additive.Model.TameParameters.LPrime C Y))
        (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) ((r : ℤ) * coverIndex a n)

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
