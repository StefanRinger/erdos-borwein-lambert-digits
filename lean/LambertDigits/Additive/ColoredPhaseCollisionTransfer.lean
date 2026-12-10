import LambertDigits.Additive.ColoredCollisionSources
import LambertDigits.Additive.ColoredPhaseRestorationLists

/-! # Exact collision transfer from phase lists to original arithmetic sources -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive
open LambertDigits.Arithmetic.Model LambertDigits.Additive.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all literal phase cells partition the full retained cell family exactly. -/
theorem sumPhaseCellFunction (ds : Finset ℕ) (x₀ ell a : ℕ) {g : ℕ} (hg : 0 < g)
    (F : ℕ × ℕ → ℝ) :
    (∑ b : Fin g, ∑ dx ∈ phaseCells ds x₀ ell a g b, F dx) =
      ∑ dx ∈ cells ds x₀ ell, F dx := by
  simp only [phaseCells,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro dx hdx
  let b₀ : Fin g := ⟨(coverIndex dx.1 a+dx.2)%g,Nat.mod_lt _ hg⟩
  rw [sum_eq_single b₀]
  · simp [b₀]
  · intro b hb hne
    have hbne : (coverIndex dx.1 a+dx.2)%g ≠ b.val := by
      intro he
      exact hne (Fin.ext he.symm)
    simp [hbne]
  · intro hb
    exact (hb (mem_univ b₀)).elim

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), distinct hitting read offsets inject into the genuine original source fiber of their decoded cell. -/
theorem arithmeticPhaseHitsLeSourceFiber (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a n : ℕ) (b : Fin g) (read : ℕ → Prop) (hpos : ∀ d ∈ ds, 0 < d)
    (c : Fin (phaseCellCount ds x₀ ell g)) :
    let dx := ((phaseCellCode ds x₀ ell hg hx hphase a b).symm c).val
    ReadField.hits (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b read) c ≤
      ((Ioc (coverIndex dx.1 n) (coverIndex dx.1 n+L)).filter
        (fun q => shift w q=coverIndex dx.1 n+dx.2)).card := by
  let v := (phaseCellCode ds x₀ ell hg hx hphase a b).symm c
  have hd : v.val.1 ∈ ds := ((memPhaseCells ds x₀ ell a g b _ _).mp v.property).1
  have hdpos := hpos v.val.1 hd
  have hs (i : Fin T.card)
      (hi : c ∈ arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b read i) :
      let j := positionsIndex v.val.1 a (coloredOffsetEquiv T i).val
      (coverIndex v.val.1 n+j) ∈
        (Ioc (coverIndex v.val.1 n) (coverIndex v.val.1 n+L)).filter
          (fun q => shift w q=coverIndex v.val.1 n+v.val.2) ∧
        sourceShift v.val.1 a j=(coloredOffsetEquiv T i).val := by
    have hraw := (memEncodePhaseCells ds x₀ ell hg hx hphase a b _ c).mp hi
    obtain ⟨_,_,j,hj,ht,hland⟩ :=
      (memArithmeticPhaseTargets w ds x₀ ell L a n g b read (coloredOffsetEquiv T i).val _ _).mp hraw
    dsimp only
    rw [positions_index_eq hdpos ht]
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_⟩,ht⟩
    · have := (mem_Icc.mp hj).1; omega
    · have := (mem_Icc.mp hj).2; omega
    · change j + w (coverIndex v.val.1 n + j) = v.val.2 at hland
      unfold shift
      rw [Nat.add_assoc,hland]
  change (univ.filter (fun i : Fin T.card =>
    c ∈ arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b read i)).card ≤ _
  apply card_le_card_of_injOn
    (fun i : Fin T.card => coverIndex v.val.1 n + positionsIndex v.val.1 a (coloredOffsetEquiv T i).val)
  · intro i hi
    exact (hs i (mem_filter.mp hi).2).1
  · intro i hi j hj he
    have hi' := (hs i (mem_filter.mp hi).2).2
    have hj' := (hs j (mem_filter.mp hj).2).2
    have he' := Nat.add_left_cancel he
    apply (coloredOffsetEquiv T).injective
    apply Subtype.ext
    exact hi'.symm.trans ((congrArg (sourceShift v.val.1 a) he').trans hj')

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual ordered pair statistic of one phase path is bounded by the actual source-fiber factorial sum. -/
theorem arithmeticPhasePairStatisticLeFiberSum (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a n : ℕ) (b : Fin g) (read : ℕ → Prop) (hpos : ∀ d ∈ ds, 0 < d) :
    pairStatistic (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b read) ≤
      ∑ dx ∈ phaseCells ds x₀ ell a g b,
        (((Ioc (coverIndex dx.1 n) (coverIndex dx.1 n+L)).filter
          (fun q => shift w q=coverIndex dx.1 n+dx.2)).card : ℝ) *
        ((((Ioc (coverIndex dx.1 n) (coverIndex dx.1 n+L)).filter
          (fun q => shift w q=coverIndex dx.1 n+dx.2)).card : ℝ)-1) := by
  let F : ℕ × ℕ → ℝ := fun dx =>
    (((Ioc (coverIndex dx.1 n) (coverIndex dx.1 n+L)).filter
      (fun q => shift w q=coverIndex dx.1 n+dx.2)).card : ℝ) *
    ((((Ioc (coverIndex dx.1 n) (coverIndex dx.1 n+L)).filter
      (fun q => shift w q=coverIndex dx.1 n+dx.2)).card : ℝ)-1)
  unfold pairStatistic
  calc
    _ ≤ ∑ c : Fin (phaseCellCount ds x₀ ell g),
        F ((phaseCellCode ds x₀ ell hg hx hphase a b).symm c).val := by
      apply sum_le_sum
      intro c hc
      have hh := arithmeticPhaseHitsLeSourceFiber w ds T x₀ ell L hg hx hphase a n b read hpos c
      dsimp only [F]
      rw [nat_factorial_two_cast,nat_factorial_two_cast]
      exact_mod_cast Nat.mul_le_mul hh (Nat.sub_le_sub_right hh 1)
    _ = ∑ dx : {dx // dx ∈ phaseCells ds x₀ ell a g b}, F dx.val :=
      Fintype.sum_equiv (phaseCellCode ds x₀ ell hg hx hphase a b).symm _ _ (fun _ => rfl)
    _ = _ := Finset.sum_coe_sort _ F

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all phases together count at most the actual ordered collisions in the literal original source windows. -/
theorem phasePathsPairSumLeSourcePairs (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a n : ℕ) (hpos : ∀ d ∈ ds, 0 < d)
    (paths : (b : Fin g) → Fin T.card → Finset (Fin (phaseCellCount ds x₀ ell g)))
    (hsub : ∀ b i, paths b i ⊆ arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True) i) :
    (∑ b : Fin g, pairStatistic (paths b)) ≤
      ∑ d ∈ ds, ((orderedSourcePairs w (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ) := by
  let F : ℕ × ℕ → ℝ := fun dx =>
    (((Ioc (coverIndex dx.1 n) (coverIndex dx.1 n+L)).filter
      (fun q => shift w q=coverIndex dx.1 n+dx.2)).card : ℝ) *
    ((((Ioc (coverIndex dx.1 n) (coverIndex dx.1 n+L)).filter
      (fun q => shift w q=coverIndex dx.1 n+dx.2)).card : ℝ)-1)
  calc
    _ ≤ ∑ b : Fin g, pairStatistic
        (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True)) :=
      sum_le_sum (fun b _ => pairStatistic_mono (hsub b))
    _ ≤ ∑ b : Fin g, ∑ dx ∈ phaseCells ds x₀ ell a g b, F dx :=
      sum_le_sum (fun b _ => arithmeticPhasePairStatisticLeFiberSum w ds T x₀ ell L hg hx hphase a n b (fun _ => True) hpos)
    _ = ∑ dx ∈ cells ds x₀ ell, F dx := sumPhaseCellFunction ds x₀ ell a hg F
    _ = ∑ d ∈ ds, ∑ x ∈ Ioc x₀ ell, F (d,x) := by simp only [cells,sum_product]
    _ ≤ _ := sum_le_sum (fun d hd => sourceWindowFactorialLeOrdered w (coverIndex d n) L x₀ ell)

end LambertDigits.Additive
#print axioms LambertDigits.Additive.arithmeticPhaseHitsLeSourceFiber
#print axioms LambertDigits.Additive.phasePathsPairSumLeSourcePairs
