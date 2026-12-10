import LambertDigits.Distribution.FullyActive
import LambertDigits.Correlation.Natural.Endpoints

/-! # Unconditional assembly of the fully active correlation theorem

The prime-distance input is supplied by `LambertDigits.Correlation.Natural.prime_distance_input`.
Every subsequent statement is the unchanged type of an existing LambertDigits.Correlation.Natural
endpoint with that one analytic premise discharged. The source endpoints
and all counting conventions remain unchanged.
-/

noncomputable section
open scoped Topology Classical

namespace LambertDigits.Distribution

/-- Paper: hyp:log-correlation (Hypothesis H_nat, Section), fully active case.
-/
theorem hNat :
  LambertDigits.Correlation.Natural.HNat :=
  LambertDigits.Correlation.Natural.h_nat_from_theorem_as theoremAS_fullyActive

/-- Paper: thm:AS (Theorem E.1), fully active prefix specialization. -/
theorem naturalCorrelation_exponential :
  ∃ a C,
    0 < a ∧
      0 < C ∧
        ∀ (A : ℝ),
          1 ≤ A →
            ∃ Z₀,
              Real.exp (Real.exp 1) ≤ Z₀ ∧
                ∀ (Z : ℝ),
                  Z₀ ≤ Z →
                    ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
                      LambertDigits.Correlation.Logarithmic.purePrimeValuePair A Z g₁ g₂ ϑ →
                        LambertDigits.Collision.distanceOfIntegers (1 / 2 * LambertDigits.Collision.lambda Z ^ (-(1 : ℝ) / 4)) ϑ →
                          ∀ (h : ℕ),
                            1 ≤ h →
                              h ≤ ⌈2 * LambertDigits.Collision.lambda Z ^ 2⌉₊ →
                                ‖LambertDigits.Correlation.Natural.natCorrelation g₁ g₂ h Z‖ ≤ C * Real.exp (-(a * √(LambertDigits.Collision.lambda Z))) :=
  LambertDigits.Correlation.Natural.nat_correlation_exponential_from_theorem_as theoremAS_fullyActive

/-- Paper: thm:AS (Theorem E.1), logarithmic consequence used by the existing binary assembly. -/
theorem hStar :
  LambertDigits.Correlation.Logarithmic.hStar :=
  LambertDigits.Correlation.Natural.h_star_from_theorem_as theoremAS_fullyActive

/-- Paper: thm:AS (Theorem E.1), fully active square-root-scale specialization. -/
theorem halfScaleCorrelation :
  ∃ a C, 0 < a ∧ 0 < C ∧ ∀ (A : ℝ), 1 ≤ A → ∃ X₀, ∀ (X : ℝ), X₀ ≤ X → LambertDigits.Correlation.Natural.halfCorrelation A X a C :=
  LambertDigits.Correlation.Natural.half_correlation_from_theorem_as theoremAS_fullyActive

/-- Paper: prop:res-collision-upper (Proposition 3.4), unmarked correlation ingredient. -/
theorem omegaCorrelation :
  ∃ a C,
    0 < a ∧
      0 < C ∧
        ∀ᶠ (X : ℝ) in Filter.atTop,
          ∀ (θ : ℝ),
            LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-(1 : ℝ) / 4)) θ →
              ∀ (b : ℤ),
                b ≠ 0 →
                  |(b : ℝ)| ≤ ↑(LambertDigits.Collision.H X) →
                    ∀ (u : ℝ),
                      √X ≤ u →
                        u ≤ X → ‖LambertDigits.Collision.omegaCorrelation θ b u‖ ≤ C * Real.exp (-a * √(LambertDigits.Collision.lambda X)) :=
  LambertDigits.Correlation.Natural.correlation_omega_from_theorem_as theoremAS_fullyActive

/-- Paper: prop:res-collision-upper (Proposition 3.4), binary divisor correlation ingredient. -/
theorem tauCharacterCorrelation :
  ∃ a C,
    0 < a ∧
      0 < C ∧
        ∀ᶠ (X : ℝ) in Filter.atTop,
          ∀ (q : ℕ) (χ ψ : DirichletCharacter ℂ q) (θ : ℝ),
            LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-(1 : ℝ) / 4)) θ →
              ∀ (b : ℤ),
                b ≠ 0 →
                  |(b : ℝ)| ≤ ↑(LambertDigits.Collision.H X) →
                    ∀ (u : ℝ),
                      √X ≤ u →
                        u ≤ X →
                          ‖LambertDigits.Collision.tauCharacterCorrelation χ ψ θ b u‖ ≤ C * Real.exp (-a * √(LambertDigits.Collision.lambda X)) :=
  LambertDigits.Correlation.Natural.correlation_tau_character_from_theorem_as theoremAS_fullyActive

/-- Paper: prop:res-collision-upper (Proposition 3.4), unmarked minus map. -/
theorem minus_collision :
  Filter.Tendsto LambertDigits.Arithmetic.Model.Cminus Filter.atTop (nhds (1 / 2)) :=
  LambertDigits.Correlation.Natural.minus_collision_from_theorem_as theoremAS_fullyActive

/-- Paper: prop:res-collision-upper (Proposition 3.4), binary divisor specialization. -/
theorem tau_collision :
  ∀ (R : ℕ),
    1 ≤ R →
      ∀ (γ : LambertDigits.Digits.Laws.OddResidue R),
        Filter.Tendsto (LambertDigits.Sieve.Shared.Ctau R γ) Filter.atTop (nhds (LambertDigits.Digits.Laws.elementaryMarkDensity R γ ^ 2 / 2)) :=
  LambertDigits.Correlation.Natural.tau_collision_from_theorem_as theoremAS_fullyActive

/-- Paper: prop:res-collision-upper (Proposition 3.4), unmarked plus map. -/
theorem plus_collision :
  Filter.Tendsto LambertDigits.Arithmetic.Model.Cplus Filter.atTop (nhds (1 / 2)) :=
  LambertDigits.Correlation.Natural.plus_collision_from_theorem_as theoremAS_fullyActive

/-- Paper: prop:res-collision-upper (Proposition 3.4), absolute collision error for the binary divisor data. -/
theorem G_tendsto :
  ∀ (R : ℕ), 1 ≤ R → Filter.Tendsto (LambertDigits.Correlation.Natural.G R) Filter.atTop (nhds 0) :=
  LambertDigits.Correlation.Natural.g_tendsto_from_theorem_as theoremAS_fullyActive

/-- Paper: prop:res-collision-upper (Proposition 3.4), uniform tail consequence. -/
theorem G_uniform_above_sqrt_scale :
  ∀ (R : ℕ), 1 ≤ R → ∀ (ε : ℝ), 0 < ε → ∀ᶠ (X : ℝ) in Filter.atTop, ∀ (u : ℝ), √X ≤ u → LambertDigits.Correlation.Natural.G R u ≤ ε :=
  LambertDigits.Correlation.Natural.g_uniform_from_root_scale theoremAS_fullyActive

/-- Paper: eq:res-absolute-excess (Equation 3.11), unmarked minus specialization. -/
theorem minus_dilation_mean :
  Filter.Tendsto (LambertDigits.Collision.dilationMean LambertDigits.Collision.absoluteMinus) Filter.atTop (nhds 0) :=
  LambertDigits.Correlation.Natural.minus_dilation_mean_from_theorem_as theoremAS_fullyActive

/-- Paper: eq:res-absolute-excess (Equation 3.11), binary divisor specialization. -/
theorem tau_dilation_mean :
  ∀ (R : ℕ),
    1 ≤ R →
      Filter.Tendsto (LambertDigits.Collision.dilationMean (LambertDigits.Collision.absoluteTau LambertDigits.Digits.Laws.elementaryMarkDensity R))
        Filter.atTop (nhds 0) :=
  LambertDigits.Correlation.Natural.tau_dilation_mean_from_theorem_as theoremAS_fullyActive

/-- Paper: prop:res-collision-upper (Proposition 3.4), full positive-part dilation excess for the minus map. -/
theorem excessMinus :
  Filter.Tendsto LambertDigits.Sieve.Shared.excessMinus Filter.atTop (nhds 0) :=
  LambertDigits.Correlation.Natural.excess_minus_from_theorem_as theoremAS_fullyActive

/-- Paper: prop:res-collision-upper (Proposition 3.4), full positive-part dilation excess for the binary divisor data. -/
theorem excessTau :
  ∀ (R : ℕ), 1 ≤ R → Filter.Tendsto (LambertDigits.Sieve.Shared.excessTau LambertDigits.Digits.Laws.elementaryMarkDensity R) Filter.atTop (nhds 0) :=
  LambertDigits.Correlation.Natural.excess_tau_from_theorem_as theoremAS_fullyActive

/-- Paper: prop:res-collision-upper (Proposition 3.4), full positive-part dilation excess for the plus map. -/
theorem excessPlus :
  Filter.Tendsto LambertDigits.Sieve.Shared.excessPlus Filter.atTop (nhds 0) :=
  LambertDigits.Correlation.Natural.excess_plus_from_theorem_as theoremAS_fullyActive

/-- Paper: prop:arith-interface (Proposition 3.3), all-scale binary hit laws. -/
theorem hitLaws_nat :
  (∀ (R : ℕ),
      1 ≤ R →
        ∀ (θ : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ),
          Filter.Tendsto (LambertDigits.Digits.Laws.scaleMean (LambertDigits.Digits.Laws.testTau R θ)) Filter.atTop
            (nhds (LambertDigits.Digits.Laws.poissonTau LambertDigits.Digits.Laws.elementaryMarkDensity R θ))) ∧
    ∀ (R : ℕ),
      1 ≤ R →
        ∀ (θ : Fin R → ℝ),
          Filter.Tendsto (LambertDigits.Digits.Laws.scaleMean (LambertDigits.Digits.Laws.testMinus R θ)) Filter.atTop
            (nhds (LambertDigits.Digits.Laws.poissonMinus R θ)) :=
  LambertDigits.Correlation.Natural.hitting_laws_nat_from_theorem_as theoremAS_fullyActive

/-- Paper: cor:bindigits (Corollary 3.9), natural binary word frequencies of E(2).
-/
theorem erdosBorwein_word_law_nat :
  ∀ (R v : ℕ),
    v < 2 ^ R →
      Filter.Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) Filter.atTop
          (nhds
            ((LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
              (LambertDigits.Digits.Laws.binaryWordInterval R v))) ∧
        LambertDigits.Digits.Laws.binaryParityLower ^ R ≤
            (LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
              (LambertDigits.Digits.Laws.binaryWordInterval R v) ∧
          (LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
              (LambertDigits.Digits.Laws.binaryWordInterval R v) ≤
            LambertDigits.Digits.Laws.binaryParityUpper ^ R :=
  LambertDigits.Correlation.Natural.erdosBorwein_word_law_nat theoremAS_fullyActive

/-- Paper: cor:bindigits (Corollary 3.9), natural binary word frequencies of Q₂.
-/
theorem qTwo_word_law_nat :
  ∀ (R v : ℕ),
    v < 2 ^ R →
      Filter.Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R LambertDigits.Digits.Laws.qTwo v) Filter.atTop
          (nhds (LambertDigits.Digits.Laws.unmarkedCircleLaw.real (LambertDigits.Digits.Laws.binaryWordInterval R v))) ∧
        LambertDigits.Digits.Laws.binaryParityLower ^ R ≤ LambertDigits.Digits.Laws.unmarkedCircleLaw.real (LambertDigits.Digits.Laws.binaryWordInterval R v) ∧
          LambertDigits.Digits.Laws.unmarkedCircleLaw.real (LambertDigits.Digits.Laws.binaryWordInterval R v) ≤ LambertDigits.Digits.Laws.binaryParityUpper ^ R :=
  LambertDigits.Correlation.Natural.qTwo_word_law_nat theoremAS_fullyActive

/-- Paper: cor:bindigits (Corollary 3.9), original m < N counting convention.
-/
theorem erdosBorwein_word_law_nat_range :
  ∀ (R v : ℕ),
    v < 2 ^ R →
      Filter.Tendsto
        (fun N =>
          ({m ∈ Finset.range N | LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) m = v}.card : ℝ) / (N : ℝ))
        Filter.atTop
        (nhds
          ((LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
            (LambertDigits.Digits.Laws.binaryWordInterval R v))) :=
  LambertDigits.Correlation.Natural.erdosBorwein_word_law_nat_range theoremAS_fullyActive

/-- Paper: cor:bindigits (Corollary 3.9), original m < N counting convention.
-/
theorem qTwo_word_law_nat_range :
  ∀ (R v : ℕ),
    v < 2 ^ R →
      Filter.Tendsto (fun N => ({m ∈ Finset.range N | LambertDigits.Digits.Foundation.BinaryObstruction.wordAt 2 R LambertDigits.Digits.Laws.qTwo m = v}.card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (LambertDigits.Digits.Laws.unmarkedCircleLaw.real (LambertDigits.Digits.Laws.binaryWordInterval R v))) :=
  LambertDigits.Correlation.Natural.qTwo_word_law_nat_range theoremAS_fullyActive

/-- Paper: thm:main-binary (Theorem A), dyadic frequencies through all real scales. -/
theorem erdosBorwein_scale_word_laws_nat :
  ∀ (R v : ℕ),
    Filter.Tendsto (LambertDigits.Digits.Laws.scaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) Filter.atTop
        (nhds
          ((LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
            (LambertDigits.Digits.Laws.binaryWordInterval R v))) ∧
      Filter.Tendsto (LambertDigits.Digits.Laws.uniformScaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) Filter.atTop
        (nhds
          ((LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
            (LambertDigits.Digits.Laws.binaryWordInterval R v))) :=
  LambertDigits.Correlation.Natural.erdos_borwein_scales_word_laws_nat theoremAS_fullyActive

/-- Paper: thm:main-binary (Theorem A), dyadic frequencies through all real scales. -/
theorem qTwo_scale_word_laws_nat :
  ∀ (R v : ℕ),
    Filter.Tendsto (LambertDigits.Digits.Laws.scaleWordFrequency 2 R LambertDigits.Digits.Laws.qTwo v) Filter.atTop
        (nhds (LambertDigits.Digits.Laws.unmarkedCircleLaw.real (LambertDigits.Digits.Laws.binaryWordInterval R v))) ∧
      Filter.Tendsto (LambertDigits.Digits.Laws.uniformScaleWordFrequency 2 R LambertDigits.Digits.Laws.qTwo v) Filter.atTop
        (nhds (LambertDigits.Digits.Laws.unmarkedCircleLaw.real (LambertDigits.Digits.Laws.binaryWordInterval R v))) :=
  LambertDigits.Correlation.Natural.q_two_scales_word_laws_nat theoremAS_fullyActive

/-- Paper: thm:main-binary (Theorem A), certified natural zero-digit frequency of E(2). -/
theorem erdosBorwein_zero_frequency_nat :
  Filter.Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 1 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) 0) Filter.atTop
      (nhds LambertDigits.Certificates.pZeroErdosBorwein) ∧
    50754291 / 10 ^ 8 ≤ LambertDigits.Certificates.pZeroErdosBorwein ∧ LambertDigits.Certificates.pZeroErdosBorwein ≤ 50754579 / 10 ^ 8 :=
  LambertDigits.Correlation.Natural.erdosBorwein_zero_frequency_nat theoremAS_fullyActive

/-- Paper: thm:main-binary (Theorem A), certified natural zero-digit frequency of Q₂. -/
theorem qTwo_zero_frequency_nat :
  Filter.Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 1 LambertDigits.Digits.Laws.qTwo 0) Filter.atTop (nhds LambertDigits.Certificates.pZeroQTwo) ∧
    5140071734829 / 10 ^ 13 ≤ LambertDigits.Certificates.pZeroQTwo ∧ LambertDigits.Certificates.pZeroQTwo ≤ 5140071734830 / 10 ^ 13 :=
  LambertDigits.Correlation.Natural.qTwo_zero_frequency_nat theoremAS_fullyActive

/-- Paper: thm:main-binary (Theorem A), existing binary statement, including nonnormality and atomlessness. -/
theorem theorem_A :
  LambertDigits.Correlation.Scale.theoremAStatement :=
  LambertDigits.Correlation.Natural.theorem_a_from_theorem_as theoremAS_fullyActive

/-- Paper: thm:main-binary (Theorem A), existing binary statement via the direct hit-law route. -/
theorem theorem_A_direct :
  LambertDigits.Correlation.Scale.theoremAStatement :=
  LambertDigits.Correlation.Natural.theorem_a_from_theorem_as_direct theoremAS_fullyActive

/-- Paper: thm:main-binary (Theorem A), binary statement together with positive natural word frequencies. -/
theorem theorem_A_nat :
  LambertDigits.Correlation.Scale.theoremAStatement ∧
    (∀ (R v : ℕ),
        v < 2 ^ R →
          Filter.Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v) Filter.atTop
              (nhds
                ((LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
                  (LambertDigits.Digits.Laws.binaryWordInterval R v))) ∧
            0 <
              (LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real
                (LambertDigits.Digits.Laws.binaryWordInterval R v)) ∧
      ∀ (R v : ℕ),
        v < 2 ^ R →
          Filter.Tendsto (LambertDigits.Correlation.Natural.natWordFrequencyReal 2 R LambertDigits.Digits.Laws.qTwo v) Filter.atTop
              (nhds (LambertDigits.Digits.Laws.unmarkedCircleLaw.real (LambertDigits.Digits.Laws.binaryWordInterval R v))) ∧
            0 < LambertDigits.Digits.Laws.unmarkedCircleLaw.real (LambertDigits.Digits.Laws.binaryWordInterval R v) :=
  LambertDigits.Correlation.Natural.theorem_a_nat_from_theorem_as theoremAS_fullyActive

/-- Paper: cor:eps-almost-all (Corollary 4.6), unordered source pairs. -/
theorem N2_tendsto :
  Filter.Tendsto (fun x => (LambertDigits.Pairs.Logarithmic.N2 x : ℝ) / x) Filter.atTop (nhds (1 / 2)) :=
  LambertDigits.Correlation.Natural.n2_tendsto_from_theorem_as theoremAS_fullyActive

/-- Paper: cor:eps-almost-all (Corollary 4.6), sources with another positive partner. -/
theorem N1_tendsto :
  Filter.Tendsto (fun x => (LambertDigits.Pairs.Logarithmic.N1 x : ℝ) / x) Filter.atTop (nhds (1 - Real.exp (-1))) :=
  LambertDigits.Correlation.Natural.n1_tendsto_from_theorem_as theoremAS_fullyActive

/-- Paper: cor:eps-almost-all (Corollary 4.6), heights of each fixed multiplicity, including zero. -/
theorem multiplicities_tendsto :
  ∀ (k : ℕ), Filter.Tendsto (fun x => (LambertDigits.Pairs.Logarithmic.Sk k x : ℝ) / x) Filter.atTop (nhds (Real.exp (-1) / ↑k.factorial)) :=
  LambertDigits.Correlation.Natural.multiplicities_tendsto_from_theorem_as theoremAS_fullyActive

/-- Paper: cor:eps-almost-all (Corollary 4.6), qualitative Erdős–Sárközy–Pomerance asymptotics. -/
theorem eps_asymptotics :
  LambertDigits.Pairs.Logarithmic.asymptoticsOn Filter.atTop :=
  LambertDigits.Correlation.Natural.eps_asymptotics_from_theorem_as theoremAS_fullyActive

end LambertDigits.Distribution
