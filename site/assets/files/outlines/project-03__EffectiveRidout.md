# project-03 — EffectiveRidout (refined)


## Statement (plain)

Let C(d,t) = 2 ^ (((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000). Then for every d,t with 2 ≤ d, every integer polynomial f of degree d that is irreducible over ℚ, every real root α of f, every finite set S of primes, and every coprime integers x ≠ 0 and y > 0 satisfying C(d,t) * (1 + log(∑_{i∈support f} |f_i|) + ∑_{l∈S} log l) ≤ log y, one has (y : ℝ)^(-2 - 1/(t+1)) < |α - x/y| * ∏_{l∈S} ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ).

## Definitions

- `EffectiveRidout.Arithmetic.Roth.coefficientNorm` — **coefficientNorm**: The sum of the absolute values of the coefficients of an integer polynomial.
- `EffectiveRidout.Arithmetic.Roth.logSum` — **logSum**: The finite sum of Real.log l over a Finset S of natural numbers, used for primes.
- `EffectiveRidout.Arithmetic.Roth.RidoutBound` — **RidoutBound**: The quantitative Ridout inequality for degree d, epsilon, and constant C.
- `EffectiveRidout.Arithmetic.Roth.RidoutWith` — **RidoutWith**: The assertion that RidoutBound holds for all d,t with 2 ≤ d, with epsilon = 1/(t+1) and constant C d t.
- `EffectiveRidout.Arithmetic.Roth.ridoutExplicit` — **ridoutExplicit**: The explicit tower-type constant assigned to d and t in the final theorem.
- `EffectiveRidout.Statement` — **Statement**: The public proposition, definitionally RidoutWith ridoutExplicit.
- `w439130.v447140.w066673` — **computable_irrationality_measure**: A function C(d,t) provides the irrationality bound with ε=1/(t+1) for all d≥2.
- `w439130.v447140.w121076` — **tower_bound_explicit_w121076**: Defines an explicit tower-type function 2^((d+t+2)^(2d+4)^(24(t+1)²+2)+2)^16000 in parameters d and t.
- `w439130.v447140.w591566` — **auxiliary_expression_c**: Defines a natural number expression involving a function C applied to opaque arguments of d and t, plus linear terms.
- `w439130.v447140.w617737` — **iterated_bound_from_threshold**: Defines a bound by applying iterated functions to B evaluated at the complexity threshold, parameterized by d.
- `w439130.w109773` — **finite_type_bound_property**: B satisfies the finite-type bound property if for all finite types of cardinality at most k and valid parameters, extended hypotheses hold at (B k, B k).
- `w439130.v823908.v088870` — **tower_double_exp_bound**: Defines a function k ↦ 2^((k+2)^80), a rapidly growing double-exponential bound.
- `w439130.D.w363232.Poly` — **poly_bound_def_Poly**: Defines Poly(y,e,a) as the proposition a ≤ (y+2)^e.
- `w439130.D.w363232.w623612` — **tower_bound_def_w623612**: Defines a tower-type bound: a ≤ 2^((y+2)^e).
- `w439130.v447140.v804937` — **polynomial_l1_norm_v804937**: The sum of absolute values of all coefficients of an integer polynomial (L1 norm).
- `w439130.v447140.w990363` — **sum_logs_of_set**: Defines the sum of log(l) over all elements l in a finite set S.
- `w439130.v447140.w591814` — **aux_param_d_t**: Defines a natural number as 12*(log2(d)+1)*(t+1)^2 + 2, used as a polynomial degree parameter.
- `w439130.v447140.w149115` — **aux_param_t**: Defines a natural number as 12*t + 11, a linear function of t.
- `w439130.v447140.w886195` — **aux_32ndt**: Defines 32 * n * d^2 * (t + 1) as a natural number function of n, d, t.
- `w439130.v447140.w836684` — **aux_c_d**: Defines (C + 1) * (d + 2)^2 as a natural number function of C and d.
- `w439130.v447140.w283155` — **aux_j0qk**: Defines (J₀ + Q + 1) * (k + 1)^2 as a natural number function.
- `w439130.v447140.w117626` — **complexity_threshold_value**: Defines a large threshold natural number as a polynomial expression in auxiliary functions of n, d, and t.
- `w439130.w846084.w858573` — **bound_r_m_N**: Defines a natural number bound as (r*(m+1)+2) * N * (r*m)! * (N+1)^(r*m).
- `w439130.v285448` — **polynomial_smoothness**: Given polynomial data with degree/valuation bounds and coprimality conditions, there exists a prime p > k such that a nullspace filter condition holds.
- `w439130.w564828.w877623` — **multisorted_complexity_property**: A property of a 5-ary predicate C and function F over finite types ι, κ, φ.
- `w439130.w873140.w761092` — **lifted_function_w761092**: Defines a four-argument function by lifting a two-argument function L through a composite argument map.
- `w439130.w873140.w257939` — **exponential_growth_bound_w257939**: Defines a natural number as a product of powers involving n and m with specific exponents.

## Lemma ladder

- `w893560.w685450` — effective_ridout_definitions_match: All five EffectiveRidout definitions (coefficientNorm, logSum, RidoutBound, RidoutWith, ridoutExplicit) are definitionally equal to their counterparts in an external namespace. _(Anchor layer identifying the public statement with the internal proof spine.)_
- `w893560.w118672` — effective_ridout_statement_iff_type: EffectiveRidout.Statement is definitionally equal to a specific type from an external namespace. _(Glue theorem connecting the public statement to the internal theorem.)_
- `w893560.w765667` — effective_ridout_statement_proved: The effective Ridout statement is true (proven). _(Final public theorem.)_
- `w439130.v447140.w079463` — tower_bound_satisfies_property_w079463: The explicit tower bound function tower_bound_explicit_w121076 satisfies computable_irrationality_measure. _(Main internal theorem proving the explicit Ridout bound.)_
- `w439130.v447140.w363436` — bound_monotonicity_w363436: If C(d,t) ≤ C'(d,t) for all d ≥ 2 and C satisfies computable_irrationality_measure, then C' also satisfies computable_irrationality_measure. _(Monotonicity lemma replacing the constructed constant by the larger explicit constant.)_
- `w439130.v447140.w757078` — w591566_bounded_by_tower: auxiliary_expression_c(tower_double_exp_bound, d, t) ≤ tower_bound_explicit_w121076(d, t) for all d, t. _(Pointwise arithmetic inequality supplying the hypothesis of bound_monotonicity_w363436.)_
- `w439130.v447140.w925279` — transformed_sequence_five_properties: If B satisfies finite_type_bound_property, then the iterated bound of B satisfies five specific properties involving auxiliary expressions and bounds. _(Packages the main construction into the needed computable_irrationality_measure statement for the constructed constant.)_
- `w439130.v823908.w488247` — tower_bound_satisfies_finite_type_property_w488247: tower_double_exp_bound satisfies finite_type_bound_property. _(Supplies the admissibility hypothesis for the explicit base function.)_
- `w439130.v447140.w128601` — derived_conditions_from_B: Given B satisfying finite_type_bound_property and auxiliary hypotheses, five derived conditions on compositions of iterated_bound_from_threshold hold. _(Large assembly theorem behind the constructed Ridout bound.)_
- `w439130.v447140.w748045` — poly_bound_at_tower_degree: poly_bound_def_Poly holds at degree (d+t+2)^(2d+4)^(24(t+1)²+2) with a specific third argument involving bound_r_m_N. _(Key arithmetic input to the constant inequality.)_
- `w439130.v447140.w793198` — log_of_v804937_nonneg: For any integer polynomial f, the logarithm of polynomial_l1_norm_v804937(f) is nonneg. _(Nonnegativity input used by bound_monotonicity_w363436 to show the logarithmic factor is nonnegative.)_

## Proof outline

The public goal is a definitional wrapper. `EffectiveRidout.Statement` unfolds to `Arithmetic.Roth.ridoutWith_explicit`, hence to `RidoutWith ridoutExplicit`. The anchor theorem `effective_ridout_definitions_match` (w893560.w685450) records that all public definitions are definitionally equal to their internal twins, and `effective_ridout_statement_iff_type` (w893560.w118672) together with `effective_ridout_statement_proved` (w893560.w765667) glues the proved internal theorem to the public statement.

Internally, the target is `computable_irrationality_measure tower_bound_explicit_w121076`. The proof is the single term `tower_bound_satisfies_property_w079463` (w439130.v447140.w079463), whose body is `bound_monotonicity_w363436 (fun d t _ => w591566_bounded_by_tower d t) (transformed_sequence_five_properties tower_bound_satisfies_finite_type_property_w488247).2.2.2.1`.

1. Base admissibility: `tower_bound_satisfies_finite_type_property_w488247` (w439130.v823908.w488247) proves `finite_type_bound_property tower_double_exp_bound`. Its proof reduces this to `multisorted_complexity_relation` (w439130.w873140.w794403) and the domination estimate `count_bounded_by_tower` (w439130.v823908.w366352), which shows that the relevant combinatorial bound is at most `tower_double_exp_bound k = 2 ^ (k + 2) ^ 80`.
2. Constructed Ridout bound: `transformed_sequence_five_properties` (w439130.v447140.w925279) consumes `finite_type_bound_property tower_double_exp_bound` and returns a conjunction. The fourth component, accessed as `.2.2.2.1`, is `computable_irrationality_measure (auxiliary_expression_c (iterated_bound_from_threshold tower_double_exp_bound))`. This component is obtained from the large assembly theorem `derived_conditions_from_B` (w439130.v447140.w128601) together with the supplied hypotheses.
3. Constant comparison: `w591566_bounded_by_tower` (w439130.v447140.w757078) proves the pointwise inequality `auxiliary_expression_c(tower_double_exp_bound, d, t) ≤ tower_bound_explicit_w121076(d, t)`. Its proof uses `poly_bound_at_tower_degree` (w439130.v447140.w748045) and the arithmetic predicates `poly_bound_def_Poly` and `tower_bound_def_w623612` to compare the tower-shaped expressions.
4. Monotonicity: `bound_monotonicity_w363436` (w439130.v447140.w363436) upgrades the constructed bound to the explicit constant. If `C d t ≤ C' d t` and the Ridout bound holds for `C`, then it also holds for `C'`. In the proof, the hypothesis `C' * factor ≤ log y` implies `C * factor ≤ log y` because the factor is nonnegative; the nonnegativity uses `log_of_v804937_nonneg` (w439130.v447140.w793198) and nonnegativity of `sum_logs_of_set` (w439130.v447140.w990363).
5. Combining steps 2, 3, and 4 gives `computable_irrationality_measure tower_bound_explicit_w121076`. By the anchors and glue theorems, this is exactly `EffectiveRidout.Statement`.

The large assembly theorem `derived_conditions_from_B` (w128601) draws on the following resolved sub-results: `w999191_from_existence_and_admissibility` (w851469), `main_conclusion_admissibility_holds` (w399955), `main_hypothesis_proposition_holds` (w138499), `main_theorem_m93580` (w288308), `admissibility_implies_coverage_w755930` (w755930), `coverage_implies_main_result` (w783359), `unconditional_specific_admissibility_coverage` (w231124), `conditional_main_result_w665163` (w665163), `mv_poly_coefficient_identity` (w126223), and `specific_implies_conclusion_m24449` (w349279). The auxiliary arithmetic parameters used in the tower-degree bound are now identified: `aux_param_d_t` (w591814), `aux_param_t` (w149115), `aux_32ndt` (w886195), `aux_c_d` (w836684), `aux_j0qk` (w283155), `complexity_threshold_value` (w117626), and `bound_r_m_N` (w858573).

**Confidence:** high

## Remaining gaps

- The exact content of w000119, w488267, w999191, and w584951 (referenced in conditional_main_result_w665163, w999191_from_existence_and_admissibility, and main_theorem_m93580) remains opaque; these are intermediate predicates/conclusions not covered by the glossary.
- The 'auxiliary hypotheses' of derived_conditions_from_B (w128601) and the 'extended hypotheses' of finite_type_bound_property (w109773) are not fully expanded; their precise mathematical content is not given in the glossary.
- The internal proof structure of multisorted_complexity_relation (w873140.w794403) linking multisorted_complexity_property to exponential_growth_bound_w257939 remains opaque.