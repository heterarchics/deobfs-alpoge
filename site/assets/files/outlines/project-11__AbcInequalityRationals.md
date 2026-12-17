# project-11 — AbcInequalityRationals (refined)


## Statement (plain)

The public theorem AbcInequalityRationals.Statement is the explicit abc inequality over ℕ: for every n : ℕ, with K_n = tower 3 (12*n+90) = 2^(2^(2^(12*n+90))) and rad(m) = ∏ p ∈ m.primeFactors, p, for all positive natural numbers a, b with a.Coprime b and a + b = c, one has (c : ℝ) ≤ K_n * (rad(a*b*c) : ℝ)^(1 + 1/(n+1)). Internally this is w351061.w773498 (forall_n_w481361_condition), the first projection of the conjunction proved by w439130.w873140.v942309 (conjunction_of_abc_condition_and_coprime_log_bound).

## Definitions

- `w351061.w856042` — **radical_w856042 (public: AbcInequalityRationals.AbcStatement.naturalRadical)**: The radical of m is the product of all distinct prime factors of m : ℕ.
- `w351061.w481361` — **abc_inequality (public: AbcInequalityRationals.AbcStatement.NaturalInequalityAt)**: For positive coprime a,b with a+b=c, c is bounded by K times radical(abc)^(1+ε): ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (rad(a*b*c) : ℝ)^(1+ε).
- `w351061.w719260` — **iterated_power_tower_w719260 (public: AbcInequalityRationals.AbcStatement.tower)**: Iterated exponentiation: tower 0 x = x and tower (h+1) x = 2^(tower h x); hence tower 3 x = 2^(2^(2^x)).
- `w351061.w773498` — **forall_n_w481361_condition (public: AbcInequalityRationals.AbcStatement.AbcInequality)**: The target proposition: ∀ n : ℕ, abc_inequality (1/(n+1)) (tower 3 (12*n+90)).
- `AbcInequalityRationals.Statement` — **Statement**: The public statement, definitionally equal to AbcStatement.AbcInequality.
- `w351061.w704086` — **coprime_log_inequality_w704086**: For positive coprime naturals a,b with a+b=c≥4, if the iterated base-2 log of c exceeds 78, then log c minus log of a function of a*b*c is bounded by 12·log c divided by (iterated log minus 78).
- `w439130.w564828.w252312` — **log_product_lower_bound_w252312**: For coprime positive a,b with a+b=c and B ≤ Real.log c, Real.log (a*b*c) exceeds (1 - 1/j) * Real.log c.
- `w439130.w564828.w710886` — **eval_with_offset**: Evaluates a 5-ary function B at specific arguments plus 2: B (3*(600*j) + 5) 2 (depth j + 1) (size j) + 2.
- `w439130.w564828.w877623` — **multisorted_complexity_property**: A property of a 5-ary predicate C and function F over finite types ι, κ, φ: for all finite types and naturals n s a k with the listed size constraints, C ι κ φ n s k (F a s n k) (F a s n k) holds.
- `w439130.w564828.w771819` — **size_exponential_bound**: For all natural numbers j ≥ 2, size j ≤ 2^(48*j*(depth j + 1)).
- `w439130.w564828.w590723` — **diophantine_approximation_property_w590723**: For all n, B, x with B ≤ tower 2 x and w252312 (n+2) B, the approximation property NaturalInequalityAt (1/(n+1)) (tower 3 (x+1)) holds.
- `w439130.w564828.w925023` — **main_implication_log_bound**: For all positive A and C, if for every j ≥ 2 there exists B ≤ tower 2 (A*j+C) satisfying w252312 j B, then the log inequality bound log_inequality_bound_w451474 A C holds.
- `w439130.w564828.w754598` — **main_hypothesis_bundle_implication_w754598**: Under four hypotheses (logarithmic_bound_predicate, conjunction_of_bounds, main_conjecture_statement_w834351, main_implication_statement_w466079), for all B satisfying multisorted_complexity_property polynomial_smoothness B and all j ≥ 2, log_product_lower_bound_w252312 j (eval_with_offset B j) holds.
- `w439130.w564828.w451474` — **log_inequality_bound_w451474**: For coprime positive a,b with a+b=c≥4, if C < log₂(log₂(log₂ c)), then log c − log(some function of abc) is bounded by A·log c / (log₂(log₂(log₂ c)) − C).
- `w439130.w564828.w085908` — **size_bound_implies_iterated_bound_w085908_15075**: The size exponential bound implies the iterated bound property for all j ≥ 2.
- `w439130.w564828.w336799` — **logarithmic_bound_predicate**: For all natural numbers h and t with t ≥ 1000, an opaque predicate holds involving powers of 2, logarithmic expressions, and linear combinations of t and h.
- `w439130.w564828.w925924` — **conjunction_of_bounds**: For all j ≥ 2, several computed bounds and inequalities hold simultaneously.
- `w439130.w564828.w834351` — **main_conjecture_statement_w834351**: Given certain hypotheses on parameters, the auxiliary homogeneous existence property holds.
- `w439130.w564828.w466079` — **main_implication_statement_w466079**: Under various hypotheses on j,r,m,D,N,κ,k,B, the log_product_lower_bound property holds.
- `w439130.w564828.w014220` — **unconditional_main_hypothesis_bundle**: The main hypothesis bundle holds unconditionally.
- `w439130.v285448` — **polynomial_smoothness**: Given polynomial data with degree/valuation bounds and coprimality conditions, there exists a prime p > k such that a nullspace filter condition holds.
- `w439130.w873140.w761092` — **lifted_function_w761092**: Defines a four-argument function by lifting a two-argument function L through a composite argument map.
- `w439130.w873140.w257939` — **exponential_growth_bound_w257939**: Defines a natural number as a product of powers involving n and m with specific exponents.
- `w439130.w873140.w779380` — **sieve_function_property**: A property of a function F asserting existence of parameters and a distance function satisfying the distance structure for all inputs.
- `w439130.w873140.w885786` — **error_bound_expression_w885786**: Defines a large natural number expression involving exponentials and powers of c, n, E, and the auxiliary parameter.
- `w439130.w873140.w086910` — **depth_bound_estimate_holds**: The depth_bound_estimate proposition, bounding a quantity by an explicit exponential tower given a growth bound, is true.
- `w439130.w564828.v776834` — **scaled_j**: Defines the function j ↦ 600*j.
- `w439130.w564828.w100910` — **linear_index**: Defines the function j ↦ 4j - ⌊j/11⌋ - 2 on natural numbers.
- `w439130.E.w969710.w734085` — **diophantine_approximation_universal_bound**: For any adelic element d with a certain property at 2000, and any n, J, t satisfying growth inequalities, a specific Diophantine approximation conclusion holds.
- `w439130.w564828.w265599` — **weight_bound_to_main_conjecture_implication**: Weight-bound properties and homogeneous fiber properties together imply the main conjecture statement.
- `w439130.w564828.w001040` — **valuation_divisibility_to_main_implication**: Valuation divisibility, main construction, and polynomial membership jointly imply the main implication statement.

## Lemma ladder

- `w072955.w765667` — abc_inequality_proved : AbcInequalityRationals.Statement _(Final public theorem; its proof term is w439130.w398142 (forall_n_abc_inequality_holds).)_
- `w072955.w685450` — definitions_match_root_namespace: the four anchor equalities radical_w856042, abc_inequality, iterated_power_tower_w719260, forall_n_w481361_condition, proved by ⟨rfl, rfl, rfl, rfl⟩ _(Glue: the public definitions are definitionally the internal ones.)_
- `w072955.w118672` — abc_inequality_statement_type_equality: AbcInequalityRationals.Statement = (type_of% w439130.w398142), by rfl _(Glue: identifies the public statement with the type of the internal proof.)_
- `w439130.w398142` — forall_n_abc_inequality_holds : w351061.w773498 _(Main internal theorem; defined as the first projection (.1) of w439130.w873140.v942309.)_
- `w439130.w873140.v942309` — conjunction_of_abc_condition_and_coprime_log_bound : w351061.w773498 ∧ w351061.w704086 _(Applies the engine w439130.w873140.w053171 to the conditional hypothesis, the three side conditions, and two extra arguments @w439130.w873140.w457980 (theorem_w779380_w885786) and @w439130.E.w969710.w323943 (opaque_main_approximation_hypothesis).)_
- `w439130.w873140.w053171` — inductive_two_properties_conclusion: from w570589 : ∀ B, multisorted_complexity_property polynomial_smoothness B → ∀ j, 2 ≤ j → log_product_lower_bound_w252312 j (eval_with_offset B j), size : size_exponential_bound, nat : diophantine_approximation_property_w590723, h : main_implication_log_bound, proves w351061.w773498 ∧ w351061.w704086 _(Mathematical core. It sets above := w570589 _ (w439130.w873140.w586686 @w622782 @lifts), then proves the first conjunct using w070138 and the second using w489035.)_
- `w439130.w873140.w586686` — specific_property_instance : multisorted_complexity_property polynomial_smoothness (lifted_function_w761092 exponential_growth_bound_w257939) _(Supplies the certificate hypothesis for the specific B used by the engine.)_
- `w403962.w233010.w854193.w014220` — main_hypothesis_bundle_implication_w754598 _(Builds the conditional hypothesis w570589 from w950292 : logarithmic_bound_predicate, v929803 : conjunction_of_bounds, the third argument (w473868 w199459 w846084.elim) : main_conjecture_statement_w834351, and the fourth argument (w378110 w814634 (w970533 w533247) (w483675 w439643 (w441499 w439643 (w591879 w121350 w026491)))) : main_implication_statement_w466079.)_
- `w403962.w233010.w854193.w336478` — degree_bound_properties_m58480 : size_exponential_bound _(Proves the size bound size j ≤ 2^(48*j*(depth j+1)) for j ≥ 2; supplies the `size` hypothesis of w053171.)_
- `w403962.w233010.w854193.w430051` — diophantine_approximation_property_instance : diophantine_approximation_property_w590723 _(Proves the conditional natural-number abc implication; supplies the `nat` hypothesis of w053171.)_
- `w403962.w233010.w854193.w293536` — main_implication_established : main_implication_log_bound _(Proves the iterated-logb hypothesis; supplies the `h` hypothesis of w053171.)_
- `w439130.w873140.w070138` — approximation_from_hypotheses_w070138_15077: given the predicate at bounds (above), the iterated bound (w085908 instance), and the Diophantine property (nat), for n : ℕ, NaturalInequalityAt (1/(n+1)) (tower 3 (12*n+90)) _(Instantiates nat at x = 12*(n+2)+65 and B = tower 2 x, using w570589 at j = n+2 to obtain log_product_lower_bound_w252312 (n+2) B.)_
- `w439130.w873140.w410714` — opaque_equality_234577_instance : an equality between two opaque terms _(A size/height bound used in w053171 as w410714 size w086910 : size_bound_implies_iterated_bound_w085908_15075; the exact equality is not shown.)_
- `w439130.w873140.w489035` — log_bound_from_main_at_12_78: from h : main_implication_log_bound, proves log_inequality_bound_w451474 12 78 _(Used by the second component of w053171 to prove the companion coprime_log_inequality_w704086 after simpa.)_
- `w439130.w873140.w457980` — theorem_w779380_w885786 : sieve_function_property error_bound_expression_w885786 _(Extra argument passed to w053171 inside v942309; its role is not visible from the shown signature of w053171.)_
- `w439130.E.w969710.w323943` — opaque_main_approximation_hypothesis : main_approximation_hypothesis _(Extra argument passed to w053171 inside v942309; its role is not visible from the shown signature of w053171.)_

## Proof outline

## Reconstruction of the top-level proof

1. **Unfold the public statement.** `AbcInequalityRationals.Statement` is definitionally `AbcStatement.AbcInequality`, i.e. `w351061.w773498` (`forall_n_w481361_condition`): `∀ n : ℕ, w351061.w481361 (abc_inequality) (1/(n+1)) (w351061.w719260 (iterated_power_tower_w719260) 3 (12*n+90))`. The glue theorem `w072955.w685450` (`definitions_match_root_namespace`) records the four definitional anchors, and `w072955.w118672` (`abc_inequality_statement_type_equality`) records that the public statement is the type of `w439130.w398142`.

2. **Final theorem.** `w072955.w765667` (`abc_inequality_proved`) is simply `w439130.w398142` (`forall_n_abc_inequality_holds`).

3. **Main internal theorem.** `w439130.w398142 : w351061.w773498 := w873140.v942309.1`, the first projection of the conjunction proved by `w439130.w873140.v942309` (`conjunction_of_abc_condition_and_coprime_log_bound`).

4. **The engine.** `w439130.w873140.w053171` (`inductive_two_properties_conclusion`) takes a conditional hypothesis
   `w570589 : ∀ B, w439130.w564828.w877623 (multisorted_complexity_property) w439130.v285448 (polynomial_smoothness) B → ∀ j, 2 ≤ j → w439130.w564828.w252312 (log_product_lower_bound_w252312) j (w439130.w564828.w710886 (eval_with_offset) B j)`
   and three side conditions `size : w439130.w564828.w771819` (`size_exponential_bound`), `nat : w439130.w564828.w590723` (`diophantine_approximation_property_w590723`), `h : w439130.w564828.w925023` (`main_implication_log_bound`), and returns `w351061.w773498 ∧ w351061.w704086`. Its body first forms `above := w570589 _ (w439130.w873140.w586686 @w622782 @lifts)`, where `w586686` (`specific_property_instance`) supplies the certificate hypothesis `multisorted_complexity_property polynomial_smoothness (lifted_function_w761092 exponential_growth_bound_w257939)`.

5. **First conjunct: the abc inequality.** The first component of `w053171` is `w070138 above (w439130.w873140.w410714 size w086910) nat`, i.e. `approximation_from_hypotheses_w070138_15077` applied to the conditional hypothesis, the iterated bound obtained from `size_exponential_bound` via `opaque_equality_234577_instance` and `depth_bound_estimate_holds` (yielding `size_bound_implies_iterated_bound_w085908_15075`), and the Diophantine property. From the body of `w070138`, this is the family, in `n`, obtained by applying `nat` to `n`, `x = 12*(n+2)+65`, and `B = tower 2 x`; the needed `log_product_lower_bound_w252312 (n+2) B` comes from `w570589` at `j = n+2`. Since `x+1 = 12*n+90`, this gives exactly `w351061.w773498`.

6. **Second conjunct: the companion logarithmic statement.** The second component is `fun a b c ha hb hab e hc hl => by simpa using w439130.w873140.w489035 above (w439130.w873140.w410714 size w086910) h a b c ha hb hab e hc (by simpa using hl)`. The theorem `w489035` (`log_bound_from_main_at_12_78`) proves `log_inequality_bound_w451474 12 78` from `h : main_implication_log_bound` and the conditional hypothesis; `w053171` then converts this into the companion proposition `coprime_log_inequality_w704086`.

7. **Supplying the conditional hypothesis.** `w439130.w873140.v942309` builds `w570589` by applying `w403962.w233010.w854193.w014220 : main_hypothesis_bundle_implication_w754598` to four arguments: `w403962.w233010.w854193.w950292 : logarithmic_bound_predicate`, `w403962.w233010.w854193.v929803 : conjunction_of_bounds`, `(w403962.w233010.w854193.w473868 w439130.w286904.w199459 w846084.elim) : main_conjecture_statement_w834351`, and `(w403962.w233010.w854193.w378110 w403962.w233010.w854193.w814634 (w403962.w233010.w854193.w970533 w403962.w233010.w854193.w533247) (w403962.w233010.w854193.w483675 w403962.w233010.w854193.w439643 (w403962.w233010.w854193.w441499 w403962.w233010.w854193.w439643 (w403962.w233010.w854193.w591879 w403962.w233010.w854193.w121350 w403962.w233010.w854193.w026491))) : main_implication_statement_w466079`. The type `main_hypothesis_bundle_implication_w754598` says exactly that these four inputs yield the conditional `∀ B, multisorted_complexity_property polynomial_smoothness B → ∀ j, 2 ≤ j → log_product_lower_bound_w252312 j (eval_with_offset B j)`.

8. **Supplying the side conditions.** `w403962.w233010.w854193.w336478 : size_exponential_bound` proves the size bound `size j ≤ 2^(48*j*(depth j+1))` for `j ≥ 2`. `w403962.w233010.w854193.w430051 : diophantine_approximation_property_w590723` proves the conditional natural-number abc implication by splitting on whether `Real.log c < B` or `B ≤ Real.log c`. `w403962.w233010.w854193.w293536 : main_implication_log_bound` proves the iterated-logb hypothesis using floors of `Real.logb 2 (Real.logb 2 (Real.logb 2 c))`.

9. **Conclusion.** Projecting the first component of `w439130.w873140.v942309` gives `w439130.w398142`, hence `w072955.w765667`, hence the public statement `AbcInequalityRationals.Statement`.

**Confidence:** medium

## Remaining gaps

- The exact statements of the instance-level arguments w403962.w233010.w854193.w014220, w950292, v929803, w473868, w378110, w814634, w970533, w533247, w483675, w439643, w441499, w591879, w121350, w026491 are not shown; only their root-namespace counterparts (e.g. unconditional_main_hypothesis_bundle, logarithmic_bound_main_theorem, base_counting_bound_implies_conjunction_of_bounds) are glossed.
- The exact binder structure of w439130.w873140.w070138 (approximation_from_hypotheses_w070138_15077) and w439130.w873140.w489035 (log_bound_from_main_at_12_78) is described only at the level of the glossary meaning; the precise argument order and implicit binders are open.
- The roles of the extra arguments @w439130.w873140.w457980 (theorem_w779380_w885786 : sieve_function_property error_bound_expression_w885786) and @w439130.E.w969710.w323943 (opaque_main_approximation_hypothesis) passed to w053171 inside v942309 are not visible from the shown signature of w053171.
- The constants @w622782, @lifts, depth, size, and w506519 are used but their definitions are not provided; the exact equality statement of w439130.w873140.w410714 (opaque_equality_234577_instance) is also not shown.