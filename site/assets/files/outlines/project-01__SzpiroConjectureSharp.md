# project-01 — SzpiroConjectureSharp (refined)


## Statement (plain)

The public target is SzpiroConjectureSharp.Statement, definitionally OverField ∧ OverRationals. OverField asserts that for the explicit constant C(d,m) = 7 * 2^(2^(((d+3)!^160) * (36m+42)^2)) + 72, three sharp inequalities hold over every number field F of degree d and every Weierstrass curve W/F with nonzero discriminant: a Faltings-height bound (faltings_height_bound_C), a conductor-height bound (conductor_height_bound_C), and a minimal-discriminant-height bound (minimal_discriminant_height_bound_C). OverRationals is the integral/rational half involving sizeRoot, integerConstant, conductor, faltingsHeightInt and tamagawaProduct. The supplied spine proves only the OverField half.

## Definitions

- `SzpiroConjectureSharp.Statement` — **Statement**: The public theorem statement: OverField ∧ OverRationals.
- `SzpiroConjectureSharp.OverField` — **OverField**: The three sharp field inequalities for the explicit constant C(d,m) = 7 * 2^(2^(((d+3)!^160)*(36m+42)^2)) + 72.
- `SzpiroConjectureSharp.OverRationals` — **OverRationals**: Explicit coefficient, Faltings-height and Tamagawa-product bounds for globally minimal integral Weierstrass curves; no proof is supplied.
- `SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith` — **SzpiroFieldSharpWith**: Sharp Szpiro inequality with constant C over number fields; identified with faltings_height_bound_C (w387988.w482761).
- `SzpiroConjectureSharp.Corollaries.JInvariantHeightFieldSharpWith` — **JInvariantHeightFieldSharpWith**: Sharp bound for the conductor height; identified with conductor_height_bound_C (w387988.w547942).
- `SzpiroConjectureSharp.Corollaries.GeneralisedSzpiroFieldSharpWith` — **GeneralisedSzpiroFieldSharpWith**: Sharp bound for the minimal-discriminant height; identified with minimal_discriminant_height_bound_C (w387988.w405191).
- `w351061.ht` — **normalized_log_height_ht_91226**: Normalized logarithmic height of x in a number field F: logHeight₁(x) / [F:ℚ].
- `w351061.w647290` — **normalized_varying_places_height**: Normalized sum of log absolute norms of places where x or x-1 has non-unit valuation, divided by [F:ℚ].
- `w351061.w725609` — **height_bound_property_w725609**: For degree-d number fields, ht(x) ≤ (1+ε)(h(x) + log|disc|/d) + C for all nonzero x ≠ 1.
- `w439130.w658736.w592345` — **tower_growth_function_w592345**: tower_growth_function_w592345(d, n) = 2^(2^((d+3)!^160 * (n+2)^2)), a doubly-exponential growth function.
- `w439130.w078010.w754962` — **diophantine_approximation_bound_w754962**: For all d, n : ℕ, height_bound_property_w725609 holds at d, 1/(n+1), and the doubly-exponential bound.
- `w439130.w078010.w681638` — **diophantine_approximation_bound_w681638**: Theorem proving diophantine_approximation_bound_w754962.
- `w439130.w658736.w882926` — **approximation_property_of_growth_function**: ∀ d t, height_bound_property_w725609 d (1/(t+1)) (tower_growth_function_w592345 d t).
- `w387988.w865801` — **linear_formula_36m40**: linear_formula_36m40 m = 36*m + 40.
- `w387988.w155440` — **helper_C_seven_times_plus_seventy_two**: helper_C_seven_times_plus_seventy_two C d m = 7*C d (36*m+40) + 72; with C = tower_growth_function_w592345 this is the explicit constant in OverField.
- `w387988.w816832` — **helper_C_two_times_plus_fifteen**: helper_C_two_times_plus_fifteen C d m = 2*C d (g m) + 15; the second derived construction used in bounded_function_yields_two_properties_w191551.
- `w439130.w658736.w897224` — **bound_function_identity_1**: helper_C_seven_times_plus_seventy_two tower_growth_function_w592345 = fun d m => 7 * 2^(2^(((d+3)!^160)*(36m+42)^2)) + 72.
- `w387988.w482761` — **faltings_height_bound_C**: For all number fields F of degree d and Weierstrass curves W/F with nonzero discriminant, the Faltings height of W is bounded by (6+1/(m+1)) * (Szpiro ratio + log|disc F|/d) + C d m.
- `w387988.w547942` — **conductor_height_bound_C**: Same shape as faltings_height_bound_C but for the conductor height of W.
- `w387988.w405191` — **minimal_discriminant_height_bound_C**: Same shape but for the minimal discriminant height of W.
- `w387988.w021869` — **faltings_height_w021869**: Faltings height of a Weierstrass curve: sum of local heights over embeddings divided by degree.
- `w387988.w372971` — **conductor_height_w372971**: Sum over height-one primes of kodaira_type_indicator times log absolute norms, divided by [F:ℚ].
- `w387988.w072606` — **naive_height**: Sum over height-one primes of reduction levels times log absolute norms, divided by [F:ℚ].
- `w387988.w420111` — **j_invariant_variant**: The element c₄³ / Δ of the Weierstrass curve.
- `w387988.v405730` — **kodaira_type_indicator**: Returns 0, 1, or 2 according to reduction-type conditions at level+1.
- `w387988.w029572` — **reduction_level**: Infimum of naturals n such that some minimal model W' has discriminant failing the smallness condition at level n+1.
- `w387988.w737083` — **minimal_at_v**: All Weierstrass coefficients a₁, a₂, a₃, a₄, a₆ satisfy the smallness condition at valuation v with n=0.
- `w387988.w116968` — **minimal_model_at_v_w116968**: W' is a variable change of W and W' is minimal at v.
- `w387988.w601363` — **valuation_le_exp_neg_n**: The valuation of x at a height-one prime v is at most exp(-n).
- `w387988.w670095` — **double_sequence_result_b**: For all C : ℕ→ℕ→ℕ satisfying the 1/(t+1) growth bound, two properties hold on helper_C_seven_times_plus_seventy_two C.
- `w387988.w664660` — **double_sequence_growth_result_b**: Theorem instance of double_sequence_result_b obtained from four_hypotheses_imply_double_sequence_result_b.
- `w387988.w042403` — **four_hypotheses_imply_constant_bound_prop**: constant_bound_derivation → local_bound_inequality → global_height_bounds → degenerate_curve_height_bound → double_sequence_result_b.
- `w387988.w766816` — **four_hypotheses_imply_conclusion_d**: Theorem proving four_hypotheses_imply_constant_bound_prop.
- `w387988.w068691` — **four_hypotheses_imply_double_sequence_result_b**: Turns the proved four-hypothesis implication into the reusable proposition double_sequence_result_b.
- `w387988.w782516` — **constant_bound_derivation**: Under small epsilon, the prior hypotheses imply the constant-parametrized height bound w044962.
- `w387988.w075873` — **main_constant_bound_derivation**: Theorem version of constant_bound_derivation (file's main theorem on constant-parametrized height bounds).
- `w387988.w917284` — **local_bound_inequality**: For non-degenerate curves with nonzero c₄ and c₆, a local bound inequality involving adjusted valuations holds.
- `w387988.w806936` — **valuation_divisibility_condition_w806936**: Under valuation and non-degeneracy conditions, a divisibility property on valuations holds.
- `w387988.w143223` — **divisibility_implies_local_bound_trivial**: Trivial wrapper: the divisibility condition implies the local bound inequality.
- `w387988.w309048` — **global_height_bounds**: For non-degenerate curves, the Faltings height and related quantities are bounded by local height sums over all places.
- `w387988.w742034` — **main_result_global_height_bounds**: Theorem version of global_height_bounds.
- `w387988.w716368` — **degenerate_curve_height_bound**: For curves with zero discriminant but c₄=0 or c₆=0, the height is bounded by a multiple of another quantity plus 12*log(6).
- `w387988.w926989` — **degenerate_curve_height_bound_instance**: Theorem instance of degenerate_curve_height_bound.
- `w387988.w574339` — **two_hypotheses_imply_bounded_function_prop**: conjecture_height_inequality_epsilon → height_bound_log_1729_w567880 → bounded_function_yields_two_properties_w191551.
- `w387988.w248187` — **two_hypotheses_imply_bounded_function_property**: Theorem proving two_hypotheses_imply_bounded_function_prop.
- `w387988.w718820` — **two_hypotheses_imply_bounded_function_properties**: Turns the proved two-hypothesis implication into the reusable proposition bounded_function_yields_two_properties_w191551.
- `w387988.w191551` — **bounded_function_yields_two_properties_w191551**: For all C satisfying the bound condition, two derived constructions of C each satisfy a respective property.
- `w387988.w566074` — **bounded_function_yields_two_properties_w566074**: Theorem instance of bounded_function_yields_two_properties_w191551.
- `w387988.w103668` — **conjecture_height_inequality_epsilon**: Under conditions on ε, B, and a height inequality, a bound on the height of a Weierstrass curve holds involving local terms and B.
- `w387988.w495191` — **height_inequality_epsilon_conjecture**: Theorem version of conjecture_height_inequality_epsilon.
- `w387988.w567880` — **height_bound_log_1729_w567880**: For any Weierstrass curve over a number field with nonzero discriminant, 12 times one height invariant is at most another plus log 1729.
- `w387988.w118973` — **height_bound_log_1729_w118973**: Theorem version of height_bound_log_1729_w567880.
- `w387988.w292793` — **height_bound_with_error_w292793**: Under hypotheses on ε, K, and height_bound_property_w725609, a lower bound on faltings_height_w021869(W) in terms of conductor_height_w372971(W), log|discr F|, and K.
- `w387988.w141654` — **log_1728_lt_eight**: The natural logarithm of 1728 is less than 8.
- `w387988.w336582` — **szpiro_height_bound_with_normalized_discriminant_term**: For all number fields F of degree d and elliptic curves W over F, a height invariant is bounded by (1/2+1/(m+1)) times a height plus log|disc F|/d, plus C(d,m).
- `w439130.w658736.w408426` — **bound_function_properties_w408426**: The explicit function 7·2^(2^((d+3)!^160·(36m+42)²)) + 72 satisfies faltings_height_bound_C, conductor_height_bound_C and minimal_discriminant_height_bound_C.
- `w791800.w685450` — **szpiro_corollaries_identification**: Ten Szpiro sharp corollary definitions equal their concrete counterparts.
- `w791800.w903619` — **szpiro_field_sharp_with_identification**: SzpiroFieldSharpWith = faltings_height_bound_C.
- `w791800.w986897` — **j_invariant_height_field_sharp_identification**: JInvariantHeightFieldSharpWith = conductor_height_bound_C.
- `w791800.w231227` — **generalised_szpiro_field_sharp_identification**: GeneralisedSzpiroFieldSharpWith = minimal_discriminant_height_bound_C.
- `w791800.w118672` — **over_field_type_characterization**: OverField equals the type of the specific opaque term @w439130.w658736.w408426.
- `w791800.w765667` — **over_field_holds**: Theorem: SzpiroConjectureSharp.OverField holds.

## Lemma ladder

- `w791800.w685450` — szpiro_corollaries_identification identifies the ten public definitions with their internal twins normalized_log_height_ht_91226, valuation_le_exp_neg_n, minimal_at_v, minimal_model_at_v_w116968, reduction_level, kodaira_type_indicator, naive_height, conductor_height_w372971, j_invariant_variant, faltings_height_w021869. _(Anchor bundle identifying public names with internal definitions.)_
- `w791800.w903619` — szpiro_field_sharp_with_identification : SzpiroFieldSharpWith = faltings_height_bound_C. _(Anchor for the Faltings-height inequality predicate.)_
- `w791800.w986897` — j_invariant_height_field_sharp_identification : JInvariantHeightFieldSharpWith = conductor_height_bound_C. _(Anchor for the conductor-height predicate.)_
- `w791800.w231227` — generalised_szpiro_field_sharp_identification : GeneralisedSzpiroFieldSharpWith = minimal_discriminant_height_bound_C. _(Anchor for the minimal-discriminant-height predicate.)_
- `w439130.w658736.w897224` — bound_function_identity_1 : helper_C_seven_times_plus_seventy_two tower_growth_function_w592345 = fun d m => 7 * 2^(2^(((d+3)!^160)*(36m+42)^2)) + 72. _(Identifies the internal constant builder with the explicit constant in OverField.)_
- `w439130.w078010.w681638` — diophantine_approximation_bound_w681638 : diophantine_approximation_bound_w754962. _(Proves that the explicit raw constant satisfies the one-parameter sharp schema.)_
- `w439130.w658736.w882926` — approximation_property_of_growth_function : ∀ d t, height_bound_property_w725609 d (1/(t+1)) (tower_growth_function_w592345 d t). _(Supplies the hypothesis required by double_sequence_result_b and bounded_function_yields_two_properties_w191551.)_
- `w387988.w141654` — log_1728_lt_eight : log 1728 < 8. _(Numeric lemma used inside four_hypotheses_imply_conclusion_d to absorb the j-invariant constant.)_
- `w387988.w766816` — four_hypotheses_imply_conclusion_d : four_hypotheses_imply_constant_bound_prop; it proves max (naive_height W) (ht (j_invariant_variant W) - log 1728) ≤ (6 + 1/(m+1))*(conductor_height_w372971 W + log|discr F|/d) + (7*C d (linear_formula_36m40 m)+56), then splits it into faltings_height_bound_C (helper_C_seven_times_plus_seventy_two C) and conductor_height_bound_C (helper_C_seven_times_plus_seventy_two C). _(Proves the four-hypothesis Szpiro/conductor implication.)_
- `w387988.w068691` — four_hypotheses_imply_double_sequence_result_b : four_hypotheses_imply_constant_bound_prop → double_sequence_result_b, by applying the four antecedents to main_constant_bound_derivation, (divisibility_implies_local_bound_trivial (valuation_divisibility_condition_w806936)), main_result_global_height_bounds, degenerate_curve_height_bound_instance. _(Turns the proved implication into the reusable proposition double_sequence_result_b.)_
- `w387988.w664660` — double_sequence_growth_result_b : double_sequence_result_b := four_hypotheses_imply_double_sequence_result_b four_hypotheses_imply_conclusion_d. _(Supplies the first two components of the final triple.)_
- `w387988.w248187` — two_hypotheses_imply_bounded_function_property : two_hypotheses_imply_bounded_function_prop; from the two hypotheses it applies height_bound_with_error_w292793 at ε = 1/(36m+41) and ε = 1/(3m+8), then linear arithmetic to produce minimal_discriminant_height_bound_C (helper_C_seven_times_plus_seventy_two C) and the extra component. _(Proves the two-hypothesis generalised implication.)_
- `w387988.w718820` — two_hypotheses_imply_bounded_function_properties : two_hypotheses_imply_bounded_function_prop → bounded_function_yields_two_properties_w191551, by applying the two antecedents to height_inequality_epsilon_conjecture and height_bound_log_1729_w118973. _(Turns the proved implication into the reusable proposition bounded_function_yields_two_properties_w191551.)_
- `w387988.w566074` — bounded_function_yields_two_properties_w566074 : bounded_function_yields_two_properties_w191551 := two_hypotheses_imply_bounded_function_properties two_hypotheses_imply_bounded_function_property. _(Supplies the third component of the final triple.)_
- `w439130.w658736.w408426` — bound_function_properties_w408426 : ∀ C, C = explicit constant → faltings_height_bound_C C ∧ conductor_height_bound_C C ∧ minimal_discriminant_height_bound_C C. _(Main internal theorem: rewrites C to helper_C_seven_times_plus_seventy_two tower_growth_function_w592345 and packages double_sequence_growth_result_b and bounded_function_yields_two_properties_w566074 applied to approximation_property_of_growth_function.)_
- `w791800.w118672` — over_field_type_characterization : OverField = (type_of% @w439130.w658736.w408426). _(Glue transporting the internal triple to the public OverField.)_
- `w791800.w765667` — over_field_holds : OverField. _(Final assembly of the field half: over_field_type_characterization.mpr @w439130.w658736.w408426.)_

## Proof outline

The public target is SzpiroConjectureSharp.Statement, definitionally OverField ∧ OverRationals. The supplied spine proves only OverField; the rational half is absent.

1. Anchors. szpiro_corollaries_identification (w791800.w685450) identifies the ten public definitions with their internal twins (normalized_log_height_ht_91226, valuation_le_exp_neg_n, minimal_at_v, minimal_model_at_v_w116968, reduction_level, kodaira_type_indicator, naive_height, conductor_height_w372971, j_invariant_variant, faltings_height_w021869). szpiro_field_sharp_with_identification, j_invariant_height_field_sharp_identification and generalised_szpiro_field_sharp_identification identify SzpiroFieldSharpWith, JInvariantHeightFieldSharpWith and GeneralisedSzpiroFieldSharpWith with faltings_height_bound_C, conductor_height_bound_C and minimal_discriminant_height_bound_C.

2. Constants. linear_formula_36m40 m = 36*m+40. tower_growth_function_w592345 d n = 2 ^ 2 ^ ((d+3)!^160 * (n+2)^2). helper_C_seven_times_plus_seventy_two C d m = 7*C d (36*m+40)+72. bound_function_identity_1 shows that helper_C_seven_times_plus_seventy_two tower_growth_function_w592345 is exactly the explicit constant in OverField.

3. Analytic input. diophantine_approximation_bound_w754962 states that the explicit raw constant satisfies height_bound_property_w725609 with ε = 1/(n+1). diophantine_approximation_bound_w681638 proves it. approximation_property_of_growth_function rewrites tower_growth_function_w592345 and applies it to obtain ∀ d t, height_bound_property_w725609 d (1/(t+1)) (tower_growth_function_w592345 d t).

4. Faltings/conductor half. four_hypotheses_imply_conclusion_d proves four_hypotheses_imply_constant_bound_prop. It proves a key estimate bounding max (naive_height W) (ht (j_invariant_variant W) - log 1728) by (6 + 1/(m+1))*(conductor_height_w372971 W + log|discr F|/d) + (7*C d (linear_formula_36m40 m)+56), then splits the maximum. The conductor branch uses log_1728_lt_eight : log 1728 < 8 to absorb the constant. four_hypotheses_imply_double_sequence_result_b instantiates the four antecedents (constant_bound_derivation, local_bound_inequality via divisibility_implies_local_bound_trivial (valuation_divisibility_condition_w806936), global_height_bounds, degenerate_curve_height_bound) to obtain double_sequence_result_b, and double_sequence_growth_result_b := that applied to four_hypotheses_imply_conclusion_d.

5. Generalised half. two_hypotheses_imply_bounded_function_property proves two_hypotheses_imply_bounded_function_prop by applying height_bound_with_error_w292793 at ε = 1/(36m+41) and ε = 1/(3m+8), then linear arithmetic. two_hypotheses_imply_bounded_function_properties instantiates the two antecedents (conjecture_height_inequality_epsilon, height_bound_log_1729_w567880) to obtain bounded_function_yields_two_properties_w191551, and bounded_function_yields_two_properties_w566074 := that applied to the theorem.

6. Packaging. bound_function_properties_w408426 takes C equal to the explicit constant, rewrites via hC and ← bound_function_identity_1 to helper_C_seven_times_plus_seventy_two tower_growth_function_w592345, and returns ⟨(double_sequence_growth_result_b _ approximation_property_of_growth_function).1, (double_sequence_growth_result_b _ approximation_property_of_growth_function).2, (bounded_function_yields_two_properties_w566074 _ approximation_property_of_growth_function).1⟩.

7. Glue. over_field_type_characterization rewrites OverField into (type_of% @w439130.w658736.w408426), and over_field_holds : OverField is over_field_type_characterization.mpr @w439130.w658736.w408426.

8. Missing assembly. To obtain Statement, one still needs a proof of OverRationals and a final conjunction. No such proof is present in the supplied material.

**Confidence:** medium

## Remaining gaps

- No proof of SzpiroConjectureSharp.OverRationals is supplied, so the full conjunction Statement is not reconstructed.
- The final theorem assembling Statement := OverField ∧ OverRationals is not present in the supplied spine.
- The target w044962 of constant_bound_derivation (the constant-parametrized height bound) is not in the glossary, so the exact conclusion of four_hypotheses_imply_constant_bound_prop remains opaque.
- The extra component szpiro_height_bound_with_normalized_discriminant_term (helper_C_two_times_plus_fifteen C) produced by bounded_function_yields_two_properties_w191551 is not used in OverField and is not explained by the supplied material.
- The exact public theorem name, if any, proving Statement is not included in the given declarations.