# project-05 — SzpiroConjecture (refined)


## Statement (plain)

The public theorem `SzpiroConjecture.Statement` is the conjunction of three assertions: (1) `OverField` — the sharp Szpiro-type inequality over number fields: for every number field F of degree d over ℚ and every elliptic curve W/F with nonzero discriminant, logMinDisc W ≤ (6 + 1/(m+1)) * (logTameCond W + log|disc F|/d) + C d m, where C = `szpiroFieldSharpConst sharpConstant` (C d m = 7 * C' d (36*m+40) + 72 via `helper_C_seven_times_plus_seventy_two`, sharpConstant d n = `helper_fn_d_n_alt` d n = tower (100*(d+1)) (d+n), tower = `iterated_power_tower_w719260` with tower 0 x = x, tower (h+1) x = 2^tower h x); (2) `ConstantComputable` — this constant is computable (Computable₂); (3) `OverRationals` — an effective bound on the naive height of a globally minimal Weierstrass curve over ℤ via `sizeRoot` with ε = 1/(n+6), K = `integerConstant (n+5)` = tower 3 (12*(n+5)+90), and N = the conductor of the base change to ℚ.

## Definitions

- `SzpiroConjecture.AbcStatement.tower` — **tower (iterated_power_tower_w719260)**: Iterated power-of-two tower: tower 0 x = x, tower (h+1) x = 2^(tower h x); twin w351061.w719260.
- `SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant` — **sharpConstant (helper_fn_d_n_alt)**: sharpConstant d n = tower (100*(d+1)) (d+n); twin w439130.w363232.w221412.
- `SzpiroConjecture.Corollaries.szpiroIndex` — **szpiroIndex (linear_formula_36m40)**: Index shift szpiroIndex m = 36*m+40; twin w387988.w865801.
- `SzpiroConjecture.Corollaries.szpiroFieldSharpConst` — **szpiroFieldSharpConst (helper_C_seven_times_plus_seventy_two)**: Final constant C d m = 7 * C' d (szpiroIndex m) + 72; twin w387988.w155440.
- `w351061.w725609` — **height_bound_property_w725609 (ElementwiseSzpiroBound)**: For degree-d number fields, ht x ≤ (1+ε)*(normalized_varying_places_height x + log|disc F|/d) + C for all x ≠ 0,1 — an abc/Szpiro inequality for field elements.
- `w351061.w210039` — **diophantine_approximation_height_bound_w210039 (ElementwiseSzpiroExplicit)**: ∀ d n, the elementwise bound holds at ε = 1/(n+1) with C = tower (100*(d+1)) (d+n).
- `w387988.w670095` — **double_sequence_result_b (CurveFromElementwise)**: Any double sequence C : ℕ→ℕ→ℕ satisfying the growth bound at 1/(t+1) yields the two curve-level bounds faltings_height_bound_C and conductor_height_bound_C at helper_C_seven_times_plus_seventy_two C.
- `w387988.w042403` — **four_hypotheses_imply_constant_bound_prop (MainImplicationChain)**: Four hypotheses (constant_bound_derivation, local_bound_inequality, global_height_bounds, degenerate_curve_height_bound) implying the constant-parametrized height bound.
- `w387988.w262980` — **computable_binary_function_preserves_computability_w262980 (ConstantConstructorsComputable)**: If A : ℕ→ℕ→ℕ is computable₂, then five derived constructions of A (helper_A_seven_times_plus_twelve, helper_C_seven_times_plus_seventy_two, helper_A_two_times_plus_twelve, helper_C_two_times_plus_fifteen, helper_A_base_case) are all computable.
- `w387988.w420111` — **j_invariant_variant (c4CubedOverDelta)**: w420111 W = W.c₄³ / W.Δ, the quantity whose height appears in the companion inequality conductor_height_bound_C.
- `w387988.w482761` — **faltings_height_bound_C (SzpiroFieldSharpWith)**: Sharp Szpiro inequality over number fields with additive constant C: Faltings height of W bounded by (6+1/(m+1))*(Szpiro ratio + log|disc F|/d) + C d m.
- `w387988.w547942` — **conductor_height_bound_C**: Companion bound: conductor height of W bounded by the same expression plus C d m.
- `SzpiroConjecture.OverField` — **OverField**: faltings_height_bound_C instantiated at szpiroFieldSharpConst sharpConstant.
- `SzpiroConjecture.ConstantComputable` — **ConstantComputable**: Computable₂ of the instantiated constant.
- `SzpiroConjecture.OverRationals` — **OverRationals**: Effective height bound for globally minimal integral Weierstrass curves via sizeRoot and conductor.
- `SzpiroConjecture.Statement` — **Statement**: Conjunction OverField ∧ ConstantComputable ∧ OverRationals.

## Lemma ladder

- `w307933.w280367` — szpiro_ab_tower_equality: tower = iterated_power_tower_w719260 (rfl). _(Anchor for the tower definition.)_
- `w307933.w112026` — szpiro_sharp_constant_equality: sharpConstant = helper_fn_d_n_alt, by funext/unfold and szpiro_ab_tower_equality. _(Anchor for the explicit constant.)_
- `w307933.w326862` — szpiro_field_sharp_with_equality: SzpiroFieldSharpWith = faltings_height_bound_C (rfl). _(Anchor for the inequality statement.)_
- `w307933.w595864` — szpiro_field_sharp_const_equality: szpiroFieldSharpConst = helper_C_seven_times_plus_seventy_two (rfl). _(Anchor for the constant construction.)_
- `w307933.w685450` — szpiro_corollaries_definitions_match: all nine local invariants (DivAt, IntegralAt, IsModelAt, minDiscOrd, condExp, logMinDisc, logTameCond, szpiroIndex, szpiroFieldSharpConst) equal their external twins by rfl. _(Bundle of definitional anchors.)_
- `w439130.w966260.w571763` — w210039_from_w351061: ∀ d n, height_bound_property_w725609 d (1/(n+1)) (tower (100*(d+1)) (d+n)), proved from height_bound_property_holds_for_combined_bound (w559509) and w237634_upper_bound (w927675). _(Element-wise Szpiro inequality with the explicit tower constant.)_
- `w439130.w363232.w882926` — bound_d_n_alt: ∀ d n, height_bound_property_w725609 d (1/(n+1)) (helper_fn_d_n_alt d n), from w210039_from_w351061. _(Restates the elementwise bound in terms of sharpConstant.)_
- `w387988.w766816` — four_hypotheses_imply_conclusion_d: the four hypotheses (constant_bound_derivation, local_bound_inequality, global_height_bounds, degenerate_curve_height_bound) imply double_sequence_result_b, via a key estimate bounding max (logMinDisc W) (ht (c₄³/Δ) - log 1728) by (6+1/(m+1))*(logTameCond W + log|disc F|/d) + (7*C d (36m+40) + 56). _(Main transfer theorem from elementwise to curve-level bounds.)_
- `w387988.w068691` — four_hypotheses_imply_double_sequence_result_b: four_hypotheses_imply_constant_bound_prop → double_sequence_result_b, by applying the four concrete hypotheses main_constant_bound_derivation (w075873), divisibility_implies_local_bound_trivial + valuation_divisibility_condition_w806936 (w143223, w806936), main_result_global_height_bounds (w742034), degenerate_curve_height_bound_instance (w926989). _(Instantiates the implication chain.)_
- `w387988.w664660` — double_sequence_growth_result_b: double_sequence_result_b := four_hypotheses_imply_double_sequence_result_b four_hypotheses_imply_conclusion_d. _(Establishes the elementwise-to-curve transfer.)_
- `w439130.w276051.w460399.w336477` — conjunction_two_height_bounds_on_element_C: faltings_height_bound_C (helper_C_seven_times_plus_seventy_two helper_fn_d_n_alt) ∧ conductor_height_bound_C (helper_C_seven_times_plus_seventy_two helper_fn_d_n_alt) := double_sequence_growth_result_b _ bound_d_n_alt. _(The sharp curve-level inequality for the explicit constant — the content of OverField.)_
- `w387988.w384288` — computable_binary_function_preserves_computability_w384288: computability of A is preserved by the five constant constructors, built from computable_linear_function_w778678 (n ↦ a*n+b) and computable_composition_w063409. _(Computability engine for the constants.)_
- `w439130.w276051.w141059.w229061` — computable_fn_composition: Computable₂ (helper_C_seven_times_plus_seventy_two helper_fn_d_n_alt) := (computable_binary_function_preserves_computability_w384288 _ helper_fn_d_n_alt.to_comp).2.1. _(Proves ConstantComputable.)_
- `w307933.w118672` — szpiro_conjecture_type_classification: OverField = (type_of% conjunction_two_height_bounds_on_element_C).1 and ConstantComputable = (type_of% computable_fn_composition), by unfolding and the anchors. _(Transports internal theorems to the public propositions.)_
- `w307933.w765667` — szpiro_conjecture_over_field_and_computable: OverField ∧ ConstantComputable. _(Proves the first two conjuncts of Statement.)_

## Proof outline

The public goal `SzpiroConjecture.Statement` is the conjunction `OverField ∧ ConstantComputable ∧ OverRationals`. The supplied spine establishes the first two conjuncts; the third is not covered here.

1. **Definitional anchors.** The public definitions are definitionally equal to their internal twins: `szpiro_ab_tower_equality` identifies `tower` with `iterated_power_tower_w719260`; `szpiro_sharp_constant_equality` upgrades this (via `funext` and unfolding) to `sharpConstant = helper_fn_d_n_alt`; `szpiro_field_sharp_with_equality` and `szpiro_field_sharp_const_equality` identify `SzpiroFieldSharpWith` and `szpiroFieldSharpConst` with `faltings_height_bound_C` and `helper_C_seven_times_plus_seventy_two`; `szpiro_corollaries_definitions_match` bundles the local invariants (`DivAt`, `IntegralAt`, `IsModelAt`, `minDiscOrd`, `condExp`, `logMinDisc`, `logTameCond`, `szpiroIndex`, `szpiroFieldSharpConst`).

2. **Element-wise Szpiro with the explicit constant.** `w210039_from_w351061` proves `diophantine_approximation_height_bound_w210039`: for all d, n and all number fields F of degree d, every x ≠ 0,1 satisfies `ht x ≤ (1 + 1/(n+1)) * (normalized_varying_places_height x + log|disc F|/d) + tower (100*(d+1)) (d+n)`. Its proof combines `height_bound_property_holds_for_combined_bound` with the constant comparison `w237634_upper_bound` (bounding the combined bound function above by the tower). `bound_d_n_alt` restates this with `helper_fn_d_n_alt` (= `sharpConstant`).

3. **Transfer from elements to curves.** `double_sequence_result_b` says: any double sequence C satisfying the growth bound at 1/(t+1) yields the curve-level sharp inequality `faltings_height_bound_C (helper_C_seven_times_plus_seventy_two C)` (and the companion `conductor_height_bound_C`). This is obtained by applying the implication chain `four_hypotheses_imply_constant_bound_prop` (four hypotheses → conclusion), proved by `four_hypotheses_imply_conclusion_d` via a key estimate bounding `max (logMinDisc W) (ht (W.c₄³/W.Δ) - log 1728)` by `(6 + 1/(m+1)) * (logTameCond W + log|disc F|/d) + (7*C d (36m+40) + 56)`, and instantiated by `four_hypotheses_imply_double_sequence_result_b` with the concrete hypotheses `main_constant_bound_derivation`, `divisibility_implies_local_bound_trivial` + `valuation_divisibility_condition_w806936`, `main_result_global_height_bounds`, `degenerate_curve_height_bound_instance`; `double_sequence_growth_result_b` packages this.

4. **The sharp inequality.** `conjunction_two_height_bounds_on_element_C` instantiates the transfer at C = `helper_fn_d_n_alt` with the elementwise bound `bound_d_n_alt`, giving `faltings_height_bound_C (helper_C_seven_times_plus_seventy_two helper_fn_d_n_alt) ∧ conductor_height_bound_C (helper_C_seven_times_plus_seventy_two helper_fn_d_n_alt)` — exactly the content of `OverField` after the anchors.

5. **Computability.** `computable_binary_function_preserves_computability_w384288` proves computability is preserved by the five constant constructors, built from `computable_linear_function_w778678` (n ↦ a*n+b) and the composition lemma `computable_composition_w063409`. `computable_fn_composition` extracts `Computable₂ (helper_C_seven_times_plus_seventy_two helper_fn_d_n_alt)` from it, giving `ConstantComputable`.

6. **Assembly.** `szpiro_conjecture_type_classification` rewrites `OverField` and `ConstantComputable` into the types of the internal theorems using the anchors; `szpiro_conjecture_over_field_and_computable` packages them as `OverField ∧ ConstantComputable`.

7. **Remaining conjunct.** `OverRationals` (the effective height bound via `sizeRoot`, `integerConstant`, and `conductor`) has no declaration in the given spine and must be proved elsewhere.

**Confidence:** high

## Remaining gaps

- The third conjunct `OverRationals` has no declaration in the given spine; its proof is missing and must be located in another proved file.
- The four hypotheses of the implication chain are now named (constant_bound_derivation, local_bound_inequality, global_height_bounds, degenerate_curve_height_bound) and their concrete instantiations (main_constant_bound_derivation, divisibility_implies_local_bound_trivial, valuation_divisibility_condition_w806936, main_result_global_height_bounds, degenerate_curve_height_bound_instance) are identified, but their precise statements remain partially opaque (e.g. the exact form of the local bound inequality and the constant-parametrized height bound w044962).
- The companion inequality conductor_height_bound_C (involving ht (W.c₄³/Δ)) is proved alongside faltings_height_bound_C but is not used in the final assembly of Statement.
- The internal predicate w237634 (bounded above by the tower in w237634_upper_bound) is not further explained by the glossary; its identification with the combined bound function used in height_bound_property_holds_for_combined_bound is assumed.