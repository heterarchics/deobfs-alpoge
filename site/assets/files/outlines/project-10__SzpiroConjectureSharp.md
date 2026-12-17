# project-10 — SzpiroConjectureSharp (refined)


## Statement (plain)

The public theorem `SzpiroConjectureSharp.Statement` is the conjunction of two claims. (1) `OverField`: the explicit constant C(d,m) = 7 * 2^(2^((d+3)!^160 * (36m+42)^2)) + 72 witnesses three sharp Szpiro-type bounds over every number field F of degree d: for every Weierstrass curve W/F with nonzero discriminant, logMinDisc W ≤ (6 + 1/(m+1)) * (logTameCond W + log |disc F| / d) + C d m, and the same bound with absoluteLogHeight (jInv W) and with naiveCurveHeight W in place of logMinDisc W. (2) `OverRationals`: for every globally minimal Weierstrass curve W over ℤ with W.Δ ≠ 0, every n : ℕ, and B = sizeRoot (1/(n+6)) (integerConstant (n+5)) (conductor (W.baseChange ℚ)), where sizeRoot ε K N = 6 * (K * (36N)^(1+ε))^(1/(2*(1-5ε))) and integerConstant n = tower 3 (12n+90) with tower 0 x = x and tower (h+1) x = 2^(tower h x), one has max(|W.c₄|^3, |W.c₆|^2, 1728*|W.Δ|) ≤ B^12, faltingsHeightInt W ≤ log B, and for every k ≥ 1, tamagawaProduct W ≤ (2k)^(2^k) * B^(12/k).

## Definitions

- `SzpiroConjectureSharp.AbcStatement.tower` — **tower (iterated_power_tower_w719260)**: Iterated exponential tower: tower 0 x = x and tower (h+1) x = 2^(tower h x); internal twin w351061.w719260.
- `SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant` — **integerConstant (helper_fn_n)**: integerConstant n = tower 3 (12n+90); internal twin w439130.w363232.w704592.
- `SzpiroConjectureSharp.Corollaries.sizeRoot` — **sizeRoot (height_bound_expression_w707298)**: sizeRoot ε K N = 6 * (K * (36N)^(1+ε))^(1/(2*(1-5ε))), the explicit bound B; internal twin w387988.w707298.
- `SzpiroConjectureSharp.Corollaries.ConductorCount.conductor` — **conductor (global_conductor)**: Conductor of E/ℚ as the finite product over primes p of p^(conductorExponent (E.baseChange ℚ_[p])); internal twin w387988.w007212.v579723.
- `SzpiroConjectureSharp.Corollaries.IsGloballyMinimal` — **IsGloballyMinimal (minimal_discriminant)**: W/ℤ has minimal |Δ| among all ℤ-models rationally isomorphic to it; internal twin w387988.w588313.
- `SzpiroConjectureSharp.Corollaries.faltingsHeightInt` — **faltingsHeightInt (integral_height_integer_curve)**: Faltings height via -(1/2) * log of the complex curve-area integral; internal twin w387988.w217776.
- `SzpiroConjectureSharp.Corollaries.tamagawaProduct` — **tamagawaProduct**: Product over primes of the local indices of the nonsingular points; the outline identifies it with w387988.w283458, which the glossary names conductor_product — see remaining gaps.
- `w387988.w146202` — **conductor_divisibility_w146202**: For every globally minimal W/ℤ with Δ ≠ 0, the conductor is positive and the curve radical bound divides it.
- `w387988.w093067` — **conductor_bounds**: For every globally minimal W/ℤ with Δ ≠ 0, each local conductor exponent is between 1 and the p-adic valuation of Δ, and the global conductor is bounded by the number of divisors of |Δ|.
- `w351061.w856042` — **radical_w856042**: radical m = ∏ p ∈ m.primeFactors, p, the radical (squarefree kernel) of m.
- `w351061.w481361` — **abc_inequality**: For all positive coprime a,b with a+b=c, (c:ℝ) ≤ K * (radical (a*b*c))^(1+ε).
- `w351061.w773498` — **forall_n_w481361_condition**: For every n, the explicit constant K = tower 3 (12n+90) satisfies the abc inequality at ε = 1/(n+1).
- `w387988.w906181` — **height_bound_conjecture_w906181**: For all 0 < ε < 1/5 and K ≥ 1 satisfying the abc inequality, every globally minimal W/ℤ with Δ ≠ 0 and every N = conductor(W.baseChange ℚ) obeys the three conclusions with B = sizeRoot ε K N.
- `w387988.w335321` — **conjecture_a_implies_height_bound**: Conjecture A: conductor divisibility and conductor bounds together imply the conjectural height bound for elliptic curves.
- `w387988.w445573` — **curve_radical_bound**: A natural number computed as the discriminant radical bound from W.c₄ and W.Δ; used as a positive divisor of the conductor.
- `SzpiroConjectureSharp.OverRationals` — **OverRationals**: The rational-curve half of the statement: coefficient bound, Faltings-height bound, and tamagawa-product bound in terms of sizeRoot.
- `SzpiroConjectureSharp.OverField` — **OverField**: The number-field half: the explicit constant C d m bounds logMinDisc, absoluteLogHeight (jInv), and naiveCurveHeight.
- `SzpiroConjectureSharp.Statement` — **Statement**: The public theorem: OverField ∧ OverRationals.

## Lemma ladder

- `w345333.w280367` — tower = w351061.w719260 (iterated_power_tower_w719260) by rfl; anchor szpiro_sharp_abc_tower_eq_reference. _(Anchor identifying the public tower with its internal twin.)_
- `w345333.w382389` — integerConstant = w439130.w363232.w704592 (helper_fn_n), by funext, unfolding, and rewriting with w345333.w280367; anchor integer_constant_eq. _(Anchor for the explicit constant.)_
- `w345333.w168392` — sizeRoot = w387988.w707298 (height_bound_expression_w707298) by rfl; anchor size_root_eq. _(Anchor for the bound B.)_
- `w345333.w049004` — IsGloballyMinimal = w387988.w588313 (minimal_discriminant) by rfl; anchor is_globally_minimal_eq. _(Anchor for the minimality hypothesis.)_
- `w345333.w199515` — faltingsHeightInt = w387988.w217776 (integral_height_integer_curve) by rfl; anchor szpiro_sharp_faltings_height_int_corollary_value. _(Anchor for the Faltings height.)_
- `w345333.w292032` — tamagawaProduct = w387988.w283458 by rfl; anchor tamagawa_product_eq (glossary names w283458 conductor_product — see gaps). _(Anchor for the tamagawa product.)_
- `w345333.w716796` — conductor = w387988.w007212.v579723 (global_conductor), via funext and rewriting with w345333.w268921; anchor conductor_eq. _(Anchor for the conductor.)_
- `w345333.w268921` — conductorExponent = w387988.w007212.w171622 (local_conductor_exponent_w171622), via funext and rewriting with w345333.w333539; anchor conductor_exponent_eq. _(Intermediate anchor for conductorExponent.)_
- `w345333.w333539` — oggValues = w387988.w007212.w125112 (conductor_candidate_set), by matching the eight Kodaira constructors case by case; anchor conductor_count_ogg_values_eq. _(Deepest anchor, identifying the Ogg-value set.)_
- `w345333.w118672` — OverRationals = (type_of% w439130.v850939.v215566.w066376), proved by unfolding OverRationals and rewriting with the six anchors above; anchor over_rationals_type. _(Bridge: reduces the public OverRationals proposition to the internal theorem w066376.)_
- `w439130.v850939.v215566.w066376` — weierstrass_curve_height_bound_w066376: for W/ℤ with Δ ≠ 0, globally minimal, and B = sizeRoot (1/(n+6)) (integerConstant (n+5)) (conductor (W.baseChange ℚ)), the three conclusions hold; proof: subst hB, then apply w322033 and bound_1_over_n_plus_1 (n+5), discharging positivity and 1 ≤ 2^tower 2 (12(n+5)+90). _(The substantive internal theorem for OverRationals.)_
- `w439130.w363232.w169102` — bound_1_over_n_plus_1: abc_inequality (1/(n+1)) (helper_fn_n n) for all n; proof w398142 n. _(Supplies the hypothesis on the constant needed by w066376.)_
- `w439130.w398142` — forall_n_abc_inequality_holds: ∀ n, forall_n_w481361_condition n, i.e. ∀ n, abc_inequality (1/(n+1)) (tower 3 (12n+90)); proof w873140.v942309.1. _(Proves the constant property for all n.)_
- `w439130.w873140.v942309` — abc_inequality_and_log_bound_conjunction: conjoins a universal abc-inequality condition at rational parameters with a coprime logarithmic inequality bound; its first component .1 gives the abc part. _(Source of the constant-property proof.)_
- `w439130.v850939.v215566.w322033` — height_bound_conjecture_w322033 = height_bound_from_conductor_divisibility (w190578) applied to conductor_divisibility_w137817 and global_conductor_bounded_by_discriminant_valuation (w174176). _(Master theorem assembled from the two inputs via the combinator w190578.)_
- `w387988.w190578` — height_bound_from_conductor_divisibility: conductor_divisibility_w146202 → conductor_bounds → height_bound_conjecture_w906181, proved by w689739. _(Combinator turning the two inputs into the parameterized master bound.)_
- `w387988.w689739` — conjecture_a_holds: proves conjecture_a_implies_height_bound (w335321); its body introduces hT : conductor_divisibility_w146202, hD : conductor_bounds, then ε K with 0 < ε < 1/5, K ≥ 1, abc_inequality ε K, W, hΔ, minimality, and N = conductor, and proves the three conclusions. _(Main analytic assembly: uses hT to compare N with curve_radical_bound W, monotonicity of sizeRoot, and hD to bound tamagawaProduct by the divisor count.)_
- `w387988.w137817` — conductor_divisibility_w137817 : conductor_divisibility_w146202, from (conductor_theorem_m93117_export (w385480) reduction_count_bounds_w774172).1. _(First input to the master combinator.)_
- `w387988.w174176` — global_conductor_bounded_by_discriminant_valuation : conductor_bounds, from main_p_adic_theorem_result (w740392) applied to tate_algorithm_minimality, valuation_bound_for_non_special_kappa_w975168, conductor_exponent_invariance_under_variable_change, conductor_exponent_bounded_by_kappa, conductor_exponent_bounded_by_special_index. _(Second input to the master combinator.)_
- `w345333.w765667` — szpiro_conjecture_holds_over_rationals_w765667_228251 : OverRationals := over_rationals_type.mpr weierstrass_curve_height_bound_w066376. _(Top-level proof of the OverRationals half of Statement.)_

## Proof outline

The public goal `SzpiroConjectureSharp.Statement` is `OverField ∧ OverRationals`. The supplied spine proves only the `OverRationals` half; the `OverField` half is still missing from the material shown.

1. Definitional anchors. The public definitions are identified with their opaque internal twins by `rfl` or by small unfolding proofs: `w345333.w280367` (szpiro_sharp_abc_tower_eq_reference) for `tower`, `w345333.w382389` (integer_constant_eq) for `integerConstant`, `w345333.w168392` (size_root_eq) for `sizeRoot`, `w345333.w049004` (is_globally_minimal_eq) for `IsGloballyMinimal`, `w345333.w199515` for `faltingsHeightInt`, `w345333.w292032` (tamagawa_product_eq) for `tamagawaProduct`, and `w345333.w716796` (conductor_eq) for `conductor`. The conductor anchor is built upward from `w345333.w333539` (conductor_count_ogg_values_eq, identifying `oggValues` with conductor_candidate_set), `w345333.w268921` (conductor_exponent_eq, identifying `conductorExponent` with local_conductor_exponent_w171622), and `w345333.w716796`.

2. Bridge to the internal theorem. `w345333.w118672` (over_rationals_type) unfolds `SzpiroConjectureSharp.OverRationals` and rewrites with the anchors to show that `OverRationals` is equivalent to the internal theorem `w439130.v850939.v215566.w066376` (weierstrass_curve_height_bound_w066376). Thus proving `OverRationals` reduces to proving `w066376`.

3. The internal rational theorem. `w066376` states exactly the three conclusions for a globally minimal W/ℤ with Δ ≠ 0 and B = `w707298 (1/(n+6)) (w704592 (n+5)) (v579723 (W.baseChange ℚ))`. Its proof substitutes `hB`, then applies the master theorem `w322033 : height_bound_conjecture_w322033` together with the constant hypothesis `bound_1_over_n_plus_1 (n+5) : abc_inequality (1/(n+6)) (helper_fn_n (n+5))`. The side conditions are `0 < 1/(n+6)` and `1 ≤ 2 ^ w719260 2 (12(n+5)+90)`.

4. The constant property. `bound_1_over_n_plus_1` is `w398142 n`, where `w398142 : forall_n_abc_inequality_holds`. The latter unfolds to `∀ n, forall_n_w481361_condition n`, i.e. `∀ n, abc_inequality (1/(n+1)) (tower 3 (12n+90))`. Here `abc_inequality ε K` is the ABC inequality: for all positive coprime a,b with a+b=c, `(c:ℝ) ≤ K * (radical_w856042 (a*b*c))^(1+ε)`, and `radical_w856042 m` is the radical of m. The proof of `w398142` is `w873140.v942309.1`, where `w873140.v942309` (abc_inequality_and_log_bound_conjunction) conjoins the universal abc-inequality condition with a coprime logarithmic inequality bound.

5. Assembly of the master theorem. `w322033` is `w190578 w137817 w174176`. The combinator `w190578 : height_bound_from_conductor_divisibility` has type `conductor_divisibility_w146202 → conductor_bounds → height_bound_conjecture_w906181` and is proved by `w689739`. The first input `w137817 : conductor_divisibility_w137817` comes from `(conductor_theorem_m93117_export reduction_count_bounds_w774172).1`; the second input `w174176 : global_conductor_bounded_by_discriminant_valuation` comes from `main_p_adic_theorem_result` applied to `tate_algorithm_minimality`, `valuation_bound_for_non_special_kappa_w975168`, `conductor_exponent_invariance_under_variable_change`, `conductor_exponent_bounded_by_kappa`, and `conductor_exponent_bounded_by_special_index`.

6. What `w689739` (conjecture_a_holds) does. Its body introduces `hT : conductor_divisibility_w146202`, `hD : conductor_bounds`, then ε, K, the inequalities `0 < ε < 1/5` and `1 ≤ K`, the hypothesis `abc_inequality ε K`, the curve W, `hΔ : W.Δ ≠ 0`, minimality, and `N = v579723 (W.baseChange ℚ)`. From `hT` it obtains `1 ≤ curve_radical_bound W` and `curve_radical_bound W ∣ N`. It then uses monotonicity of `w707298` in the conductor argument (`w707298_monotone_in_a`) to replace `N` by `curve_radical_bound W`, proving the coefficient bound via `implies_w716492_from_w481361` and the Faltings-height bound via `szpiro_explicit_bound_thm` (with `w707298_log_formula`, `w707298_twelve_power_formula`, and `w707298_positive` as auxiliary facts). For the tamagawa-product bound, `hD` gives `w283458 W ≤ W.Δ.natAbs.divisors.card`, and the divisor-count estimate `divisor_count_polynomial_bound_w564066` converts this into `(2*k)^(2^k) * (W.Δ.natAbs)^(1/k)`, which is then bounded by `(2*k)^(2^k) * N^(12/k)` using the coefficient bound.

7. Conclusion. `w345333.w765667 : OverRationals := w345333.w118672.mpr w066376` completes the rational half. The full `Statement` would then be `⟨OverField proof, w345333.w765667⟩`, but the `OverField` proof is not present in the supplied spine.

**Confidence:** medium

## Remaining gaps

- No proof of `OverField` or of the full conjunction `SzpiroConjectureSharp.Statement` appears in the supplied spine; only `OverRationals` is proved by `w345333.w765667`.
- The anchor `w345333.w292032` (tamagawa_product_eq) identifies `tamagawaProduct` with `w387988.w283458`, but the glossary names `w387988.w283458` `conductor_product` (the product of conductor exponents), which conflicts with the tamagawa-product reading; the identification needs verification.
- The exact statement of `w387988.w335321` (conjecture_a_implies_height_bound) is only described in the glossary as 'Conjecture A'; its precise curried form is inferred from the body of `w387988.w689739` rather than read off.
- The proof term `w873140.v942309.1` for the constant property is only described as the first component of `abc_inequality_and_log_bound_conjunction`; the actual verification that `tower 3 (12n+90)` satisfies the abc hypothesis at `ε = 1/(n+1)` remains opaque.
- The internal analytic helpers `w980737` (w707298_monotone_in_a), `w636706` (implies_w716492_from_w481361), `w022911` (szpiro_explicit_bound_thm), `w564066` (divisor_count_polynomial_bound_w564066), `w466370`, `w467298`, and `w055908` are now named but their exact statements are only paraphrased in the glossary; fully verifying the analytic estimates requires their precise forms.
- The opaque condition `w716492` appearing in `implies_w716492_from_w481361` is not expanded in the supplied material.