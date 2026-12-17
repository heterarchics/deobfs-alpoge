# project-11 — MordellPlaneCurves (refined)


## Statement (plain)

Mordell-type height bound for plane curves over number fields. Let δ ∈ ℕ, K a number field, i : K →+* AlgebraicClosure ℚ (algebraic_closure_Q_w340002_121923) a ring embedding, G ∈ K[X,Y] of total degree ≤ δ, and η ∈ ℝ. Assume (i) the image of G under i is a 'good polynomial' (good_polynomial_w650212): irreducible, with a field extension Ω of ℚ̄ and x,y ∈ Ω with x transcendental over ℚ̄, ℚ̄⟮x,y⟯ = ⊤, G(x,y) = 0, and the curve satisfies the rank condition rank_condition_g with genus g ≥ 2; and (ii) every coefficient of G has absolute logarithmic height ≤ η. Then for any x,y ∈ K with G(x,y) = 0, max(absoluteLogHeight x, absoluteLogHeight y) ≤ (15·δ·d)^(2·10^9·d)·(1 + η + log|disc K|) + (15·δ·d)^(4·10^16·d), where d = [K:ℚ] and absoluteLogHeight(z) = normalized_log_height_ht_91226 z / finrank ℚ K.

## Definitions

- `MordellPlaneCurves.AbcStatement.absoluteLogHeight` — **absoluteLogHeight**: Normalized absolute logarithmic height: logHeight₁ x / finrank ℚ F; twin of w351061.ht = normalized_log_height_ht_91226.
- `MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers` — **AlgebraicNumbers**: AlgebraicClosure ℚ; twin of w217432.w340002 = algebraic_closure_Q_w340002_121923.
- `MordellPlaneCurves.Arithmetic.PlaneModel.Place` — **Place**: Surjective valuations Ω → ℤᵐ⁰ trivial on all nonzero algebraic numbers; twin of w439130.w845435.w877358 = surjective_trivial_valuations.
- `MordellPlaneCurves.Arithmetic.PlaneModel.Genus` — **Genus**: Riemann–Roch genus: ∃ N such that for every ℤ-divisor D on places of degree ≥ N, dim_ℚ̄ L(D) + g = deg D + 1; twin of w439130.w845435.w541206 = rank_condition_g.
- `MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight` — **HasLargeHeight**: G irreducible and admits a transcendental point (x,y) generating Ω with G(x,y)=0 and curve genus ≥ 2; twin of w439130.w845435.w650212 = good_polynomial_w650212.
- `MordellPlaneCurves.Statement` — **Statement**: Public goal, definitionally ExplicitBounds.CurveHeights.mordell_height_max_le; proved by mordell_statement_proved (w363960.w765667).
- `w439130.w180618.w209440` — **height_bound_bivariate_coefficient**: Master estimate type: ∀ d δ K i G H, finrank ℚ K = d → totalDegree G ≤ δ → HasLargeHeight (map i G) → (∀ m, ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → ∀ j, ht (P j) ≤ (15δd)^(2·10^9·d)·(1+H+log|disc K|) + (15δd)^(4·10^16·d).
- `w403962.w578840.w632277` — **reduction_to_univariate**: For a bivariate polynomial G over K with bounded degree and height, there exists a univariate polynomial G' and parameters α, β, λ with controlled heights such that solutions of G reduce to solutions of G'.
- `w439130.w180618.v406768` — **diophantine_approximation_bound_v406768**: For all a, N, d, a Diophantine approximation bound holds with explicit exponential thresholds.
- `w357961.w080701.w098372` — **equiv_structure**: Structure encoding an equivariant morphism between two objects W and M, with a map F, group-action compatibility, and an isomorphism condition.

## Lemma ladder

- `w363960.w685450` — mordell_definitions_match_reference: the five public definitions (absoluteLogHeight, AlgebraicNumbers, Place, Genus, HasLargeHeight) are definitionally equal to their reference counterparts. _(Anchor/identification layer.)_
- `w363960.w118672` — mordell_statement_type_match: MordellPlaneCurves.Statement is definitionally equal to the type of the reference theorem height_bound_bivariate_root_w921537. _(Unfolds the public statement into the type of the proved theorem.)_
- `w363960.w765667` — mordell_statement_proved: MordellPlaneCurves.Statement holds. _(Final theorem: @w403962.w180618.w921537.)_
- `w403962.w180618.w921537` — height_bound_bivariate_root_w921537: if a bivariate polynomial over a number field vanishes at (x,y), then max(height(x),height(y)) is bounded by an explicit expression in degree, rank, and discriminant. _(Top-level mathematical content; proved by instantiating the master bound and combining the two coordinate bounds with max_le.)_
- `w439130.w180618.w209440` — height_bound_bivariate_coefficient: the master height bound for roots of bivariate polynomials with bounded coefficients (full statement above). _(The deep engine type; instantiated at P = ![x,y] to give the two coordinate bounds.)_
- `w439130.w577750.w415927` — polynomial_factorization_height_bound: for a bivariate polynomial G with bounded height, there exists a factorization with bounded-degree factors and controlled heights on solutions (statement w632277 = reduction_to_univariate). _(Decomposition step feeding the master estimate: produces auxiliary curve G' and data α, β, lam with hD, hS, w167635.)_
- `w403962.w180618.w238596` — modified_gamma_diophantine_bound: the modified gamma function (β_b times product of differences) satisfies the Diophantine approximation bound with explicit exponential thresholds (statement v406768 = diophantine_approximation_bound_v406768). _(Core height estimate at parameter 28·δ^9; uses degree_bound_properties_m58480, main_result_m28875, divisibility_bound_under_size_hypotheses, bound_transfer_to_target_predicate, the structure equiv_structure (with F_succ_smul_relation), and opaque_bound_at_least_one.)_
- `w439130.w577750.w564298` — log_abs_discriminant_nonneg_w564298: 0 ≤ Real.log |(discr F : ℝ)|. _(Nonnegativity of the log-discriminant term, absorbed in the final inequality.)_

## Proof outline

The reconstruction has three layers.

**Layer 1 (glue).** `MordellPlaneCurves.Statement` is by definition `ExplicitBounds.CurveHeights.mordell_height_max_le`. The anchor `w363960.w685450` (`mordell_definitions_match_reference`) records (by `rfl`) that the five public definitions coincide with the internal opaque ones — now identified as `normalized_log_height_ht_91226`, `algebraic_closure_Q_w340002_121923`, `surjective_trivial_valuations`, `rank_condition_g`, and `good_polynomial_w650212`. Then `w363960.w118672` (`mordell_statement_type_match`) shows `Statement = (type_of% @w403962.w180618.w921537)` by `rfl`, and the final theorem `w363960.w765667` (`mordell_statement_proved`) is just `@w403962.w180618.w921537`.

**Layer 2 (the explicit bound).** `w403962.w180618.w921537` (`height_bound_bivariate_root_w921537`) states the bound for a single point pair. Its proof instantiates the master bound `w439130.w180618.w209440` (`height_bound_bivariate_coefficient`) at `d := finrank ℚ K`, `H := η`, `P := ![x, y]`, passing `rfl` for the degree-matching hypothesis, obtaining a two-component bound `both`, and concludes with `max_le (both 0) (both 1)`.

**Layer 3 (the master estimate).** `height_bound_bivariate_coefficient` asserts: for all `d δ K i G H` with `finrank ℚ K = d`, `totalDegree G ≤ δ`, `HasLargeHeight (map i G)` (i.e. `good_polynomial_w650212`), and all coefficient heights `≤ H`, every coordinate of every zero `P` of `G` satisfies the stated bound. Its proof first applies `polynomial_factorization_height_bound` (`w415927`, statement `reduction_to_univariate` = w632277) to decompose the curve data into an auxiliary univariate curve `G'` with `α, β, lam` and hypotheses `hD, hS, w167635`. It then invokes the core estimate `modified_gamma_diophantine_bound` (`w238596`, statement `diophantine_approximation_bound_v406768` = v406768) at `28 * δ^9` to get `hT`, and `log_abs_discriminant_nonneg_w564298` for `0 ≤ log|disc K|`. A long chain of elementary inequalities (`hδ : 2 ≤ δ`, `hdR : 1 ≤ d`, `hX : 2 ≤ 15δd`, power comparisons `hc`, `hc'`, size bound `hsize : 15·(28δ^9)·N·d ≤ (15δd)^10`, exponent arithmetic `he`, `hf`) packages everything into the two target exponents `2·10^9·d` and `4·10^16·d` via generalized variables and `pow_le_pow_left₀`/`pow_le_pow_right₀`. Finally it case-splits on `w167635 P hP j`: the first branch chains `h` with the power comparisons and `le_add_of_nonneg_right`; the second branch (witnesses `s, t` with `hst`) is discharged by a `transfer` lemma fed with `hX`, nonnegativity facts, `hY`, `hB`, `he`, `hf`, `hS`, `(hT s t hst)`, and `h`.

Thus the public theorem follows from `mordell_statement_proved := @height_bound_bivariate_root_w921537`, whose proof is the master bound evaluated at `![x, y]` plus `max_le`.

**Confidence:** medium

## Remaining gaps

- The case-split object w167635 and the `transfer` lemma used in the second branch of the master estimate are still opaque/unidentified by full name.
- Name-prefix mismatch: the glossary lists w415927 as w439130.w577750.w415927 (polynomial_factorization_height_bound) and w564298 as w439130.w577750.w564298 (log_abs_discriminant_nonneg_w564298), while the previous outline referenced w403962.w180618.w415927 / w403962.w180618.w564298; the claims match but the exact full names need verification.
- Role conflict for w403962.w180618.w284285: the previous outline treated it as the master height theorem, but the glossary names it filtration_pair_element_construction (a ZMod-scalar element construction with support invariance), which does not match the height-bound role; its actual use in the proof of height_bound_bivariate_root_w921537 is open.
- The exact meaning of `type_of%` in mordell_statement_type_match (w363960.w118672) is taken on faith from the given source.
- The bodies of base_case_theorem_holds (w148654), main_existence_theorem_w549000 (w549000), and main_approximation_property_holds_w495891 (w495891) are only known at the glossary level; how they compose inside the proof of w415927 is not fully expanded.