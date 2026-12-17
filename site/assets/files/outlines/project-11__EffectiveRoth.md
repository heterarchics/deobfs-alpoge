# project-11 — EffectiveRoth (refined)


## Statement (plain)

Let rothExplicitThreshold(e,n) = 2^(2^64 * (n+1)^6 * (Nat.log 2 (e*(n+1)) + 2)^5) (the external `liouville_bound_exponent`). The theorem `effective_roth_statement_holds : EffectiveRoth.Statement` says: for every n : ℕ, every f : Polynomial ℤ with 2 ≤ f.natDegree whose image in Polynomial ℚ is irreducible, every real root α of f, and all integers x,y with 0 < y, if rothExplicitThreshold(f.natDegree,n) * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log y, then (y : ℝ)^(-2 - 1/((n : ℝ)+1)) < |α - x/y|. This is an explicit effective Roth approximation bound.

## Definitions

- `EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold` — **rothExplicitThreshold**: The public explicit threshold 2^(2^64 * (n+1)^6 * (Nat.log 2 (e*(n+1)) + 2)^5); by `roth_threshold_matches_external` it is definitionally the external `liouville_bound_exponent`.
- `EffectiveRoth.Statement` — **Statement**: The public proposition; by `statement_unfolds_to_external_w118672_236843` it is definitionally the type of the external `liouville_irrationality_measure`.
- `w439130.v447140.w006371` — **effective_roth_bound**: For every degree d ≥ 2 and parameter t, a constant C(d,t) giving the Roth-type bound with ε = 1/(t+1); concretely ∀ d t, 2 ≤ d → diophantine_approximation_bound_w901609 d (1/(t+1)) (C d t).
- `w439130.v447140.w901609` — **diophantine_approximation_bound_w901609**: For every degree-d irreducible integer polynomial, every real root α, and integers x,y with C·log(height) ≤ log y, we have y^(-2-ε) < |α - x/y|.
- `w439130.v447140.w591814` — **aux_param_d_t**: aux_param_d_t d t = 12 * (Nat.log 2 d + 1) * (t+1)^2 + 2, the polynomial-degree parameter fed to the general bounds.
- `w439130.v447140.w149115` — **aux_param_t**: aux_param_t t = 12*t + 11, a linear auxiliary parameter in t.
- `w439130.v447140.w246411` — **aux_bound_C**: aux_bound_C C d t = (d+4) * (C (aux_param_d_t d t) d (aux_param_t t) + 8*(d+2)*(t+1)), the bound produced by the transfer theorem `main_result_16800`.
- `w439130.v447140.w110591` — **admissible_with_bound**: admissible_with_bound adm C: for all n,d,t with 2≤n, 3≤d, every κ admitted with 1/(t+1) ≤ d-κ, and every F with homogeneous_squarefree d F, the height inequality condition height_inequality_condition d κ (1/(t+1)) (C n d t) F holds.
- `w439130.v447140.w433496` — **height_condition_kappa_alt**: Admissibility condition on κ and degree d: κ ≥ 2 and d·(4(κ-1))^n ≤ κ^(2n).
- `w403962.w926509.w799813` — **admissible_bound_existence**: For n≥2, d≥3 and admissible κ, supplies naturals K,h,e,t₀ satisfying parameter_constraints_w053542 and main_property_w428036 at k(n,d,t) and κ + 1/(t+1).
- `w439130.v447140.w155979` — **log_bound_from_main_w155979**: Under the parameter constraints and the main property, the log-bound property log_bound_property_w459539 holds for all polynomials F of degree d with nonzero constant term.
- `w439130.v447140.w231272` — **bound_propagation_w231272**: If the log-bound property holds with constant C, then a related bound property holds with the modified constant aux_c_d C d.
- `w439130.v447140.w283155` — **aux_j0qk**: aux_j0qk J₀ Q k = (J₀ + Q + 1) * (k+1)^2.
- `w439130.v447140.w836684` — **aux_c_d**: aux_c_d C d = (C+1) * (d+2)^2, the degree padding.
- `w403962.w926509.w002529` — **compute_index_n_d_t**: compute_index_n_d_t n d t = 6 * total_bound_w885794 n d t + aux_32ndt n d t + 8*(d+2); `bounds_on_opaque_function_w002529` bounds it below by n and by 4*(d+2).
- `w439130.w873140.w885794` — **total_bound_w885794**: total_bound_w885794 n d t = bound_exponent(2(n-1), aux_32ndt n d t) + w356611(n,d,t) + 4n; `bound_exponent` and `w356611` remain opaque.
- `w439130.v447140.w886195` — **aux_32ndt**: aux_32ndt n d t = 32 * n * d^2 * (t+1).
- `w439130.w873140.w257939` — **exponential_growth_bound_w257939**: exponential_growth_bound_w257939 n m = ((100*m^3)^200 * 3^(100*n^2))^(exponent_bound_function_definition n * 530).
- `w439130.w873140.w761092` — **lifted_function_w761092**: lifted_function_w761092 L n k d t lifts the binary function L through a composite argument map; in the proof J₀ = Q = lifted_function_w761092 exponential_growth_bound_w257939 3 2, bounded by `ramsey_type_upper_bound`.
- `w439130.v447140.v804937` — **polynomial_l1_norm_v804937**: polynomial_l1_norm_v804937 f = ∑ i ∈ f.support, |(f.coeff i : ℝ)|, the L1 norm of an integer polynomial; identified with the cast of the ℤ coefficient sum.
- `w439130.v447140.w123670` — **height_inequality_condition**: For coprime integer pairs where F doesn't vanish, a logarithmic inequality involving d, κ, β, and C.
- `w439130.v447140.w000119` — **homogeneous_squarefree**: F is a homogeneous polynomial of degree d whose rational image is squarefree.
- `w439130.v447140.w459539` — **log_bound_property_w459539**: For coprime positive integers x,y with x ≤ (d+2)y and y ≤ (d+2)x, if C*(1+log‖F‖) ≤ log(min x y), then (d-κ)*log(min x y) < log|F(x,y)|.
- `w439130.v447140.w053542` — **parameter_constraints_w053542**: Conjunction of arithmetic constraints on parameters n, d, k, K, h, e, t₀, κ.
- `w439130.v447140.w428036` — **main_property_w428036**: For all bivariate integer polynomials F of degree d with nonzero constant term, there exists a nonzero integer D with bounded valuation such that a nonvanishing condition holds.
- `w439130.v285448` — **polynomial_smoothness**: Given polynomial data with degree/valuation bounds and coprimality conditions, there exists a prime p > k such that a nullspace filter condition holds.
- `w439130.v447140.w829334` — **final_conjecture**: For all bound functions C satisfying a certain predicate, a composed bound function also satisfies a target property; `main_result_16800` proves it.
- `w439130.w564828.w877623` — **multisorted_complexity_property**: A property of a 5-ary predicate C and function F over finite types; `multisorted_complexity_relation` links it to exponential growth bounds.

## Lemma ladder

- `w310549.w765667` — effective_roth_statement_holds : EffectiveRoth.Statement _(Final theorem; body is exactly @liouville_irrationality_measure.)_
- `w310549.w118672` — EffectiveRoth.Statement = (type_of% @liouville_irrationality_measure) _(rfl anchor for the statement (`statement_unfolds_to_external_w118672_236843`).)_
- `w310549.w685450` — @rothExplicitThreshold = @liouville_bound_exponent _(rfl anchor for the threshold (`roth_threshold_matches_external`).)_
- `w403962.w926509.w958262` — liouville_irrationality_measure: the explicit Roth inequality for liouville_bound_exponent. _(Public theorem; body is explicit_upper_bound_exists _ n hf f rfl hirr α hα x y hy hC.)_
- `w403962.w926509.w978737` — effective_roth_bound (fun d t => 2^(2^64 * (t+1)^6 * (Nat.log 2 (d*(t+1)) + 2)^5)) _(Proves the explicit-bound property by refining main_result_16800 with the glue data from admissible_bound_via_main_diophantine and converting hC.)_
- `w403962.w926509.w730895` — final_conjecture; from the body, a transfer statement: from admissible_with_bound adm C it proves diophantine_approximation_bound_w901609 d (1/(t+1)) (aux_bound_C C d t). _(Applies liouville_type_lower_bound with C := (C (aux_param_d_t d t) d (aux_param_t t) : ℝ), discharging its hypothesis via admissible_filtration_liouville_bound (adm := height_condition_kappa_alt) hC (admissibility_of_filtration ...).)_
- `w403962.w926509.w958552` — liouville_type_lower_bound: from 0 ≤ C and a d≥3 denominator inequality with bound C, prove diophantine_approximation_bound_w901609 d (1/(t+1)) ((d+4)*(C + 8*(d+2)*(t+1))). _(General transfer from the denominator form to the target predicate; handles d=2 separately and uses exists_coprime_representative to pass to y' ≤ y.)_
- `w403962.w926509.w546622` — admissible_filtration_liouville_bound: for 3 ≤ d, from admissible_with_bound adm C, admissible_with_bound (aux_param_d_t d t) d (2 + 11/(12*(t+1))), and the bound (C (aux_param_d_t d t) d (aux_param_t t) : ℝ)*(1+log(polynomial_l1_norm_v804937 f)) ≤ log y, prove the denominator inequality with exponent 2 + 11/(12*(t+1)). _(Supplies the d≥3 hypothesis required by liouville_type_lower_bound.)_
- `w403962.w926509.w015259` — admissibility_of_filtration: height_condition_kappa_alt (aux_param_d_t d t) d (2 + 5/(6*(t+1))) for 1 ≤ d. _(Provides the admissibility hK used by admissible_filtration_liouville_bound.)_
- `w403962.w926509.w160844` — admissible_bound_via_main_diophantine: from pointwise polynomial_smoothness, admissible_bound_existence compute_index_n_d_t, log_bound_from_main_w155979 and bound_propagation_w231272, prove admissible_with_bound adm (fun n d t => aux_c_d (aux_j0qk (J₀ n (compute_index_n_d_t n d t)) (Q n (compute_index_n_d_t n d t)) (compute_index_n_d_t n d t)) d). _(Glue theorem producing the admissible bound family C used by main_result_16800.)_
- `w439130.w873140.w794403` — multisorted_complexity_relation: multisorted_complexity_property polynomial_smoothness (lifted_function_w761092 exponential_growth_bound_w257939). _(Pointwise admissibility instance for the specific bound family.)_
- `w403962.w926509.w295436` — bounds_on_opaque_function_w002529: n ≤ compute_index_n_d_t n d t ∧ 3 ≤ compute_index_n_d_t n d t ∧ 4*(d+2) ≤ compute_index_n_d_t n d t. _(Bounds on compute_index_n_d_t used to instantiate the pointwise admissibility hypothesis.)_
- `w403962.w926509.w369220` — opaque_theorem_799813: admissible_bound_existence compute_index_n_d_t height_condition_kappa_alt. _(hP hypothesis for admissible_bound_via_main_diophantine.)_
- `w403962.w926509.w294477` — restatement_of_w155979: log_bound_from_main_w155979. _(hL hypothesis for admissible_bound_via_main_diophantine.)_
- `w403962.w926509.w952621` — bound_propagation_instance: bound_propagation_w231272. _(hS hypothesis for admissible_bound_via_main_diophantine.)_
- `w403962.w926509.w431419` — partition_function_upper_bound_w431419: compute_index_n_d_t n d (aux_param_t t) ≤ 2^(45*(P*n)) under 3≤P, 26≤n, n≤2^(5P), d≤2^P, d*(t+1)≤2^P. _(First side goal of explicit_upper_bound_exists, applied with n := aux_param_d_t d t.)_
- `w403962.w926509.w641949` — ramsey_type_upper_bound: lifted_function_w761092 exponential_growth_bound_w257939 3 2 n k ≤ 2^(2^51 * (P^2*n^2*n)) under the same hypotheses plus k ≤ 2^(45*(P*n)). _(Converts the partition bound into the explicit double-exponential threshold bound.)_
- `w439130.v447140.v804937` — polynomial_l1_norm_v804937 f = ((∑ i ∈ f.support, |f.coeff i| : ℤ) : ℝ). _(Second side goal of explicit_upper_bound_exists; gives 0 ≤ 1 + Real.log(height).)_

## Proof outline

The public theorem is `effective_roth_statement_holds : EffectiveRoth.Statement`, whose body is just `@liouville_irrationality_measure`. The anchors `statement_unfolds_to_external_w118672_236843` and `roth_threshold_matches_external` identify `EffectiveRoth.Statement` with the type of `liouville_irrationality_measure` and `rothExplicitThreshold` with `liouville_bound_exponent`; hence the public wrapper carries no mathematical content.

1. **Public theorem.** `liouville_irrationality_measure` is exactly the desired inequality for `liouville_bound_exponent`. Its proof is the single application `explicit_upper_bound_exists _ n hf f rfl hirr α hα x y hy hC`.

2. **Explicit-bound property.** `explicit_upper_bound_exists` proves `effective_roth_bound (fun d t => 2^(2^64 * (t+1)^6 * (Nat.log 2 (d*(t+1)) + 2)^5))`, where `effective_roth_bound C` means `∀ d t, 2 ≤ d → diophantine_approximation_bound_w901609 d (1/(t+1)) (C d t)`. After introducing `d t hd f h₁ h₂ α h₃ x y hy hC`, it refines `main_result_16800 _ (admissible_bound_via_main_diophantine ...) d t hd f h₁ h₂ α h₃ x y hy (le_trans ... hC)`.

3. **Glue data.** `admissible_bound_via_main_diophantine` is instantiated with `J₀ = Q = lifted_function_w761092 exponential_growth_bound_w257939 3 2`, the pointwise admissibility instance `multisorted_complexity_relation` (using the bounds of `bounds_on_opaque_function_w002529`), and the three hypotheses `opaque_theorem_799813 : admissible_bound_existence compute_index_n_d_t height_condition_kappa_alt`, `restatement_of_w155979 : log_bound_from_main_w155979`, `bound_propagation_instance : bound_propagation_w231272`. Its body destructures `admissible_bound_existence` into `⟨K,h,e,t₀,hG,hN⟩` and finishes with `diophantine_condition_weaken_exponent`, producing `admissible_with_bound adm C` for the bound family `C n d t = aux_c_d (aux_j0qk (J₀ n (compute_index_n_d_t n d t)) (Q n (compute_index_n_d_t n d t)) (compute_index_n_d_t n d t)) d`.

4. **Transfer.** `main_result_16800` proves `final_conjecture` and, from that, takes `admissible_with_bound adm C` to prove the target predicate with bound `aux_bound_C C d t = (d+4)*(C (aux_param_d_t d t) d (aux_param_t t) + 8*(d+2)*(t+1))`. It does this by applying `liouville_type_lower_bound` with real bound `C := (C (aux_param_d_t d t) d (aux_param_t t) : ℝ)`. The hypothesis required by `liouville_type_lower_bound` for `3 ≤ d` is supplied by `admissible_filtration_liouville_bound (adm := height_condition_kappa_alt) hC (admissibility_of_filtration (by omega) t)`, where `admissibility_of_filtration` proves the needed admissibility `height_condition_kappa_alt (aux_param_d_t d t) d (2 + 5/(6*(t+1)))`.

5. **Hypothesis conversion.** The user hypothesis `hC` is about `liouville_bound_exponent d t`, while `main_result_16800` expects the bound `aux_bound_C C d t`. The proof uses `le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) ?_) hC`, so the remaining real inequality is `(aux_bound_C C d t : ℝ) ≤ (liouville_bound_exponent d t : ℝ)` together with `0 ≤ 1 + Real.log(height)`.

6. **First side goal: threshold domination.** Put `P := Nat.log 2 (d*(t+1)) + 2`, so `3 ≤ P` and `d*(t+1) ≤ 2^P`. With `n := aux_param_d_t d t`, the proof shows `26 ≤ n` and `n ≤ 12*P*(t+1)^2`, hence `n ≤ 2^(5*P)` using `nat_le_two_pow_w660243` and the power lemmas `mul_pow_two_le`, `pow_pow_two_le`, `add_le_pow_two_succ`, `succ_le_pow_two_succ_v330263`, `le_pow_two_mono`. Then `partition_function_upper_bound_w431419` gives `compute_index_n_d_t n d (aux_param_t t) ≤ 2^(45*(P*n))`, and `ramsey_type_upper_bound` upgrades this to `lifted_function_w761092 exponential_growth_bound_w257939 3 2 n k ≤ 2^(2^51 * (P^2*n^2*n))`. The arithmetic `P^2*n^2*n ≤ 1728*((t+1)^6*P^5)` and `2^51*1728 ≤ 2^64` yields `(aux_bound_C C d t : ℕ) ≤ 2^(2^64*(t+1)^6*P^5) = liouville_bound_exponent d t`.

7. **Second side goal: nonnegativity.** `polynomial_l1_norm_v804937 f = ((∑ i ∈ f.support, |f.coeff i| : ℤ) : ℝ)` rewrites the height, and `add_nonneg zero_le_one (Real.log_intCast_nonneg _)` gives `0 ≤ 1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)`.

8. **Conclusion.** With the glue data and the converted hypothesis, `main_result_16800`/`liouville_type_lower_bound`/`admissible_filtration_liouville_bound` yield the desired inequality; this is exactly `liouville_irrationality_measure`, hence `EffectiveRoth.Statement`.

**Confidence:** high

## Remaining gaps

- The glossary meaning of explicit_upper_bound_exists (w978737) is vague ('explicit doubly-exponential upper bound'); its precise role as the proof of effective_roth_bound for the concrete threshold is inferred from the application sites.
- Inside liouville_type_lower_bound (w958552), the exact case-split details are not transcribed; the glossary now identifies the ingredients (exists_coprime_representative, liouville_type_inequality, log_product_upper_bound_w187646, log_bound_implies_power_le, liouville_lower_bound) but their exact usage order is open.
- total_bound_w885794 mentions `bound_exponent` and `w356611`, which remain opaque; compute_index_n_d_t's lower bounds are taken from bounds_on_opaque_function_w002529 rather than recomputed.
- The exact statements of multisorted_complexity_property and multisorted_complexity_relation are opaque; multisorted_complexity_relation is used only as the pointwise admissibility instance fed to admissible_bound_via_main_diophantine.
- The precise form of diophantine_approximation_bound_w901609 (w901609) is only known through the glossary summary; the exact quantifier structure and the Mahler-measure factor in liouville_type_lower_bound are not fully transcribed.