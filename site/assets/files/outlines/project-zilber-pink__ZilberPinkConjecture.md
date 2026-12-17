# project-zilber-pink — ZilberPinkConjecture (refined)


## Statement (plain)

The public theorem `ZilberPinkConjecture.Statement` (proved by `zilber_pink_proved`, `w078528.w765667`) is the conjunction of four assertions: (1) the pure Zilber–Pink conjecture `PureShimura.ZilberPink`, equivalent to `main_theorem_statement_w789668` (`w581521.w789668`); (2) the mixed Zilber–Pink conjecture `MixedShimura.ZilberPink`, equivalent to `main_theorem_statement_w789668_357846` (`w175273.w789668`); (3) the pure effective bound `PureShimuraBounds.EffectiveBound`, equivalent to `uniform_bound_implies_growth` (`w399838.w237394`); (4) the mixed effective bound `MixedShimuraBounds.EffectiveBound`, equivalent to `ackermann_bound_exists_w237394` (`w837530.w237394`). The proof reduces all four to the single bundled hypothesis `combined_hypotheses_w632332` (`w386345.w632332`), which is supplied unconditionally by `combined_hypotheses_holds_unconditionally` (`w001137.both`) from the Langlands bundle, and then transports the internal propositions back to the public names via `zilber_pink_iff_conjunction` (`w430746.iff`).

## Definitions

- `ZilberPinkConjecture.Statement` — **Statement**: Top-level conjunction of the four Zilber–Pink statements; the target of `zilber_pink_proved`.
- `w078528.w765667` — **zilber_pink_proved**: Final theorem: the Zilber–Pink conjecture statement holds.
- `w430746.iff` — **zilber_pink_iff_conjunction**: `Statement ↔ (w581521.w789668 ∧ w175273.w789668 ∧ w399838.w237394 ∧ w837530.w237394)`; built by nested `and_congr` from the four component equivalences.
- `w430746.w206022` — **pure_shimura_zilber_pink_iff**: `PureShimura.ZilberPink ↔ w581521.w789668`, via `tuple_to_lie_lattice` (`w430746.w657865`) and `pure_shimura_conjunction_eq` (`w430746.w010256`).
- `w430746.w507337` — **mixed_shimura_zilber_pink_iff**: `MixedShimura.ZilberPink ↔ w175273.w789668`, via `tuple_to_mixed_shimura_datum` (`w430746.w167603`) and `optimal_subvarieties_zilber_pink_holds_eq` (`w430746.w771023`).
- `w430746.w065631` — **pure_shimura_bounds_effective_bound_iff**: `PureShimuraBounds.EffectiveBound ↔ w399838.w237394`, via `tuple_to_lie_lattice` and `pure_shimura_bounds_optimal_bound_eq` (`w430746.w613026`).
- `w430746.w293219` — **mixed_shimura_bounds_effective_bound_iff**: `MixedShimuraBounds.EffectiveBound ↔ w837530.w237394`, via `tuple_to_mixed_shimura_datum` and `mixed_shimura_bounds_optimal_bound_eq` (`w430746.w404899`).
- `w001137.both` — **combined_hypotheses_holds_unconditionally**: The bundled hypothesis `combined_hypotheses_w632332` holds unconditionally; defined as `h_implies_w632332 Langlands_conjectures_bundle_holds`.
- `w001137.w002222` — **h_implies_w632332**: From `Langlands_conjectures_bundle` (`v648205.v724991`) derives `combined_hypotheses_w632332` (`w386345.w632332`).
- `v648205.v879065.w954083` — **Langlands_conjectures_bundle_holds**: The Langlands conjectures bundle holds; obtained as `implies_v724991 generalized_rh_nonvanishing_at_half`.
- `v648205.v724991` — **Langlands_conjectures_bundle**: Conjunction of generalized RH, Dedekind zeta RH, functional equations, Hecke L-function properties, growth bounds, Artin-to-Hecke.
- `w883580.Field.v690086._root_.w883580.w578280` — **generalized_rh_nonvanishing_at_half**: Generalized RH nonvanishing at σ₀ = 1/2; the seed input to the Langlands bundle.
- `w386345.w632332` — **combined_hypotheses_w632332**: Structure bundling Dedekind zeta nonvanishing and the arithmetic Frobenius bound; the master hypothesis.
- `w581521.w789668` — **main_theorem_statement_w789668**: Internal pure Zilber–Pink: structural properties, finite maximal irreducible components, finite critical cover.
- `w175273.w789668` — **main_theorem_statement_w789668_357846**: Internal mixed Zilber–Pink: connected component, theta space, quotient sets, dimensions.
- `w399838.w237394` — **uniform_bound_implies_growth**: Internal pure effective bound: Ackermann(δ+s+1) growth bound for lattices and subgroups.
- `w837530.w237394` — **ackermann_bound_exists_w237394**: Internal mixed effective bound: Ackermann(26, δ+s+1) bound for the bounded fibration property.
- `w175273.w948981.w762344` — **conjunction_of_main_properties_w762344**: From `w435519.w632332` derives a conjunction of eight properties across two namespaces; projections `.1.1`, `.2.1` give the pure and mixed ZP components.
- `w475972.w823203` — **sum_bounded_implies_next_growth_bound**: Pure Zilber–Pink engine: `fun h => trivially_quantified_prop_w197415 ⟨h.w733844, h.ch⟩ ()`.
- `w475972.w197415` — **trivially_quantified_prop_w197415**: Wrapper: from `v790910_structure` derives `trivially_quantified_prop_w112121` (i.e. `w789668` quantified over `Unit`).
- `w943192.w112121` — **trivially_quantified_prop_w112121**: `w789668` universally quantified over `Unit`; definitionally just `w581521.w789668`.
- `w943192.w012600` — **implies_w112121**: From `g, S, e` and `w527224(S)` derives `w112121`; the deep pure engine inside `trivially_quantified_prop_w197415`.
- `w475972.w180109` — **theorem_w943192_w486896**: For `o : v790910_structure`, `w486896` of `w943192` holds.
- `w475972.w664307` — **prop_n_for_all_structures**: For `o` and structure `S`, an opaque property holds under the `v790910` hypothesis.
- `w475972.w555257` — **galois_descent_condition_w555257**: Galois descent dichotomy: for every domain `D`, a logarithmic bound or a nontrivial subspace.
- `w545008.w268323` — **opaque_nonempty_state_machine**: Nonemptiness of an opaque state machine; the source of the special object `S` used by both ZP engines.
- `w475972.w596958` — **opaque_existence_of_property**: From `w435519.w632332` produces `∃ S, bounded_N_property S` (`w581521.v116446`).
- `w475972.w343430` — **opaque_property_from_hypothesis**: Under `w435519.w632332`, a set `S : state_machine` satisfies `bounded_N_property`.
- `w581521.v116446` — **bounded_N_property**: For every `D`, a uniform exponent `c` bounds the witness `N` polynomially in `finrank` and `η`.
- `w175273.w948981.w589551` — **existence_implies_conjunction**: From `∃ S, bounded_N_property S` derives `w789668 ∧ w555635 ∧ w361060 ∧ w833730`; first component is the mixed ZP statement.
- `w175273.w948981.w355004` — **existence_implies_main_unconditional**: Unconditionally, existence of a suitable `S` implies the main property `w175273.w789668`.
- `w175273.w948981.w874698` — **implies_four_properties**: `w435519.w632332 → w789668 ∧ w555635 ∧ w361060 ∧ w833730`; equals `existence_implies_conjunction (opaque_existence_of_property h)`.
- `w175273.w555635` — **def_main_conjecture**: Main conjectural statement with a `Module.finrank` dimension bound.
- `w175273.w361060` — **def_maximal_existence**: Finiteness and existence of maximal elements in a family.
- `w175273.w833730` — **def_density_implication**: Density-to-global vanishing implication.
- `w811610.w341522` — **combined_hypotheses_implies_uniform_bound_growth**: Pure effective bound: `fun h => (top_implies_J_w798481 h).main_result_w366806`.
- `v556251.w811610.w341522` — **uniform_bound_implies_growth_holds**: Alias confirming `uniform_bound_implies_growth` holds.
- `w494587.top` — **top_implies_J_w798481**: `combined_hypotheses_w632332 → combined_six_hypotheses_bundle`; equals `J_w798481_holds ⟨h⟩`.
- `w494587.w640837` — **J_w798481_holds**: Builds `combined_six_hypotheses_bundle` from `universal_constructible_structure_exists (prop_811516_of_042989 o)`; its field `main_result_w366806` is the pure EffectiveBound.
- `w399838.J.w798481` — **combined_six_hypotheses_bundle**: Prop-structure bundling bounded finiteness, divisibility bounds, separation, submodularity, growth, convergence.
- `w228282.v542856.w079754` — **main_result_w366806**: The record field of `combined_six_hypotheses_bundle` that is the pure Ackermann bound `w399838.w237394`.
- `w494587.w039236` — **prop_811516_of_042989**: `v790910 → exists_auxiliary_structure ackermann_13`; transfers the iterated hypothesis via `ack_lower_bound_base_case`.
- `w494587.w831783` — **prop_807_at_807_sum**: Provides the iterated `exists_auxiliary_structure` hypothesis at index 6, argument 807.
- `w399838.J.w558048` — **ack_lower_bound_base_case**: Base-case Ackermann bound transferring the iterated hypothesis to `exists_auxiliary_structure ackermann_13`.
- `w399838.w811516` — **exists_auxiliary_structure**: Prop asserting existence of `S` satisfying `full_arithmetic_function_properties` w.r.t. `F`.
- `w399838.w042989` — **ackermann_13**: The 13th section of the Ackermann function.
- `w399838.w801752` — **universal_constructible_structure_exists**: Given `h : exists_auxiliary_structure`, produces `S` with `full_arithmetic_function_properties` and `∀ D, joint_condition_R_n (S.C D)`.
- `w399838.w476069.w451509` — **full_arithmetic_function_properties**: Structure bundling 21 properties of `F : ℕ → ℕ`.
- `w399838.w059462.w102596` — **joint_condition_R_n**: Joint parameter condition `R ≥ 8192`, `n ≤ R`, with `c, c' ≤ R` satisfying both geometry and decomposition properties.
- `w837530.J.v785543` — **uniform_bounded_finiteness_from_combined_hypotheses**: Mixed effective bound: `(universal_constructible_structure_exists (prop_811516_of_042989 ⟨h⟩)).elim fun S n => mid (good_structure_from_state_machine_and_finiteness ⟨h⟩ S n)`.
- `v556251.w837530.J.v785543` — **ackermann_bound_exists_v785543**: Alias: Ackermann(26, δ+s+1) bound for the bounded fibration property.
- `w837530.J.w458819` — **good_structure_from_state_machine_and_finiteness**: Per-stratum closing step: from state-machine data and subgroup finiteness derives `good_structure_w743781`.
- `w837530.J.w743781` — **good_structure_w743781**: Structure collecting all hypotheses and auxiliary data needed for the main result on `S`.
- `w399838.J.w645653` — **strong_bound_def**: Predicate on `S`: `full_arithmetic_function_properties` for `ackermann_13` ∧ universal `joint_condition_R_n` on components of `S`.
- `w357961.v810778.w333723.w911996` — **state_machine**: Structure with mask, flag, and transition functions; the type of the special object `S`.
- `w545008.v790910` — **v790910_structure**: Prop-structure bundling two conditions `w280036`, `w722121` from namespace `w435519`; the hypothesis type of the deep engines.
- `v556251.w581521.w418208` — **main_theorem_statement_alias**: Alias restating the pure main theorem (finite critical cover).
- `v556251.w175273.w418208` — **m06008_a_main_theorem_statement**: Part (a) of the M06008 main theorem; the mixed ZP component.
- `w357961.w560388.w733844` — **w733844_vector**: 7-dimensional vector used in the sum-boundedness hypothesis of `sum_bounded_implies_next_growth_bound`.

## Lemma ladder

- `w078528.w765667` — ZilberPinkConjecture.Statement. _(Final theorem `zilber_pink_proved`: applies `zilber_pink_iff_conjunction.mpr` to the four component proofs.)_
- `w430746.iff` — Statement ↔ (w581521.w789668 ∧ w175273.w789668 ∧ w399838.w237394 ∧ w837530.w237394). _(Bridge from internal conjunction to public statement; nested `and_congr` of `pure_shimura_zilber_pink_iff`, `mixed_shimura_zilber_pink_iff`, `pure_shimura_bounds_effective_bound_iff`, `mixed_shimura_bounds_effective_bound_iff`.)_
- `w001137.both` — combined_hypotheses_w632332. _(Master hypothesis `combined_hypotheses_holds_unconditionally`; defined as `h_implies_w632332 Langlands_conjectures_bundle_holds`.)_
- `w001137.w002222` — Langlands_conjectures_bundle → combined_hypotheses_w632332. _(Constructs the master hypothesis from the analytic/positivity input `H`.)_
- `v648205.v879065.w954083` — Langlands_conjectures_bundle. _(Supplies the input to `h_implies_w632332`; ultimately `implies_v724991 generalized_rh_nonvanishing_at_half`.)_
- `w175273.w948981.w762344` — w435519.w632332 → (w581521.w789668 ∧ …) ∧ w175273.w789668 ∧ …. _(Master Zilber–Pink theorem `conjunction_of_main_properties_w762344`; projections `.1.1`, `.2.1` give the pure and mixed ZP components.)_
- `w475972.w823203` — w435519.w632332 → w581521.w789668. _(Pure Zilber–Pink engine `sum_bounded_implies_next_growth_bound`; `fun h => trivially_quantified_prop_w197415 ⟨h.w733844, h.ch⟩ ()`.)_
- `w475972.w197415` — v790910_structure → trivially_quantified_prop_w112121. _(Deep pure engine; uses `Nonempty.elim (opaque_nonempty_state_machine o)` then `implies_w112121` with `theorem_w943192_w486896`, `prop_n_for_all_structures`, `galois_descent_condition_w555257`.)_
- `w475972.w596958` — w435519.w632332 → ∃ S, bounded_N_property S. _(Produces the special cover needed for the mixed Zilber–Pink statement.)_
- `w175273.w948981.w589551` — (∃ S, bounded_N_property S) → w175273.w789668 ∧ w175273.w555635 ∧ w175273.w361060 ∧ w175273.w833730. _(Mixed Zilber–Pink engine `existence_implies_conjunction`; first component `existence_implies_main_unconditional h` is `w175273.w789668`.)_
- `w811610.w341522` — combined_hypotheses_w632332 → w399838.w237394. _(Pure effective bound `combined_hypotheses_implies_uniform_bound_growth`; `fun h => (top_implies_J_w798481 h).main_result_w366806`.)_
- `w494587.top` — combined_hypotheses_w632332 → combined_six_hypotheses_bundle. _(Pure-bounds engine `top_implies_J_w798481`; `fun h => J_w798481_holds ⟨h⟩`.)_
- `w494587.w640837` — v790910_structure → combined_six_hypotheses_bundle. _(Builds the six-hypothesis record from `(universal_constructible_structure_exists (prop_811516_of_042989 o)).elim`; field `main_result_w366806` is the pure EffectiveBound.)_
- `w494587.w039236` — v790910_structure → exists_auxiliary_structure ackermann_13. _(Transfers the iterated hypothesis `prop_807_at_807_sum o` via `ack_lower_bound_base_case`.)_
- `w494587.w831783` — v790910_structure → exists_nonzero_common_vanishing 6 807 (fun F => exists_auxiliary_structure F). _(Provides the iterated `exists_auxiliary_structure` hypothesis used by the pure effective bound.)_
- `w399838.w801752` — exists_auxiliary_structure ackermann_13 → ∃ S, full_arithmetic_function_properties ackermann_13 S ∧ ∀ D, joint_condition_R_n (S.C D). _(Existence of the special cover used by both bound engines.)_
- `w837530.J.v785543` — combined_hypotheses_w632332 → w837530.w237394. _(Mixed effective bound `uniform_bounded_finiteness_from_combined_hypotheses`; `(universal_constructible_structure_exists (prop_811516_of_042989 ⟨h⟩)).elim fun S n => mid (good_structure_from_state_machine_and_finiteness ⟨h⟩ S n)`.)_
- `w837530.J.w458819` — v790910_structure → state_machine → strong_bound_def S → good_structure_w743781 S. _(Per-stratum closing step for the mixed effective bound.)_

## Proof outline

The public goal is `ZilberPinkConjecture.Statement`, a four-fold conjunction. The depth-0 theorem `zilber_pink_proved` (`w078528.w765667`) proves it by applying `zilber_pink_iff_conjunction.mpr` (`w430746.iff.mpr`) to a four-tuple. The equivalence `zilber_pink_iff_conjunction` is assembled by nested `and_congr` from the four component equivalences `pure_shimura_zilber_pink_iff`, `mixed_shimura_zilber_pink_iff`, `pure_shimura_bounds_effective_bound_iff`, `mixed_shimura_bounds_effective_bound_iff`; each transports a public proposition to its internal twin using the definitional translations `tuple_to_lie_lattice` (`w430746.w657865`) for Lie lattices, `tuple_to_mixed_shimura_datum` (`w430746.w167603`) for mixed Shimura data, and the predicate transports `pure_shimura_conjunction_eq`, `optimal_subvarieties_zilber_pink_holds_eq`, `pure_shimura_bounds_optimal_bound_eq`, `mixed_shimura_bounds_optimal_bound_eq`.

1. **Master hypothesis.** `Langlands_conjectures_bundle_holds : Langlands_conjectures_bundle` is obtained as `implies_v724991 generalized_rh_nonvanishing_at_half`. Then `h_implies_w632332` turns this into `combined_hypotheses_holds_unconditionally : combined_hypotheses_w632332`, the single hypothesis object used throughout. Its field has type `w435519.w632332`, the hypothesis shape expected by the Zilber–Pink master theorem.

2. **Pure Zilber–Pink.** `sum_bounded_implies_next_growth_bound h = trivially_quantified_prop_w197415 ⟨h.w733844, h.ch⟩ ()`, where `h.w733844` is the `w733844_vector` data. The engine `trivially_quantified_prop_w197415` uses `Nonempty.elim (opaque_nonempty_state_machine o)` to obtain a special object `S : state_machine` and then `implies_w112121` with `theorem_w943192_w486896 o`, `prop_n_for_all_structures o S`, `galois_descent_condition_w555257 o S`. Since `trivially_quantified_prop_w112121` is `w789668` quantified over `Unit`, this is definitionally `main_theorem_statement_w789668`. In the master theorem `conjunction_of_main_properties_w762344`, the projection `.1.1` gives `w581521.w789668`, packaged as `main_theorem_statement_alias`.

3. **Mixed Zilber–Pink.** `opaque_existence_of_property h` produces `∃ S, bounded_N_property S` from the same nonemptiness source `opaque_nonempty_state_machine` and the verification `opaque_property_from_hypothesis h S`. Then `implies_four_properties h = existence_implies_conjunction (opaque_existence_of_property h)`. The theorem `existence_implies_conjunction` returns the conjunction whose first component is `existence_implies_main_unconditional h : w175273.w789668`; in the master theorem this is the projection `.2.1`, packaged as `m06008_a_main_theorem_statement`.

4. **Pure effective bound.** `combined_hypotheses_implies_uniform_bound_growth h = (top_implies_J_w798481 h).main_result_w366806`, and `top_implies_J_w798481 = J_w798481_holds ⟨h⟩`. The engine `J_w798481_holds` is `(universal_constructible_structure_exists (prop_811516_of_042989 o)).elim fun S n => ⟨galois_descent_property_holds o S n, w374723_holds o S n, w170950_holds_w423213 o S n, v227629_holds o S n, w624524_holds o S n, w363232_holds o⟩`; the field `main_result_w366806` of the resulting record `combined_six_hypotheses_bundle` is the pure Ackermann bound `uniform_bound_implies_growth`. The input to `universal_constructible_structure_exists` is produced by `prop_811516_of_042989 o = ack_lower_bound_base_case (prop_807_at_807_sum o)`: `prop_807_at_807_sum o` gives an iterated `exists_nonzero_common_vanishing 6 807` hypothesis for `exists_auxiliary_structure`, and `ack_lower_bound_base_case` transfers it to `exists_auxiliary_structure ackermann_13`.

5. **Mixed effective bound.** `uniform_bounded_finiteness_from_combined_hypotheses h = (universal_constructible_structure_exists (prop_811516_of_042989 ⟨h⟩)).elim fun S n => mid (good_structure_from_state_machine_and_finiteness ⟨h⟩ S n)`. The same cover `S` is obtained from `universal_constructible_structure_exists`, and the per-stratum theorem `good_structure_from_state_machine_and_finiteness` (consuming `strong_bound_def S` and producing `good_structure_w743781 S`) closes each case; `mid` assembles the Ackermann-26 bound `ackermann_bound_exists_w237394`.

6. **Assembly.** The four components `main_theorem_statement_alias`, `m06008_a_main_theorem_statement`, `uniform_bound_implies_growth_holds`, `ackermann_bound_exists_v785543` are fed to `zilber_pink_iff_conjunction.mpr`, yielding `zilber_pink_proved : ZilberPinkConjecture.Statement`.

**Confidence:** high

## Remaining gaps

- The top-level proof structure is fully grounded, but the deep engines behind the four components (`opaque_nonempty_state_machine`, `theorem_w943192_w486896`, `prop_n_for_all_structures`, `galois_descent_condition_w555257`, `opaque_property_from_hypothesis`, `existence_implies_main_unconditional`, `galois_descent_property_holds`, `w374723_holds`, `w170950_holds_w423213`, `v227629_holds`, `w624524_holds`, `w363232_holds`, `prop_807_at_807_sum`, `good_structure_from_state_machine_and_finiteness`, `mid`) are not expanded here.
- The namespace of the nonemptiness source is ambiguous: the outline writes `w268323 o` / `w475972.w268323`, while the glossary gives `w545008.w268323` (`opaque_nonempty_state_machine`). The correct full name should be confirmed.
- The hypothesis type `w435519.w632332` expected by `conjunction_of_main_properties_w762344` and `opaque_existence_of_property` is not in the glossary; its relation to `combined_hypotheses_w632332` (and to the two `w435519` conditions bundled in `v790910_structure`) is open.
- The exact definitional identification between `trivially_quantified_prop_w112121` and `w581521.w789668` is used implicitly in `sum_bounded_implies_next_growth_bound` but only justified by the glossary meaning of `trivially_quantified_prop_w112121`.
- The field order of the record `combined_six_hypotheses_bundle` is not shown explicitly; `main_result_w366806` is identified as the field yielding `w399838.w237394` only by the glossary statement of `main_result_w366806`.
- The meaning of the auxiliary types `w280036`, `w722121`, `w527224`, `w486896`, `w777587`, and the assembly function `mid` remains opaque.