# project-03 — UniformMordellCountSharp (refined)


## Statement (plain)

Uniform point-count bound (the `Count` half of the library): for every number field F and every smooth, proper, geometrically integral curve C of relative dimension 1 over F whose genus is at least 2, the number of F-rational points of C — the type `C.Point` of sections over the closed point of Spec O_F — is at most ack(11, genus(C) + [F : ℚ] + 5). Equivalently, `UniformMordellCountSharp.Count` holds, i.e. `Arithmetic.SmoothCurve.UniformPoints (fun b => ack 11 (b + 5))`. The companion `Model` statement is not addressed by this spine.

## Definitions

- `UniformMordellCountSharp.Arithmetic.SmoothCurve` — **SmoothCurve**: A smooth, proper, geometrically integral curve of relative dimension 1 over a field F, packaged as a scheme X with structure map to Spec F plus the three instance fields.
- `UniformMordellCountSharp.Arithmetic.SmoothCurve.Point` — **rational points**: The type of morphisms Spec F → C whose composite with C.hom is the identity on Spec F, i.e. the F-rational points of the curve.
- `UniformMordellCountSharp.Arithmetic.SmoothCurve.genus` — **genus**: The genus of the curve, defined as the F-dimension of the space of regular differential forms `C.forms`.
- `UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformPoints` — **uniform point bound**: The predicate that for every number field F and smooth curve C over F of genus ≥ 2, ENat.card C.Point ≤ G (genus + [F:ℚ]).
- `UniformMordellCountSharp.Count` — **Count**: The uniform point bound specialized to the Ackermann function G(b) = ack(11, b + 5).
- `w439130.w285463` — **smooth_proper_integral_curve**: The internal twin of `Arithmetic.SmoothCurve`: a structure bundling a scheme X over Spec F with smooth (relative dimension 1), proper, and geometrically integral morphism data, so the two are definitionally interchangeable.
- `w439130.w285463.w190998` — **bounded_sections_by_function**: The internal twin of `UniformPoints`: for number fields F and curves C with complexity ≥ 2, the ENat cardinality of sections is bounded by G(complexity + [F:ℚ]).
- `w439130.w285463.w236986` — **complexity_degree**: The curve's complexity measure: the finite rank (dimension) over F of the submodule `defining_ideal`.
- `w439130.w285463.v294081` — **sections_over_closed_point**: The subtype of points in Spec of the ring of F whose composition with the structure map C.hom equals the identity — the sections of the curve over the closed point of Spec O_F.
- `w387988.w897473.w101778` — **fiber_count_bound_w101778**: For number fields F and extensions K with relative degree ≥ 2, the encard of a certain set is bounded by G of degree plus dimension.
- `w387988.w897473.w030724` — **transcendental_extension_with_trivial_residues_w030724**: K is a finite-dimensional transcendental extension of k, and every algebraic element of K over k lies in the image of k.
- `w387988.w897473.w236986` — **kaehler_differential_rank**: The genus of the function field K/k: the finite rank of the Kaehler differential submodule `w097822` over k.
- `w387988.w897473.w097822` — **kaehler_differential_submodule_w097822**: The intersection over all valuation subrings of K containing k of the span of Kaehler differentials with coefficients in the subring.
- `w387988.w897473.v566686` — **small_valuation_subrings**: The set of valuation subrings O of K containing k such that every element of O is close to some element of k in the valuation topology; its encard is what the abstract bound controls.
- `w439130.w285463.w334086` — **kaehler_submodule_span_w334086**: The k-submodule of the Kähler differentials Ω[K/k] spanned by differentials of elements in a set A.
- `w439130.w285463.w097822` — **intermediate_submodule_w097822**: The infimum over all valuation subrings of K containing k of the submodule `w334086`.
- `w439130.w285463.w131481` — **class_group_and_unit_rank_properties**: For a number field and an object C, structural properties relating its field, a discriminant-like invariant, and a cardinality condition — the translation lemma from curve data to function-field invariants.
- `w439130.w285463.w395860` — **m16073_conjunction_holds**: Establishes the conjunction of good section axioms, height comparison axioms, formal smoothness characterization, and genus rank formula; the source of the translation lemma `w131481`.
- `w439130.w285463.w616194` — **growth_condition_implies_growth_condition2**: If a function G satisfies one growth condition, then it satisfies another: lifts the abstract function-field bound to the curve-level statement.
- `w439130.w285463.w173159` — **ackermann_shifted_growth**: The function b ↦ Ack(11, b+5) satisfies the growth criterion, i.e. the internal uniform point bound for the Ackermann function.
- `w439130.w002636.w540378` — **ack11_shift_degree**: The sequence g ↦ ack 11 (g + 5) satisfies the degree condition `w101778`: the abstract Ackermann bound at the function-field level.
- `w767795.w765667` — **uniform_mordell_count_sharp_holds**: The sharp uniform Mordell count property holds — the final theorem of this spine.
- `w767795.w118672` — **uniform_mordell_count_sharp_iff_ackermann_growth**: The sharp uniform Mordell count statement is equivalent to the Ackermann-shifted growth condition.
- `w767795.points` — **uniform_points_equivalence**: The local `UniformPoints` predicate is equivalent to the external library's corresponding predicate.
- `w767795.w685450` — **smooth_curve_field_correspondence**: Three SmoothCurve components (formsOn, constants, localRing) are definitionally equal to their counterparts in an external library.
- `w767795.inverse` — **smooth_curve_inverse_inverse**: The two conversions between local and external SmoothCurve types are mutually inverse, and genus is preserved.
- `w767795.w479329` — **to_external_smooth_curve**: Converts a local SmoothCurve into the external library's smooth curve type, preserving all fields.
- `w767795.w804694` — **of_external_smooth_curve**: Converts an external library smooth curve into the local SmoothCurve type, preserving all fields.

## Lemma ladder

- `w767795.w685450` — The public definitions `formsOn`, `constants`, `localRing` are definitionally equal (`rfl`) to their internal twins `w439130.w285463.w334086`, `.v996365`, `.w461946`. _(Guarantees that the genus/point data of a public curve and of an internal curve coincide.)_
- `w767795.w479329` — Conversion `SmoothCurve F → w285463 F` by repackaging the same X, hom and instance fields. _(Forward direction of the curve-structure equivalence.)_
- `w767795.w804694` — Conversion `w285463 F → SmoothCurve F` by repackaging the same fields. _(Backward direction of the curve-structure equivalence.)_
- `w767795.inverse` — These two conversions are mutually inverse on the nose (`rfl`), and preserve the genus field. _(Establishes that `SmoothCurve F` and `w285463 F` are the same structure up to definitional unfolding.)_
- `w767795.points` — For every G : ℕ → ℕ, `UniformPoints G ↔ w439130.w285463.w190998 G`, by transporting a curve through `w804694`/`w479329`. _(Transfers the uniform point bound between the public and internal formulations.)_
- `w767795.w118672` — `UniformMordellCountSharp.Count ↔ w439130.w285463.w173159`, obtained by specializing `points` to G(b) = ack(11, b+5). _(Reduces the goal `Count` to the internal theorem `ackermann_shifted_growth`.)_
- `w439130.w285463.w173159` — `w190998 (fun b => ack 11 (b + 5))`, proved as `w616194 w002636.w540378`. _(The internal uniform point bound for the Ackermann function.)_
- `w439130.w285463.w616194` — For any G, `w101778 G → w190998 G`: given a curve C of genus ≥ 2, `w131481 C` rewrites the genus and point cardinality into function-field invariants, then applies the abstract bound. _(Lifts the abstract function-field bound `w101778` to the curve-level statement `w190998`.)_
- `w439130.w285463.w131481` — For C : w285463 F over a number field F: `w030724 F C.field`, `C.w236986 = w387988.w897473.w236986 F C.field` (via `congrArg finrank` on a submodule equality from `w395860 F C`), and `ENat.card C.v294081 = (v566686 F C.field).encard` (via `ENat.card_congr` of an equivalence from `w395860 F C`). _(The key translation from curve data to function-field invariants.)_
- `w439130.w002636.w540378` — `w101778 (fun g => ack 11 (g + 5))`, proved by `w852761.degree`. _(Establishes the abstract Ackermann bound at the function-field level `w101778`.)_
- `w767795.w765667` — `UniformMordellCountSharp.Count`, proved as `w118672.mpr w439130.w285463.w173159`. _(The final theorem of this spine.)_

## Proof outline

The spine proves `UniformMordellCountSharp.Count`, i.e. that the Ackermann function `G(b) = ack(11, b+5)` uniformly bounds the number of rational points on smooth proper curves over number fields in terms of genus plus base degree.

1. **Identify the two curve structures.** The public `Arithmetic.SmoothCurve F` and the internal `smooth_proper_integral_curve` (`w439130.w285463 F`) are the same structure: the conversions `to_external_smooth_curve` (`w767795.w479329`) and `of_external_smooth_curve` (`w767795.w804694`) merely repack the fields `X, hom, smooth, proper, integral`, and `smooth_curve_inverse_inverse` (`w767795.inverse`) shows they are mutually inverse by `rfl`. Moreover `smooth_curve_field_correspondence` (`w767795.w685450`) records that the auxiliary definitions `formsOn`, `constants`, `localRing` (hence the genus and the point type) are definitionally equal to their internal twins.

2. **Transport the point bound.** Using these conversions, `uniform_points_equivalence` (`w767795.points`) proves `UniformPoints G ↔ bounded_sections_by_function G` (`w439130.w285463.w190998 G`) for every bound function G. Specializing at `G(b) = ack(11, b+5)` gives `uniform_mordell_count_sharp_iff_ackermann_growth` (`w767795.w118672 : Count ↔ ackermann_shifted_growth`), so it suffices to prove the internal statement `ackermann_shifted_growth` (`w173159`).

3. **Reduce curves to function fields.** The internal theorem `growth_condition_implies_growth_condition2` (`w439130.w285463.w616194`) shows that any abstract bound `fiber_count_bound_w101778 G` implies the curve-level bound `bounded_sections_by_function G`. The abstract bound `w387988.w897473.w101778` is stated purely in terms of a field extension `K/F` satisfying `transcendental_extension_with_trivial_residues_w030724 F K` with genus `kaehler_differential_rank F K ≥ 2`, bounding `(small_valuation_subrings F K).encard`. The translation lemma `class_group_and_unit_rank_properties` (`w439130.w285463.w131481`), proved from `m16073_conjunction_holds` (`w439130.w285463.w395860`), verifies that a curve `C` over F satisfies `w030724 F C.field`, that its complexity `C.w236986` equals the function-field genus `kaehler_differential_rank F C.field` (by `congrArg finrank` on an equality of submodules), and that `ENat.card C.v294081 = (small_valuation_subrings F C.field).encard` (by `ENat.card_congr` of an explicit equivalence). With these rewrites, the abstract bound applies directly to each curve.

4. **Prove the abstract Ackermann bound.** `ack11_shift_degree` (`w439130.w002636.w540378`) establishes `w101778 (fun g => ack 11 (g + 5))` via `w852761.degree`. This is the only substantive step whose body has not yet been inspected.

5. **Assemble.** `ackermann_shifted_growth := growth_condition_implies_growth_condition2 ack11_shift_degree` gives the internal bound, and the final theorem `uniform_mordell_count_sharp_holds : UniformMordellCountSharp.Count := w118672.mpr ackermann_shifted_growth` completes the proof.

Note: the public file also defines `Model` (a uniform height bound for models) and `Statement := Count ∧ Model`, but the declarations in this spine only establish the `Count` half; no proof of `Model` appears here. The glossary entries `w357961.v810778.Choice`, `w031474.degree`, `w106464.w118672`, `w822756.*`, and `w357961.v174784.w495053.w395860` (a Boolean weighted-sum definition sharing the suffix `w395860`) are unrelated module noise and were ignored.

**Confidence:** medium

## Remaining gaps

- The body of `w852761.degree` (which proves `w101778 (fun g => ack 11 (g+5))`, i.e. `ack11_shift_degree`) was not provided; the actual analytic/combinatorial content of the Ackermann bound is hidden there.
- The body of `m16073_conjunction_holds` (`w439130.w285463.w395860`), the source of the translation lemma `w131481`, is not yet seen; in particular the explicit equivalence used for `ENat.card_congr` and the submodule equality used for `congrArg finrank` are open.
- The glossary meanings for `w131481` (class_group_and_unit_rank_properties) and `w395860` (m16073_conjunction_holds) are stated in terms of class groups/units and axiom conjunctions, which do not obviously match the curve-to-function-field translation role assigned in the outline; this mismatch is unresolved.
- The precise definitions of `small_valuation_subrings` (`v566686`), `complexity_degree` (`w236986`), and `sections_over_closed_point` (`v294081`) are only described in prose; their Lean bodies are not seen.
- The `Model` half of `Statement` (uniform height bound via `Arithmetic.CurveBounds.strongBound`) is not proved anywhere in the given spine; it is unclear whether it is proved in another project or whether the target theorem is only `Count`.