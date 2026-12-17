# project-08 — UniformMordellCount (refined)


## Statement (plain)

Let jump be the operator jump G b = G^[G^[99] b] b (iterated_99_composition), and let degreeBound = jump^[16] (fun b => ack (4*b+21) (b+5)) (iterated_ackermann_composite_w565234). The theorem UniformMordellCount.Statement (uniform_mordell_holds) says that degreeBound is a uniform bound for rational points on smooth proper curves of genus at least 2 over number fields: for every number field F and every smooth proper geometrically integral curve C over F with genus(C) ≥ 2, the number of points of C (encoded as C.Point) is at most degreeBound(genus(C) + [F : ℚ]).

## Definitions

- `UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump` — **jump**: The iterated-iterate operator jump G b = G^[G^[99] b] b (iterated_99_composition), used to build the explicit bounding function.
- `UniformMordellCount.Arithmetic.CurveBounds.degreeBound` — **degreeBound**: The explicit bounding function degreeBound = jump^[16] (fun b => ack (4*b+21) (b+5)), definitionally equal to iterated_ackermann_composite_w565234.
- `UniformMordellCount.Arithmetic.SmoothCurve.UniformPoints` — **UniformPoints**: The public uniform boundedness property: for all number fields F and smooth proper curves C/F of genus ≥ 2, ENat.card C.Point ≤ G (genus C + finrank ℚ F).
- `UniformMordellCount.Statement` — **Statement**: The public theorem: UniformPoints degreeBound, proved as uniform_mordell_holds.
- `UniformMordellCount.Arithmetic.SmoothCurve` — **SmoothCurve**: A smooth proper geometrically integral relative-dimension-1 scheme over Spec F, i.e. a smooth projective curve over F.
- `w439130.w285463` — **smooth_proper_integral_curve**: A structure bundling a scheme X over Spec F with smooth (relative dimension 1), proper, and geometrically integral morphism data. The internal twin of SmoothCurve.
- `w439130.w285463.w190998` — **bounded_sections_by_function**: For number fields F and curves C with complexity (genus) ≥ 2, the ENat cardinality of sections (rational points) is bounded by G(complexity + [F:ℚ]).
- `w439130.w285463.w731238` — **curve_properties_axiom**: Axiomatizes structural properties of curves over perfect fields: field is purely_transcendental, a certain submodule equals intermediate_submodule_w097822, transcendental_growth_condition holds, and there is an equivalence with a model object via stalk_subring_function_field.
- `w387988.w897473.w101778` — **fiber_count_bound_w101778**: For number fields F and extensions K with relative degree ≥ 2, the encard of small_valuation_subrings is bounded by G of degree plus dimension.
- `w439130.w839823.w565234` — **iterated_ackermann_composite_w565234**: The 16-fold iterate of b ↦ Ackermann(4b+21, b+5), the explicit bounding function.
- `w439130.V.w618655.w126701` — **iterated_99_composition**: For G : ℕ → ℕ and b : ℕ, iterates G 99 times applied to b, then applies G once more to that result.
- `w387988.w897473.w236986` — **kaehler_differential_rank**: The finite rank of the Kaehler differential submodule over k; serves as the genus/complexity measure.
- `w387988.w897473.v566686` — **small_valuation_subrings**: The set of valuation subrings O of K containing k such that every element of O is close to some element of k in the valuation topology.
- `w387988.w897473.w030724` — **transcendental_extension_with_trivial_residues_w030724**: K is a finite-dimensional transcendental extension of k, and every algebraic element of K over k lies in the image of k.
- `w439130.w285463.w199692` — **purely_transcendental**: K is a transcendental extension of k and every algebraic element of K over k lies in the image of k.
- `w439130.w285463.w097822` — **intermediate_submodule_w097822**: The infimum over all valuation subrings of K containing k of a certain submodule.
- `w439130.w705092.w782387` — **transcendental_growth_condition**: A predicate g: there exists a transcendental φ such that for all such φ, the integral submodule has eventual dimension satisfying a linear growth formula.
- `w439130.w285463.w461946` — **stalk_subring_function_field**: Defines the subring of the function field as the range of the algebra map from the stalk at a point.
- `w439130.w285463.w265778` — **number_field_data_extraction**: Extracts field, degree, and cardinality data from a number field structure C over F.
- `w282237.w804694` — **reference_to_smooth_curve**: Converts a reference-library smooth curve object into the local SmoothCurve type.
- `w282237.w479329` — **smooth_curve_to_reference**: Converts a SmoothCurve object into the reference library's smooth curve type.

## Lemma ladder

- `w958279.bound` — degreeBound = iterated_ackermann_composite_w565234 by rfl (degree_bound_eq_reference). _(Identifies the public bounding function with its internal twin.)_
- `w282237.points` — For any G : ℕ → ℕ, UniformPoints G ↔ bounded_sections_by_function G (uniform_points_iff). _(Translates the public uniform-points predicate into the internal one using reference_to_smooth_curve and smooth_curve_to_reference.)_
- `w958279.w118672` — UniformMordellCount.Statement ↔ bounded_sections_via_iterated_ackermann (uniform_mordell_iff_type). _(Combines the definitional identification of degreeBound with the predicate translation to reduce the public goal to the internal theorem.)_
- `w439130.w285463.w424218` — curve_properties_axiom → (fiber_count_bound_w101778 G) → bounded_sections_by_function G (property_G_implies_property_H). _(Main reduction: converts the abstract hypothesis plus the bound-property into the uniform point bound, using number_field_data_extraction to unpack curve data.)_
- `w439130.w285463.w395860` — curve_properties_axiom holds (m16073_conjunction_holds). _(Supplies the abstract Vojta/height-machine hypothesis needed by property_G_implies_property_H.)_
- `w439130.w839823.w540378` — fiber_count_bound_w101778 iterated_ackermann_composite_w565234 holds (iterated_ackermann_composite_satisfies_fiber_count_bound). _(Supplies the bound-property for the explicit degreeBound function.)_
- `w439130.w285463.w137155` — bounded_sections_by_function iterated_ackermann_composite_w565234 (bounded_sections_via_iterated_ackermann). _(The internal uniform-points theorem for the explicit bound, obtained as property_G_implies_property_H m16073_conjunction_holds iterated_ackermann_composite_satisfies_fiber_count_bound.)_
- `w958279.w765667` — UniformMordellCount.Statement (uniform_mordell_holds). _(Final theorem: the public statement follows from the internal one via uniform_mordell_iff_type.mpr bounded_sections_via_iterated_ackermann.)_

## Proof outline

The public goal `UniformMordellCount.Statement` is by definition `Arithmetic.SmoothCurve.UniformPoints Arithmetic.CurveBounds.degreeBound`. The proof has four steps.

1. **Identify the bound function.** `degree_bound_eq_reference` (w958279.bound) proves `degreeBound = iterated_ackermann_composite_w565234` by `rfl`. Both sides are definitionally `jump^[16] (fun b => ack (4*b+21) (b+5))`, with `jump` the internal operator `iterated_99_composition` (w439130.V.w618655.w126701).

2. **Translate the predicate.** `uniform_points_iff` (w282237.points) proves `UniformPoints G ↔ bounded_sections_by_function G` for every `G`. The two directions are the identity on data, using the abbreviations `reference_to_smooth_curve` (w282237.w804694) and `smooth_curve_to_reference` (w282237.w479329), which repack the same fields `X, hom, smooth, proper, integral` of the two structures (`smooth_proper_integral_curve` and `SmoothCurve`). Combining steps 1 and 2, `uniform_mordell_iff_type` (w958279.w118672) gives `Statement ↔ bounded_sections_via_iterated_ackermann`.

3. **Prove the internal theorem.** `bounded_sections_via_iterated_ackermann` (w439130.w285463.w137155 : bounded_sections_by_function iterated_ackermann_composite_w565234) is obtained by applying `property_G_implies_property_H` (w439130.w285463.w424218), whose type is `curve_properties_axiom → (fiber_count_bound_w101778 G) → bounded_sections_by_function G`. Its two inputs are `m16073_conjunction_holds` (w439130.w285463.w395860 : curve_properties_axiom) and `iterated_ackermann_composite_satisfies_fiber_count_bound` (w439130.w839823.w540378 : fiber_count_bound_w101778 iterated_ackermann_composite_w565234). Internally, `property_G_implies_property_H` takes a curve `C : smooth_proper_integral_curve F` with genus (kaehler_differential_rank) ≥ 2, unpacks `number_field_data_extraction` into a genus identity and a cardinality bound, and feeds the `fiber_count_bound_w101778` bound for `iterated_ackermann_composite_w565234`.

4. **Conclude.** `uniform_mordell_holds` (w958279.w765667) := `uniform_mordell_iff_type.mpr bounded_sections_via_iterated_ackermann` finishes the public statement.

The remaining mathematical content sits in the two key internal propositions. `curve_properties_axiom` (w731238) axiomatizes structural properties of curves over perfect fields: the function field is `purely_transcendental`, a certain submodule equals `intermediate_submodule_w097822`, `transcendental_growth_condition` holds, and there is an equivalence between the curve's point set and a model object via `stalk_subring_function_field`. `fiber_count_bound_w101778` (w101778) is the actual uniform bound property: for number fields `F`, extensions `K/F` satisfying `transcendental_extension_with_trivial_residues_w030724`, and genus (kaehler_differential_rank) ≥ 2, the encard of `small_valuation_subrings` is bounded by `G (kaehler_differential_rank + finrank ℚ F)`.

**Confidence:** medium

## Remaining gaps

- The proof bodies of m16073_conjunction_holds (w395860) and iterated_ackermann_composite_satisfies_fiber_count_bound (w540378) are not expanded; their full proof terms were not visible.
- The exact relationship between kaehler_differential_rank (w236986) and the geometric genus of the curve is asserted but open; the glossary describes it as 'finite rank of the Kaehler differential submodule' which may or may not equal the geometric genus.
- The relationship between 'sections' (in bounded_sections_by_function) and rational points C(F) is taken from the definition of Point but not further analyzed; the projective_line_param (v294081) and small_valuation_subrings (v566686) are used but their exact definitions remain partially opaque.
- The auxiliary objects w334086, w489398, v010796, w534253, and the full structure of the equivalence in curve_properties_axiom (involving card_fin_option_le_nq, eval_finsupp_at_omega, sequence_term) are still unresolved.
- The proofs of w395860 (via w067306.w395860) and w540378 (via w771921.degree) are not expanded; their full names were not visible in the given source.