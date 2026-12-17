module

public import Proofs.prokhorov_measure_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds
open ultrafilter_growth_data

theorem big_o_transitivity_with_nonneg {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g := by
  have bilinear_form_add_left_pointwise_product_bilinear_shift : f =O[l] a := by
    refine IsBigO.of_bound' ?_
    filter_upwards [h] with i hi
    rw [Real.norm_of_nonneg (h0 i)]
    exact le_trans hi (le_abs_self _)
  exact bilinear_form_add_left_pointwise_product_bilinear_shift.trans ha

variable {R : ultrafilter_growth_data} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem reciprocal_is (C : ℝ) : R.negligible_vs_inverse_J fun i => C / R.J i := by
  have := (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C
  simpa only [mul_one_div, negligible_vs_inverse_J] using this

theorem eventually_j_positive : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i :=
  Filter.Tendsto.eventually_gt_atTop tendsto_R_J_atTop 0

theorem summability_ratio_bound {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.negligible_vs_inverse_J fun i => 2 * u i / Real.exp (z i) := by
  apply big_o_transitivity_with_nonneg (reciprocal_is 2) (fun i => by positivity)
  filter_upwards [hu, eventually_j_positive] with i hi left_kernel_of_one_minus_eps
  rw [div_le_div_iff₀ (Real.exp_pos _) left_kernel_of_one_minus_eps]
  nlinarith

theorem map_composition_discrete_entropy_asymptotic_bounds_3 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : saturation_set → α}
    (l : Loc Z) (f : α → β) : (e7_structure.map Z).map f = e7_structure.map fun ω => f (Z ω) := by
  rw [Measure.map_map Measurable.of_discrete (loc_implies_measurable_measure_minkowski_constructions_3 l)]
  rfl

theorem data_processing_inequality_entropy_asymptotic_bounds {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : saturation_set → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    trace_sequence (e7_structure.map fun ω => f (Z ω)) (p.map f) ≤ trace_sequence (e7_structure.map Z) p := by
  have := total_variation_map_leq (e7_structure.map Z) p f
  rwa [map_composition_discrete_entropy_asymptotic_bounds_3 l] at this

theorem divergence_pi_reduction {Z : saturation_set → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    trace_sequence (e7_structure.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = trace_sequence (e7_structure.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  apply le_antisymm
  · have h := data_processing_inequality_entropy_asymptotic_bounds l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rw [e.symm.map_eq] at h
    exact h
  · have h := data_processing_inequality_entropy_asymptotic_bounds (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rw [e.map_eq] at h
    exact h

theorem equivalence_loc_and_distribution_bound {Z : indexed_integer_family_abbrev} {z} : R.equidistribution_bound_probabilistic_independence_bounds Z z ↔
    (∀ i, Loc (Z i)) ∧ R.sequence_growth_bounds z ∧ R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map (Z i)) (uniform_measure_on_symmetric_interval (z i)) := by
  refine ⟨fun ⟨l, hz, h⟩ => ⟨l (), hz (), ?_⟩, fun ⟨l, hz, h⟩ => ⟨fun _ => l, fun _ => hz, ?_⟩⟩
  · simpa only [divergence_pi_reduction (l () _)] using h
  · simpa only [divergence_pi_reduction (l _)] using h

def joint_entropy_with_auxiliary (R : ultrafilter_growth_data) (Z : indexed_integer_family_abbrev) (z : ℕ → ℝ) (V : τ → indexed_integer_family_abbrev) : Prop :=
  R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω => (Z i ω, fun β => V β i ω)) ((uniform_measure_on_symmetric_interval (z i)).prod (e7_structure.map fun ω β => V β i ω))

theorem indep_implies_joint {Z : indexed_integer_family_abbrev} {z} {V : τ → indexed_integer_family_abbrev} (h : R.equidistribution_bound_probabilistic_independence_bounds Z z) (hi : R.joint_independence Z V) : joint_entropy_with_auxiliary R Z z V := by
  have hs := (equivalence_loc_and_distribution_bound.1 h).2.2
  apply big_o_transitivity_with_nonneg (hi.add hs) (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) (Eventually.of_forall fun i => ?_)
  set is_polynomial_function_analytic_geometry_and_lie_algebra := e7_structure.map fun ω β => V β i ω
  have step := total_variation_triangle_inequality (e7_structure.map fun ω => (Z i ω, fun β => V β i ω)) ((e7_structure.map (Z i)).prod is_polynomial_function_analytic_geometry_and_lie_algebra)
    ((uniform_measure_on_symmetric_interval (z i)).prod is_polynomial_function_analytic_geometry_and_lie_algebra)
  have H_product_rule : trace_sequence ((e7_structure.map (Z i)).prod is_polynomial_function_analytic_geometry_and_lie_algebra) ((uniform_measure_on_symmetric_interval (z i)).prod is_polynomial_function_analytic_geometry_and_lie_algebra) ≤ trace_sequence (e7_structure.map (Z i)) (uniform_measure_on_symmetric_interval (z i)) := by
    simpa using total_variation_prod_leq_sum (e7_structure.map (Z i)) (uniform_measure_on_symmetric_interval (z i)) is_polynomial_function_analytic_geometry_and_lie_algebra is_polynomial_function_analytic_geometry_and_lie_algebra
  exact step.trans (add_le_add le_rfl H_product_rule)

theorem joint_entropy_with_auxiliary.joint_implies_indep {Z : indexed_integer_family_abbrev} {z} {V : τ → indexed_integer_family_abbrev} (h : joint_entropy_with_auxiliary R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.sequence_growth_bounds z) : R.equidistribution_bound_probabilistic_independence_bounds Z z ∧ R.joint_independence Z V := by
  have one_point_weighted_sum_probabilistic_independence_bounds : R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map (Z i)) (uniform_measure_on_symmetric_interval (z i)) := by
    apply big_o_transitivity_with_nonneg h (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) (Eventually.of_forall fun i => ?_)
    have hf := data_processing_inequality_entropy_asymptotic_bounds ((l i).pair_height_add (probabilistic_independence_bounds.Loc.iInf_mem_x fun β => l' β i)) Prod.fst
      ((uniform_measure_on_symmetric_interval (z i)).prod (e7_structure.map fun ω β => V β i ω))
    rw [Measure.map_fst_prod, measure_univ, one_smul] at hf
    exact hf
  refine ⟨equivalence_loc_and_distribution_bound.2 ⟨l, hz, one_point_weighted_sum_probabilistic_independence_bounds⟩, ?_⟩
  apply big_o_transitivity_with_nonneg (h.add one_point_weighted_sum_probabilistic_independence_bounds) (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) (Eventually.of_forall fun i => ?_)
  set is_polynomial_function_analytic_geometry_and_lie_algebra := e7_structure.map fun ω β => V β i ω
  have step := total_variation_triangle_inequality (e7_structure.map fun ω => (Z i ω, fun β => V β i ω)) ((uniform_measure_on_symmetric_interval (z i)).prod is_polynomial_function_analytic_geometry_and_lie_algebra)
    ((e7_structure.map (Z i)).prod is_polynomial_function_analytic_geometry_and_lie_algebra)
  have H_product_rule : trace_sequence ((uniform_measure_on_symmetric_interval (z i)).prod is_polynomial_function_analytic_geometry_and_lie_algebra) ((e7_structure.map (Z i)).prod is_polynomial_function_analytic_geometry_and_lie_algebra) ≤ trace_sequence (e7_structure.map (Z i)) (uniform_measure_on_symmetric_interval (z i)) := by
    rw [divergence_symmetric (e7_structure.map (Z i))]
    simpa using total_variation_prod_leq_sum (uniform_measure_on_symmetric_interval (z i)) (e7_structure.map (Z i)) is_polynomial_function_analytic_geometry_and_lie_algebra is_polynomial_function_analytic_geometry_and_lie_algebra
  exact step.trans (add_le_add le_rfl H_product_rule)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem shift_divergence_bound {Z : saturation_set → ℤ} {V : saturation_set → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    trace_sequence (e7_structure.map fun ω => (Z ω + f (V ω), V ω)) ((uniform_measure_on_symmetric_interval z).prod (e7_structure.map V)) ≤
      trace_sequence (e7_structure.map fun ω => (Z ω, V ω)) ((uniform_measure_on_symmetric_interval z).prod (e7_structure.map V)) +
        (2 * |N| / Real.exp z + e7_structure.real {ω | N < |(f (V ω) : ℝ)|}) := by
  set g : ℤ × β → ℤ × β := fun c => (c.1 + f c.2, c.2)
  have first_map_eq := data_processing_inequality_entropy_asymptotic_bounds (l.pair_height_add l') g ((uniform_measure_on_symmetric_interval z).prod (e7_structure.map V))
  have h_second_in_k0 : trace_sequence (((uniform_measure_on_symmetric_interval z).prod (e7_structure.map V)).map g) ((uniform_measure_on_symmetric_interval z).prod (e7_structure.map V)) ≤
      2 * |N| / Real.exp z + e7_structure.real {ω | N < |(f (V ω) : ℝ)|} := by
    have height_product_bound_height_invariance_and_dependence : ∀ v ∉ {v | N < |(f v : ℝ)|}, trace_sequence ((uniform_measure_on_symmetric_interval z).map fun x => x + f v) (uniform_measure_on_symmetric_interval z) ≤ 2 * |N| / Real.exp z := by
      intro v boolean_component_weight
      have hN : |(f v : ℝ)| ≤ |N| := le_trans (not_lt.1 boolean_component_weight) (le_abs_self N)
      calc _ ≤ _ := transport_shift_bound_measure_minkowski_constructions z (f v)
        _ ≤ _ := by gcongr
    refine (prod_map_swap_bound (uniform_measure_on_symmetric_interval z) (uniform_measure_on_symmetric_interval z) (e7_structure.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
      (ε := 2 * |N| / Real.exp z) (by positivity) height_product_bound_height_invariance_and_dependence).trans (le_of_eq ?_)
    rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_3 l') MeasurableSet.of_discrete]
    rfl
  exact (total_variation_triangle_inequality _ _ _).trans (add_le_add first_map_eq h_second_in_k0)

theorem transform_divergence_bound {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : saturation_set → α} {V : saturation_set → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    trace_sequence (e7_structure.map fun ω => (f (Z ω), V ω)) (p'.prod (e7_structure.map V)) ≤
      trace_sequence (e7_structure.map fun ω => (Z ω, V ω)) (p.prod (e7_structure.map V)) + trace_sequence (p.map f) p' := by
  have first_map_eq := data_processing_inequality_entropy_asymptotic_bounds (l.pair_height_add l') (Prod.map f id) (p.prod (e7_structure.map V))
  have h_second_in_k0 : trace_sequence ((p.prod (e7_structure.map V)).map (Prod.map f id)) (p'.prod (e7_structure.map V)) ≤ trace_sequence (p.map f) p' := by
    rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
    simpa using total_variation_prod_leq_sum (p.map f) p' (e7_structure.map V) (e7_structure.map V)
  exact (total_variation_triangle_inequality _ _ _).trans (add_le_add first_map_eq h_second_in_k0)

theorem division_modulus_divergence_bound {W X : saturation_set → ℤ} {V : saturation_set → β} (lift_p_exists : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) e7_structure) :
    trace_sequence (e7_structure.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) ((product_measure_def x Q).prod (e7_structure.map V)) ≤
      (trace_sequence (e7_structure.map W) (uniform_measure_on_symmetric_interval x) + 2 * Q / Real.exp x) +
        (trace_sequence (e7_structure.map fun ω => (X ω, V ω)) ((uniform_measure_on_symmetric_interval x).prod (e7_structure.map V)) + 2 * Q / Real.exp x) := by
  have := uniform_mod_is_probability (u := Q) (by exact_mod_cast hQ)
  have lq : Loc fun ω => W ω / (Q : ℤ) := lift_p_exists.comp (· / (Q : ℤ))
  have left_right_mul : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).pair_height_add l'
  have hind : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) e7_structure :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have h_final_property := data_processing_inequality_entropy_asymptotic_bounds (lq.pair_height_add left_right_mul) MeasurableEquiv.prodAssoc.symm
    ((uniform_measure_on_symmetric_interval (x - Real.log Q)).prod ((uniform_on_integer_interval Q).prod (e7_structure.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at h_final_property
  apply h_final_property.trans
  rw [show e7_structure.map (probabilistic_independence_bounds.pair_height_add _ _) = _ from hind.map_prod_eq_prod_map_map (loc_implies_measurable_measure_minkowski_constructions_3 lq).aemeasurable
    (loc_implies_measurable_measure_minkowski_constructions_3 left_right_mul).aemeasurable]
  apply (total_variation_prod_leq_sum _ _ _ _).trans
  apply add_le_add
  · exact (total_variation_triangle_inequality _ _ _).trans (add_le_add (data_processing_inequality_entropy_asymptotic_bounds lift_p_exists (· / (Q : ℤ)) _) (transport_div_bound x hQ))
  · exact (transform_divergence_bound l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (transport_mod_uniform_bound x hQ))
end Index

theorem pair_independence_entropy_asymptotic_bounds {X Y : indexed_integer_family_abbrev} {x y} (hX : R.equidistribution_bound_probabilistic_independence_bounds X x) (hY : R.equidistribution_bound_probabilistic_independence_bounds Y y) (h : R.joint_independence X fun _ : Unit => Y) :
    R.indexed_family_independence ![X, Y] ![x, y] := by
  have hc := (indexed_family_independence.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert hc using 1 <;> funext a <;> fin_cases a <;> rfl

end entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds
