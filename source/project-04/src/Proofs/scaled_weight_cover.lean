import Proofs.graded_partial_update
import Proofs.scaled_tau_covering

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller.adjugate_partial_update (log_abs_u_over_J_tendsto_limit_adjugate_partial_update_2 log_abs_int_over_J_tendsto_zero eventually_J_abs_u_exp_le_exp_tJ and_of_adjugate_partial_update and_of_scaled_J
  independence_of_distinct_coordinates scalar_mul_preserves_adjugate_partial_update)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def scaled_weight_function (R : ultrafilter_growth_data) (τ : ι → ℝ≥0) : dimension_parameters dep → ℕ → ℝ
  | (β, false) => fun i => τ (partition_block.fst_2 β) * R.J i
  | (_, true) => R.log_J_squared

variable {dep} {R : ultrafilter_growth_data} {τ : ι → ℝ≥0} {Z : dimension_parameters dep → indexed_integer_family_abbrev} {y : ι → integer_sequences}

theorem scaled_tau_properties (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : dimension_parameters dep) :
    R.sequence_growth_bounds (scaled_weight_function dep R τ α) ∧ R.S_bound (scaled_weight_function dep R τ α) = select_nnreal (fun β => τ (partition_block.fst_2 β)) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [and_of_scaled_J (hτ (partition_block.fst_2 β)).1 (hτ (partition_block.fst_2 β)).2, and_of_adjugate_partial_update]

variable (dep) in
theorem exists_weighted_cover (R : ultrafilter_growth_data) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z : dimension_parameters dep → indexed_integer_family_abbrev, R.indexed_family_independence Z (scaled_weight_function dep R τ) := by
  obtain ⟨Z, morphism_evaluation_at_points, -⟩ := ultrafilter_growth_data.exists_independent_family_with_extension_property (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (scaled_tau_properties (dep := dep) (R := R) hτ α).1
  exact ⟨Z, morphism_evaluation_at_points⟩

theorem integer_valued_predicate (hτ : ∀ l, 0 < τ l) (y : ι → ℤ) : valid_params_structure R τ fun l => (y l : integer_sequences) := by
  refine fun l => ⟨ultrafilter_growth_data.const_ultrafilter_limit_independence _, ?_⟩
  exact (ultrafilter_growth_data.limit_of_eventually_constant (log_abs_int_over_J_tendsto_zero (y l))).trans_lt (NNReal.coe_pos.2 (hτ l))

theorem at_zero_holds (hτ : ∀ l, 0 < τ l) : valid_params_structure R τ (0 : ι → integer_sequences) := integer_valued_predicate hτ 0

theorem condition_implies_boundedness (hτ : ∀ l, 0 < τ l) {x : ι → integer_sequences} (h : vanishing_condition_transference_main R x) : valid_params_structure R τ x :=
  fun l => ⟨(h l).1, (h l).2.trans_lt (NNReal.coe_pos.2 (hτ l))⟩

theorem integer_coercion_satisfies_strong_condition (y : ι → ℤ) : vanishing_condition_transference_main R fun l => (y l : integer_sequences) :=
  fun l => ⟨ultrafilter_growth_data.const_ultrafilter_limit_independence _, ultrafilter_growth_data.limit_of_eventually_constant (log_abs_int_over_J_tendsto_zero (y l))⟩

theorem pairing_preserves_covering (hy : valid_params_structure R τ y) {V : dimension_parameters dep → indexed_integer_family_abbrev} (h : R.indexed_family_independence V (scaled_weight_function dep R τ)) (β : partition_block dep) :
    R.indexed_family_independence (row_update_decay.upper_unipotent_3x3 (β, false) (β, true) (y (partition_block.fst_2 β)) V) (scaled_weight_function dep R τ) :=
  row_update_decay.decay_preserved_under_row_update h (by simp) (eventually_J_abs_u_exp_le_exp_tJ (log_abs_u_over_J_tendsto_limit_adjugate_partial_update_2 (hy (partition_block.fst_2 β)).1) (hy (partition_block.fst_2 β)).2)

theorem addition_preserves_covering (h : R.indexed_family_independence Z (scaled_weight_function dep R τ)) (hy : valid_params_structure R τ y) : R.indexed_family_independence (derivation_wronskian_property_transfer dep y Z) (scaled_weight_function dep R τ) :=
  induction_on_update (P := fun V => R.indexed_family_independence V (scaled_weight_function dep R τ)) h fun _ β hV => pairing_preserves_covering hy hV β

theorem opaque_predicate_preserved_under_addition {E} (h : R.zmod_equidistribution_main Z E) :
    R.zmod_equidistribution_main (derivation_wronskian_property_transfer dep y Z) fun p => derivation_wronskian_property_transfer dep (reduce_mod_3_and_8 p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := entropy_asymptotic_bounds.transfer_relation_via_surjective_hom h (Z' := derivation_wronskian_property_transfer dep y Z) (fun p => graded_piece_linear_map (reduce_mod_3_and_8 p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => step_additive_hom_surjective _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [graded_piece_linear_map, derivation_wronskian_property_transfer, reduce_mod_3_and_8]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)

variable (dep) in
def weighted_object_construction (Z : dimension_parameters dep → indexed_integer_family_abbrev) (y : ι → integer_sequences) (s t : partition_block dep → ℝ≥0) : W.X := W.K (derivation_wronskian_property_transfer dep y Z) (wt dep s t)

variable (dep) in
def weighted_object_from_tau (τ : ι → ℝ≥0) (Z : dimension_parameters dep → indexed_integer_family_abbrev) (y : ι → integer_sequences) : W.X := weighted_object_construction dep W Z y (fun β => τ (partition_block.fst_2 β)) 0

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.indexed_family_independence Z (scaled_weight_function dep R τ))
  (hy : valid_params_structure R τ y)
include hn hd hτ h

section
include hy

theorem pair_additive (s s' t t' : partition_block dep → ℝ≥0) :
    weighted_object_construction dep W Z y (s + s') (t + t') = weighted_object_construction dep W Z y s t ⊞ weighted_object_construction dep W Z y s' t' := by
  rw [weighted_object_construction, wt_additive_transference_main, W.tocone_framework.K_additive (.is_good_family_intro (addition_preserves_covering h hy)), weighted_object_construction, weighted_object_construction]

theorem homogeneity_of_valuation_sum (ξ : ℝ≥0) (s t : partition_block dep → ℝ≥0) : weighted_object_construction dep W Z y (ξ • s) (ξ • t) = ξ • weighted_object_construction dep W Z y s t := by
  rw [weighted_object_construction, wt_smul_transference_main, W.tocone_framework.K_smul (.is_good_family_intro (addition_preserves_covering h hy)), weighted_object_construction]

theorem pair_eq_zero_iff {s t : partition_block dep → ℝ≥0} : weighted_object_construction dep W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← wt_eq_zero_iff_transference_main hd]
  refine ⟨module_map_teichmuller.adjugate_partial_update.K_vanishes_without_solution W.tocone_framework (.is_good_family_intro (addition_preserves_covering h hy)), fun e => ?_⟩
  rw [weighted_object_construction, e, W.tocone_framework.K_zero_eq_zero (.is_good_family_intro (addition_preserves_covering h hy))]

theorem pair_independent_of_Z_when_dominated {s t : partition_block dep → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y (partition_block.fst_2 β) = 0) :
    weighted_object_construction dep W Z y s t = weighted_object_construction dep W Z 0 s t := by
  rw [weighted_object_construction, weighted_object_construction, zero_eq_id]
  refine (induction_on_update (P := fun V => R.indexed_family_independence V (scaled_weight_function dep R τ) ∧ W.K V (wt dep s t) = W.K Z (wt dep s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨pairing_preserves_covering hy hV β, ?_⟩).2
  rw [← e, row_update_decay.upper_unipotent_3x3]
  rcases hst β with le | zero
  · have size := (pairing_preserves_covering hy hV β).implies_pointwise (β, false)
    rw [row_update_decay.upper_unipotent_3x3, Function.update_self] at size
    have := W.K_update_invariance V (β, false) (β, true) 1 (y (partition_block.fst_2 β)) (wt dep s t) (by simp) (cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro hV).1
      hV.independence_implies (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) (hy (partition_block.fst_2 β)).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [wt_false_case hd, wt_true_case hd] using monotone_in_time _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem derivative_of_valuation_sum (s t : partition_block dep → ℝ≥0) : W.D (weighted_object_construction dep W Z y s t) = inner_product_form (weighted_object_construction dep W Z y s t) (weighted_object_from_tau dep W τ Z y) := by
  rw [weighted_object_from_tau, weighted_object_construction, weighted_object_construction, wt_as hd (fun β => τ (partition_block.fst_2 β)) 0]
  refine W.depth_equals_distance hn (addition_preserves_covering h hy) _ (fun α => (scaled_tau_properties hτ α).2.symm) fun α j hj => .inl ?_
  rw [wt_as hd]
  exact ite_eq_right hj.ne'

theorem cross_pairing_vanishes (s t : partition_block dep → ℝ≥0) : inner_product_form (weighted_object_construction dep W Z y s 0) (weighted_object_construction dep W Z y 0 t) = 0 := by
  rw [weighted_object_construction, weighted_object_construction, W.tocone_framework.K_inner_product_formula (.is_good_family_intro (addition_preserves_covering h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem top_element_at_depth_one {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (factorial_smul_divided_power : 𝔭.depth R = 1) : W.tocone_framework.Top 𝔭 (weighted_object_from_tau dep W τ Z y) := by
  let e : partition_block dep ↪ dimension_parameters dep := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have fg_implies_finite_span := cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro (addition_preserves_covering h hy)
  have off : ∀ p : dimension_parameters dep × Fin R.n, p.1 ∉ Set.range e → wt dep (fun β => τ (partition_block.fst_2 β)) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [weighted_object_from_tau, weighted_object_construction, W.K_embedding_invariance _ e _ fg_implies_finite_span.1 fg_implies_finite_span.2 off, wt_as hd]
  exact W.constructed_element_is_top hn h_intro_var_10 factorial_smul_divided_power ((addition_preserves_covering h hy).comp e) (to_fin_n hd) (t := fun β => τ (partition_block.fst_2 β))
    fun β => ⟨(hτ (partition_block.fst_2 β)).1, (scaled_tau_properties hτ (β, false)).2.symm⟩

omit hτ in
theorem tower_valuation_pairing {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (factorial_smul_divided_power : 0 < 𝔭.depth R) (s s' t t' : partition_block dep → ℝ≥0) :
    W.tocone_framework.dense_subspace_structure 𝔭 (weighted_object_construction dep W Z y s t) (weighted_object_construction dep W Z y s' t') :=
  W.tocone_framework.geodesic_direction_property h_intro_var_10 (.is_good_family_intro (addition_preserves_covering h hy))
    (W.p_adic_property_univ hn h_intro_var_10 factorial_smul_divided_power _ _ (addition_preserves_covering h hy) fun _ => trivial) _ _

theorem valuation_equality_at_fin {ϖ : ι} (h1 : dep ϖ = 1) {u : ℕ → ℕ} (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hdu : 0 < (place_type_measure_minkowski_constructions.fin u).depth R)
    (h2 : 2 * (place_type_measure_minkowski_constructions.fin u).depth R < τ ϖ) (e : y ϖ = card_le_pow_self u) {s : partition_block dep → ℝ≥0}
    (hs : ∀ β, s β = if partition_block.fst_2 β = ϖ then 1 else 0) :
    W.ν (.fin u) (weighted_object_construction dep W Z y s 0) = W.ν (.fin u) (weighted_object_construction dep W Z 0 s 0) := by
  have small : R.choice_admissibility (Z (unit_degree_element ϖ h1, true)) := by simpa using scalar_mul_preserves_adjugate_partial_update (h.implies_pointwise (unit_degree_element ϖ h1, true)) 1
  have indep := independence_of_distinct_coordinates h (α := (unit_degree_element ϖ h1, false)) (γ := (unit_degree_element ϖ h1, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.measure_invariant_under_addition hu hdu (o := to_fin_n hd (unit_degree_element ϖ h1)) rfl (h.implies_pointwise (unit_degree_element ϖ h1, false))
    (h2.trans_eq (scaled_tau_properties hτ (unit_degree_element ϖ h1, false)).2.symm) (h.1 (unit_degree_element ϖ h1, true)) indep small
  rw [weighted_object_construction, weighted_object_construction, zero_eq_id, wt_indicator_computation hd h1 hs, W.tocone_framework.kernel_single_coordinate_decompose (.is_good_family_intro (addition_preserves_covering h hy)),
    W.tocone_framework.kernel_single_coordinate_decompose (.is_good_family_intro h)]
  rw [← e] at this
  exact this

end

theorem nu_invariant_y_independence (hs : W.tocone_framework.ultrafilter_limit_structure_reduction_valuation_roth) {u : ℕ → ℕ} (hu : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R) (hdu : (place_type_measure_minkowski_constructions.inf u).depth R = 1)
    (hy : vanishing_condition_transference_main R y) : W.ν (.inf u) (weighted_object_from_tau dep W τ Z y) = W.ν (.inf u) (weighted_object_from_tau dep W τ Z 0) := by
  have hy' : valid_params_structure R τ y := condition_implies_boundedness (fun l => (hτ l).1) hy
  rw [weighted_object_from_tau, weighted_object_from_tau, weighted_object_construction, weighted_object_construction, zero_eq_id]
  set w := wt dep (n := R.n) (fun β : partition_block dep => τ (partition_block.fst_2 β)) 0 with hw
  refine (induction_on_update (P := fun V => R.indexed_family_independence V (scaled_weight_function dep R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨pairing_preserves_covering hy' hV β, ?_⟩).2
  have one := W.nu_invariant_y_independence hn hs hu hdu (to_fin_n hd β) (hV.implies_pointwise (β, false)) (hτ (partition_block.fst_2 β)).1
    (scaled_tau_properties hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y (partition_block.fst_2 β) i * ·))
    (independence_of_distinct_coordinates hV (γ := (β, true)) (by simp) (y (partition_block.fst_2 β)))
    (scaled_element_is_small (hV.implies_pointwise (β, true)) (hy (partition_block.fst_2 β)).1 (hy (partition_block.fst_2 β)).2)
  have all := W.tocone_framework.update_K_distance_squared_bound hu (W.p_adic_property_univ hn hu (hdu ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (pairing_preserves_covering hy' hV β) w (wt_false_case hd _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, row_update_decay.upper_unipotent_3x3]
  simpa using all

end bounded_height_framework.G
