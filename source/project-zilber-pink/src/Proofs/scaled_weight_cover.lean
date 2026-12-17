import Proofs.graded_partial_update
import Proofs.tau_scaled_covering_bound

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller.adjugate_partial_update (log_abs_u_over_J_tendsto_limit_adjugate_partial_update_3 log_const_over_J_tendsto_zero exp_bound_from_log_ratio is_small_and_zero scaled_J_is_small_and_limit_t
  independent_product_vanishing scalar_mult_preserves_adjugate_partial_update)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def scaled_weight_function (R : ultrafilter_growth_data) (τ : ι → ℝ≥0) : seminorm_structure dep → ℕ → ℝ
  | (β, false) => fun i => τ (partition_block.b_matrix_equality_from_gamma β) * R.J i
  | (_, true) => R.log_J_squared

variable {dep} {R : ultrafilter_growth_data} {τ : ι → ℝ≥0} {Z : seminorm_structure dep → indexed_integer_family_abbrev} {y : ι → integer_sequences}

theorem scaled_weight_properties (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : seminorm_structure dep) :
    R.sequence_growth_bounds (scaled_weight_function dep R τ α) ∧ R.weight_function_sieve_bilinear_intersection_axioms (scaled_weight_function dep R τ α) = select_nnreal (fun β => τ (partition_block.b_matrix_equality_from_gamma β)) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [scaled_J_is_small_and_limit_t (hτ (partition_block.b_matrix_equality_from_gamma β)).1 (hτ (partition_block.b_matrix_equality_from_gamma β)).2, is_small_and_zero]

variable (dep) in
theorem exists_weighted_cover (R : ultrafilter_growth_data) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z : seminorm_structure dep → indexed_integer_family_abbrev, R.indexed_family_independence Z (scaled_weight_function dep R τ) := by
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := ultrafilter_growth_data.exists_indep_family_sum_elim (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (scaled_weight_properties (dep := dep) (R := R) hτ α).1
  exact ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩

theorem integer_sequence_satisfies_bound (hτ : ∀ l, 0 < τ l) (y : ι → ℤ) : valid_params_structure R τ fun l => (y l : integer_sequences) := by
  refine fun l => ⟨ultrafilter_growth_data.constant_is_subexponential _, ?_⟩
  exact (ultrafilter_growth_data.ultralimit_unique (log_const_over_J_tendsto_zero (y l))).trans_lt (NNReal.coe_pos.2 (hτ l))

theorem at_zero_holds (hτ : ∀ l, 0 < τ l) : valid_params_structure R τ (0 : ι → integer_sequences) := integer_sequence_satisfies_bound hτ 0

theorem condition_implies_boundedness (hτ : ∀ l, 0 < τ l) {x : ι → integer_sequences} (h : vanishing_condition_transference_main R x) : valid_params_structure R τ x :=
  fun l => ⟨(h l).1, (h l).2.trans_lt (NNReal.coe_pos.2 (hτ l))⟩

theorem integer_coercion_satisfies_strong_condition (y : ι → ℤ) : vanishing_condition_transference_main R fun l => (y l : integer_sequences) :=
  fun l => ⟨ultrafilter_growth_data.constant_is_subexponential _, ultrafilter_growth_data.ultralimit_unique (log_const_over_J_tendsto_zero (y l))⟩

theorem bound_preserved_under_split (hy : valid_params_structure R τ y) {V : seminorm_structure dep → indexed_integer_family_abbrev} (h : R.indexed_family_independence V (scaled_weight_function dep R τ)) (β : partition_block dep) :
    R.indexed_family_independence (row_update_decay.apply_equiv_x (β, false) (β, true) (y (partition_block.b_matrix_equality_from_gamma β)) V) (scaled_weight_function dep R τ) :=
  row_update_decay.row_update_preserves_bound h (by simp) (exp_bound_from_log_ratio (log_abs_u_over_J_tendsto_limit_adjugate_partial_update_3 (hy (partition_block.b_matrix_equality_from_gamma β)).1) (hy (partition_block.b_matrix_equality_from_gamma β)).2)

theorem addition_preserves_covering (h : R.indexed_family_independence Z (scaled_weight_function dep R τ)) (hy : valid_params_structure R τ y) : R.indexed_family_independence (apply_group_element_at_index dep y Z) (scaled_weight_function dep R τ) :=
  induction_on_update (P := fun V => R.indexed_family_independence V (scaled_weight_function dep R τ)) h fun _ β hV => bound_preserved_under_split hy hV β

theorem main_property_preserved_under_iteration {E} (h : R.zmod_equidistribution_main Z E) :
    R.zmod_equidistribution_main (apply_group_element_at_index dep y Z) fun p => apply_group_element_at_index dep (reduce_mod_m_transference_main p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := entropy_asymptotic_bounds.transport_of_eigenvalue_data_via_surjective_maps h (Z' := apply_group_element_at_index dep y Z) (fun p => graded_piece_linear_map (reduce_mod_m_transference_main p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => is_surjective_x _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [graded_piece_linear_map, apply_group_element_at_index, reduce_mod_m_transference_main]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)

variable (dep) in
def weighted_object_construction (Z : seminorm_structure dep → indexed_integer_family_abbrev) (y : ι → integer_sequences) (s t : partition_block dep → ℝ≥0) : W.X := W.K (apply_group_element_at_index dep y Z) (wt dep s t)

variable (dep) in
def weighted_object_from_tau (τ : ι → ℝ≥0) (Z : seminorm_structure dep → indexed_integer_family_abbrev) (y : ι → integer_sequences) : W.X := weighted_object_construction dep W Z y (fun β => τ (partition_block.b_matrix_equality_from_gamma β)) 0

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.indexed_family_independence Z (scaled_weight_function dep R τ))
  (hy : valid_params_structure R τ y)
include hn hd hτ h

section
include hy

theorem morphism_additivity (s s' t t' : partition_block dep → ℝ≥0) :
    weighted_object_construction dep W Z y (s + s') (t + t') = weighted_object_construction dep W Z y s t ⊞ weighted_object_construction dep W Z y s' t' := by
  rw [weighted_object_construction, weight_mult_additive, W.tocone_framework.kernel_additive (.locally_orthogonal_of_pointwise (addition_preserves_covering h hy)), weighted_object_construction, weighted_object_construction]

theorem morphism_smul_homogeneity (ξ : ℝ≥0) (s t : partition_block dep → ℝ≥0) : weighted_object_construction dep W Z y (ξ • s) (ξ • t) = ξ • weighted_object_construction dep W Z y s t := by
  rw [weighted_object_construction, wt_smul_transference_main, W.tocone_framework.kernel_smul (.locally_orthogonal_of_pointwise (addition_preserves_covering h hy)), weighted_object_construction]

theorem morphism_eq_zero_iff {s t : partition_block dep → ℝ≥0} : weighted_object_construction dep W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← wt_eq_zero_iff_transference_main hd]
  refine ⟨module_map_teichmuller.adjugate_partial_update.K_operator_vanishes W.tocone_framework (.locally_orthogonal_of_pointwise (addition_preserves_covering h hy)), fun e => ?_⟩
  rw [weighted_object_construction, e, W.tocone_framework.kernel_zero (.locally_orthogonal_of_pointwise (addition_preserves_covering h hy))]

theorem morphism_y_redundant_when_dominated {s t : partition_block dep → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y (partition_block.b_matrix_equality_from_gamma β) = 0) :
    weighted_object_construction dep W Z y s t = weighted_object_construction dep W Z 0 s t := by
  rw [weighted_object_construction, weighted_object_construction, zero_eq_id]
  refine (induction_on_update (P := fun V => R.indexed_family_independence V (scaled_weight_function dep R τ) ∧ W.K V (wt dep s t) = W.K Z (wt dep s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨bound_preserved_under_split hy hV β, ?_⟩).2
  rw [← e, row_update_decay.apply_equiv_x]
  rcases hst β with le | zero
  · have size := (bound_preserved_under_split hy hV β).sum_satisfies (β, false)
    rw [row_update_decay.apply_equiv_x, Function.update_self] at size
    have := W.entropy_update_invariance V (β, false) (β, true) 1 (y (partition_block.b_matrix_equality_from_gamma β)) (wt dep s t) (by simp) (cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hV).1
      hV.rel_implies_rel (ultrafilter_growth_data.constant_is_subexponential 1) (hy (partition_block.b_matrix_equality_from_gamma β)).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [wt_at_false_tag hd, wt_at_true_tag hd] using monotone_in_t_measure_minkowski_constructions _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem degree_of_morphism (s t : partition_block dep → ℝ≥0) : W.D (weighted_object_construction dep W Z y s t) = fin_sum_inclusion (weighted_object_construction dep W Z y s t) (weighted_object_from_tau dep W τ Z y) := by
  rw [weighted_object_from_tau, weighted_object_construction, weighted_object_construction, wt_equals_composition hd (fun β => τ (partition_block.b_matrix_equality_from_gamma β)) 0]
  refine W.D_eq_of_weighted_construction hn (addition_preserves_covering h hy) _ (fun α => (scaled_weight_properties hτ α).2.symm) fun α j hj => .inl ?_
  rw [wt_equals_composition hd]
  exact ite_eq_right hj.ne'

theorem cross_pairing_vanishes (s t : partition_block dep → ℝ≥0) : fin_sum_inclusion (weighted_object_construction dep W Z y s 0) (weighted_object_construction dep W Z y 0 t) = 0 := by
  rw [weighted_object_construction, weighted_object_construction, W.tocone_framework.kernel_inner_product_formula_indexed_family_kernel (.locally_orthogonal_of_pointwise (addition_preserves_covering h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem tower_top_at_depth_one_transference_main {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (factorial_smul_divided_power : 𝔭.depth R = 1) : W.tocone_framework.Top 𝔭 (weighted_object_from_tau dep W τ Z y) := by
  let e : partition_block dep ↪ seminorm_structure dep := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have height_bind_le := cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise (addition_preserves_covering h hy)
  have off : ∀ p : seminorm_structure dep × Fin R.n, p.1 ∉ Set.range e → wt dep (fun β => τ (partition_block.b_matrix_equality_from_gamma β)) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [weighted_object_from_tau, weighted_object_construction, W.entropy_invariant_under_embedding_reindex _ e _ height_bind_le.1 height_bind_le.2 off, wt_equals_composition hd]
  exact W.top_property_of_construction hn h_intro_var_8 factorial_smul_divided_power ((addition_preserves_covering h hy).comp e) (to_fin_n hd) (t := fun β => τ (partition_block.b_matrix_equality_from_gamma β))
    fun β => ⟨(hτ (partition_block.b_matrix_equality_from_gamma β)).1, (scaled_weight_properties hτ (β, false)).2.symm⟩

omit hτ in
theorem tower_valuation_pairing {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (factorial_smul_divided_power : 0 < 𝔭.depth R) (s s' t t' : partition_block dep → ℝ≥0) :
    W.tocone_framework.dense_subfield_structure_def 𝔭 (weighted_object_construction dep W Z y s t) (weighted_object_construction dep W Z y s' t') :=
  W.tocone_framework.collinearity_of_K_map h_intro_var_8 (.locally_orthogonal_of_pointwise (addition_preserves_covering h hy))
    (W.prime_depth_property_univ hn h_intro_var_8 factorial_smul_divided_power _ _ (addition_preserves_covering h hy) fun _ => trivial) _ _

theorem valuation_equality_at_fin {ϖ : ι} (h1 : dep ϖ = 1) {u : ℕ → ℕ} (hu : (transcendental_witness.fin u).base_change_data R) (hdu : 0 < (transcendental_witness.fin u).depth R)
    (h2 : 2 * (transcendental_witness.fin u).depth R < τ ϖ) (e : y ϖ = ring_hom_agreement_on_vanishing_elements u) {s : partition_block dep → ℝ≥0}
    (hs : ∀ β, s β = if partition_block.b_matrix_equality_from_gamma β = ϖ then 1 else 0) :
    W.ν (.fin u) (weighted_object_construction dep W Z y s 0) = W.ν (.fin u) (weighted_object_construction dep W Z 0 s 0) := by
  have small : R.choice_admissibility (Z (unit_degree_element ϖ h1, true)) := by simpa using scalar_mult_preserves_adjugate_partial_update (h.sum_satisfies (unit_degree_element ϖ h1, true)) 1
  have indep := independent_product_vanishing h (α := (unit_degree_element ϖ h1, false)) (γ := (unit_degree_element ϖ h1, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.nu_invariant_finite_depth hu hdu (o := to_fin_n hd (unit_degree_element ϖ h1)) rfl (h.sum_satisfies (unit_degree_element ϖ h1, false))
    (h2.trans_eq (scaled_weight_properties hτ (unit_degree_element ϖ h1, false)).2.symm) (h.1 (unit_degree_element ϖ h1, true)) indep small
  rw [weighted_object_construction, weighted_object_construction, zero_eq_id, wt_one_eq_degree hd h1 hs, W.tocone_framework.kernel_single_index_decompose (.locally_orthogonal_of_pointwise (addition_preserves_covering h hy)),
    W.tocone_framework.kernel_single_index_decompose (.locally_orthogonal_of_pointwise h)]
  rw [← e] at this
  exact this

end

theorem nu_invariant_y_independence (hs : W.tocone_framework.sieve_parameter_context) {u : ℕ → ℕ} (hu : (transcendental_witness.inf u).base_change_data R) (hdu : (transcendental_witness.inf u).depth R = 1)
    (hy : vanishing_condition_transference_main R y) : W.ν (.inf u) (weighted_object_from_tau dep W τ Z y) = W.ν (.inf u) (weighted_object_from_tau dep W τ Z 0) := by
  have hy' : valid_params_structure R τ y := condition_implies_boundedness (fun l => (hτ l).1) hy
  rw [weighted_object_from_tau, weighted_object_from_tau, weighted_object_construction, weighted_object_construction, zero_eq_id]
  set w := wt dep (n := R.n) (fun β : partition_block dep => τ (partition_block.b_matrix_equality_from_gamma β)) 0 with hw
  refine (induction_on_update (P := fun V => R.indexed_family_independence V (scaled_weight_function dep R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨bound_preserved_under_split hy' hV β, ?_⟩).2
  have one := W.nu_invariant_y_independence hn hs hu hdu (to_fin_n hd β) (hV.sum_satisfies (β, false)) (hτ (partition_block.b_matrix_equality_from_gamma β)).1
    (scaled_weight_properties hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y (partition_block.b_matrix_equality_from_gamma β) i * ·))
    (independent_product_vanishing hV (γ := (β, true)) (by simp) (y (partition_block.b_matrix_equality_from_gamma β)))
    (scaled_element_is_small (hV.sum_satisfies (β, true)) (hy (partition_block.b_matrix_equality_from_gamma β)).1 (hy (partition_block.b_matrix_equality_from_gamma β)).2)
  have all := W.tocone_framework.single_update_distance_squared_bound hu (W.prime_depth_property_univ hn hu (hdu ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (bound_preserved_under_split hy' hV β) w (wt_at_false_tag hd _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, row_update_decay.apply_equiv_x]
  simpa using all

end bounded_height_framework.G
