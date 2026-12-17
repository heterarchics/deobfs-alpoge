module

public import Proofs.modular_pair_convolution

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions (partial_sum_congr_multilinear_form_constructions_3 existence_of_basis_elements_for_disjoint_indices constructed_vector_satisfies_property ultrametric_scalar_mul combined_shift_definition is_implies_measurable)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions (top_apply_eq)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (conjugate_tau busemann_le_dist busemann_nonneg busemann_triangle_ineq inner_W_eq_H busemann_inequality_on_ray)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (busemann_pythagorean_ineq)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

abbrev modular_pair_from_lifted_values (p j a b : ℕ) : saturation_set → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := pair_height_add (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b)

def digit_expansion_pair (p j a b : ℕ) [Fact p.Prime] : saturation_set → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (zmod_pow_equiv_digit_decomposition p (j + 1)) (zmod_pow_equiv_digit_decomposition p (j + 1)) ∘ modular_pair_from_lifted_values p j a b

def filter_element_from_zmod_pair (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j m m' : ℕ) : W.M.F :=
  combined_shift_definition W (pair_index_finset p j 0 1 ∪ pair_index_finset p j m m') (modular_pair_from_lifted_values p j 0 1) (modular_pair_from_lifted_values p j m m')

def filter_element_from_digit_pair (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j m m' : ℕ) : W.M.F :=
  combined_shift_definition W (pair_index_finset p j 0 1 ∪ pair_index_finset p j m m') (digit_expansion_pair p j 0 1) (digit_expansion_pair p j m m')

def shifted_filter_element (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • filter_element_from_zmod_pair W j (2 * i + 2) (2 * i + 3)

def binary_split_indicator (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (j : ℕ) : W.M.F := weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (modular_function_lifted_from_index p j 0) ⊞₂ weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (modular_function_lifted_from_index p j 1)

theorem digit_pair_separated {a b : ℕ} (h : a ≠ b) : field_data (pair_index_finset p j a b) (digit_expansion_pair p j a b) := by
  unfold digit_expansion_pair
  exact (distinct_cosets_dependence_pair h).bijective_linear_mul ((zmod_pow_equiv_digit_decomposition p (j + 1)).bijective.prodMap (zmod_pow_equiv_digit_decomposition p (j + 1)).bijective)

theorem convolution_decomposition_modular_pair_constructions (D : dense_data_structure W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) :
    pair_map_from_product (product_distribution_via_fin D γ) (product_distribution_via_fin D γ') (digit_expansion_pair p j a b) =
      digit_weighted_sum D (j + 1) γ (modular_function_lifted_from_index p j a) ⊞₂ digit_weighted_sum D (j + 1) γ' (modular_function_lifted_from_index p j b) := by
  simp only [pair_map_from_product, product_distribution_via_fin, digit_expansion_pair]
  congr 2 <;> funext ω <;> simp [Function.comp]

omit [Fact p.Prime] in
theorem index_set_subset_coset {a b d : ℕ} (ha : a < d) (hb : b < d) :
    pair_index_finset p j a b ⊆ character_set_range (p ^ (j + 1)) even_embedding d := by
  intro x hx
  simp only [pair_index_finset, character_set_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range] at hx ⊢
  rcases hx with rfl | rfl
  exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]

theorem pairwise_indep_sum {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : saturation_set → Γ} (h : proper_analytic_action_data (pair_height_add e e')) :
    proper_analytic_action_data (pair_height_add (fun ω => e ω + e' ω) e') := by
  have hf : Function.Bijective fun q : Γ × Γ => (q.1 + q.2, q.2) :=
    Function.bijective_iff_has_inverse.2 ⟨fun q => (q.1 - q.2, q.2), fun q => by simp,
        fun q => by simp⟩
  exact bijective_map_preserves_independent h hf

private theorem measurable_pair_function_composition {A B C : Type} {a : saturation_set → A} {b : saturation_set → B} (f : A → B → C) :
    measurable_wrt (fun ω => f (a ω) (b ω)) (pair_height_add a b) :=
  fun _ _ h => congrArg (fun q : A × B => f q.1 q.2) h

private theorem local_independence_implies_measure_property {Z : saturation_set → ZMod (p ^ (j + 1))} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {a b : ℕ} (hab : a ≠ b)
    (h : measurable_wrt Z (pair_height_add (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b))) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j a b) (gamma_condition W Z) :=
  ((W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds).mono h).indep_implies_determined (distinct_cosets_dependence_pair hab).exp_lower_bound_H

private theorem constant_pair_measurable (c c' : ZMod p) (a b : ℕ) :
    measurable_wrt (filter_add_step c c' (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b)) (pair_height_add (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b)) :=
  measurable_pair_function_composition fun x y => (zmod_pow_equiv_digit_decomposition p (j + 1)).symm (c • zmod_pow_equiv_digit_decomposition p (j + 1) x + c' • zmod_pow_equiv_digit_decomposition p (j + 1) y)

private theorem digit_pair_measurable_wrt_zmod_pair (a b : ℕ) : measurable_wrt (digit_expansion_pair p j a b) (modular_pair_from_lifted_values p j a b) := by
  unfold digit_expansion_pair; exact measurable_function_is_renaming _ _

private theorem zmod_pair_measurable_wrt_digit_pair (a b : ℕ) : measurable_wrt (modular_pair_from_lifted_values p j a b) (digit_expansion_pair p j a b) := fun ω ω' h => by
  simpa [digit_expansion_pair] using congrArg (Prod.map (zmod_pow_equiv_digit_decomposition p (j + 1)).symm (zmod_pow_equiv_digit_decomposition p (j + 1)).symm) h

variable [W.IsDense] {d : ℕ} {Ξ h_dense_subspace : W.M.F}

private theorem binary_decomposition_of_operator (D : dense_data_structure W) : gamma_condition W (digit_expansion_pair p j 0 1) =
    digit_weighted_sum D (j + 1) (fun _ => 1) (modular_function_lifted_from_index p j 0) ⊞₂ digit_weighted_sum D (j + 1) (fun _ => 1) (modular_function_lifted_from_index p j 1) := by
  rw [unit_weight_recovers_W (coset_membership_single_index 0).equiv_extension_preserves_injectivity, unit_weight_recovers_W (coset_membership_single_index 1).equiv_extension_preserves_injectivity,
    ← ((coset_membership_single_index 0).indep_2 (coset_membership_single_index 1)
      (Finset.disjoint_singleton.2 (encoding_injective_modular_pair_constructions.not.2 zero_ne_one)) |> indep_pair_map_add_and_orthogonal).1]
  exact W_eq_of_mutual_equiv (digit_pair_measurable_wrt_zmod_pair 0 1) (zmod_pair_measurable_wrt_digit_pair 0 1)

theorem dense_subfield_structure_def.coprimality_of_distinct_indices (R : dense_subfield_structure_def W j d Ξ h_dense_subspace) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (gamma_condition W (filter_add_step 1 1 (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b))) := by
  obtain ⟨D⟩ := dirichlet_data_nonempty (W := W)
  have hU : proper_analytic_action_data (filter_add_step (1 : ZMod p) 1 (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b)) :=
    (pair_independence_from_joint (linear_comb_independence one_ne_zero 1 (distinct_cosets_dependence_pair hab).equiv_extension_preserves_injectivity)).1
  have h := R.distribution_concentration_property D (fun _ => 1) (fun _ => measurable_bdd_above_on_Ico.const 1) _ hU fun i hi => by
    rw [digit_of_linear_combination 1 1 _ _ hi]
    intro ω ω' h
    have ha' := congrFun h ⟨a, ha⟩
    have hb' := congrFun h ⟨b, hb⟩
    simp only at ha' hb'
    simp [ha', hb']
  rwa [unit_weight_recovers_W hU] at h

omit [W.IsDense] in
theorem dense_subfield_structure_def.coprimality_of_weighted_element (R : dense_subfield_structure_def W j d Ξ h_dense_subspace) (D : dense_data_structure W) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) {a : ℕ}
    (ha : a < d) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (digit_weighted_sum D (j + 1) γ (modular_function_lifted_from_index p j a)) := by
  refine R.distribution_concentration_property D γ hγ _ (coset_membership_single_index a).equiv_extension_preserves_injectivity fun i _ ω ω' h => ?_
  have := congrFun h ⟨a, ha⟩
  simpa using this

theorem dense_subfield_structure_def.pair_sum_coprimality (R : dense_subfield_structure_def W j d Ξ h_dense_subspace) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d)
    (hab : a ≠ b) :
    witt_congruence_pair Ξ (gamma_condition W fun ω => modular_function_lifted_from_index p j a ω + modular_function_lifted_from_index p j b ω) (gamma_condition W (filter_add_step 1 1 (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b))) := by
  have hU := (distinct_cosets_dependence_pair (p := p) (j := j) hab).equiv_extension_preserves_injectivity
  have hP : proper_analytic_action_data (filter_add_step (1 : ZMod p) 1 (modular_function_lifted_from_index p j a) (modular_function_lifted_from_index p j b)) :=
      (pair_independence_from_joint (linear_comb_independence one_ne_zero 1 hU)).1
  have hS : proper_analytic_action_data fun ω => modular_function_lifted_from_index p j a ω + modular_function_lifted_from_index p j b ω := (pair_independence_from_joint (pairwise_indep_sum hU)).1
  unfold witt_congruence_pair
  rw [R.two a ha b hb hab _ _ (local_independence_implies_measure_property hS.1 hab (measurable_pair_function_composition (· + ·)))
    (local_independence_implies_measure_property hP.1 hab (constant_pair_measurable 1 1 a b))]
  exact sum_convolution_bound hp hU

theorem dense_subfield_structure_def.shift_preserves_structure (R : dense_subfield_structure_def W j d Ξ h_dense_subspace) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m')
    (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 1) u) (hb : stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 1) b) (bound_composed : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace b)
    (Z_satisfies_relation : witt_congruence_pair (binary_split_indicator W j) u b) (θ : ℝ≥0) :
    witt_congruence_pair Ξ (u ⊞₂ θ • filter_element_from_zmod_pair W j m m') (b ⊞₂ θ • filter_element_from_digit_pair W j m m') ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (b ⊞₂ θ • filter_element_from_digit_pair W j m m') := by
  obtain ⟨module_hom, h_witness_96, hmm⟩ := hm
  obtain ⟨h_half_dim, h_hd_destruct⟩ := hd
  have d0 : 0 < d := by omega
  have d1 : 1 < d := by omega
  have hIJ : Disjoint (pair_index_finset p j 0 1) (pair_index_finset p j m m') := cosets_disjoint (by omega)
  have khatri_rao_transpose : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (indexed_module_construction W (pair_index_finset p j 0 1 ∪ pair_index_finset p j m m')) :=
    R.neg _ (Finset.union_subset (index_set_subset_coset d0 d1) (index_set_subset_coset h_half_dim h_hd_destruct))
  have bounded_degree_property_approximation_growth_bounds := relation_set_nonempty R.weight_inverse_exists
  have i0 := (distinct_cosets_dependence_pair (p := p) (j := j) (show 0 ≠ m by omega)).indep_2
      (distinct_cosets_dependence_pair (show 1 ≠ m' by omega))
    (cosets_disjoint (by omega))
  have algebra_map_to_quotient : Indep (fun ω => modular_function_lifted_from_index p j 0 ω + modular_function_lifted_from_index p j m ω) (fun ω => modular_function_lifted_from_index p j 1 ω + modular_function_lifted_from_index p j m' ω) :=
    i0.mono (measurable_pair_function_composition (· + ·)) (measurable_pair_function_composition (· + ·))
  have fintype_instance : Indep (filter_add_step (1 : ZMod p) 1 (modular_function_lifted_from_index p j 0) (modular_function_lifted_from_index p j m))
      (filter_add_step (1 : ZMod p) 1 (modular_function_lifted_from_index p j 1) (modular_function_lifted_from_index p j m')) :=
    i0.mono (constant_pair_measurable 1 1 0 m) (constant_pair_measurable 1 1 1 m')
  have C_times_plus_T_pow : gamma_condition W (fun ω => modular_pair_from_lifted_values p j 0 1 ω + modular_pair_from_lifted_values p j m m' ω) =
      gamma_condition W (fun ω => modular_function_lifted_from_index p j 0 ω + modular_function_lifted_from_index p j m ω) ⊞₂ gamma_condition W (fun ω => modular_function_lifted_from_index p j 1 ω + modular_function_lifted_from_index p j m' ω) :=
    (indep_pair_map_add_and_orthogonal algebra_map_to_quotient).1
  have def_adjoint_commutator : gamma_condition W (fun ω => digit_expansion_pair p j 0 1 ω + digit_expansion_pair p j m m' ω) =
      gamma_condition W (filter_add_step (1 : ZMod p) 1 (modular_function_lifted_from_index p j 0) (modular_function_lifted_from_index p j m)) ⊞₂
        gamma_condition W (filter_add_step (1 : ZMod p) 1 (modular_function_lifted_from_index p j 1) (modular_function_lifted_from_index p j m')) := by
    rw [← (indep_pair_map_add_and_orthogonal fintype_instance).1]
    refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;>
      [have e := congrArg (Prod.map (zmod_pow_equiv_digit_decomposition p (j + 1)) (zmod_pow_equiv_digit_decomposition p (j + 1))) h;
        have e := congrArg (Prod.map (zmod_pow_equiv_digit_decomposition p (j + 1)).symm (zmod_pow_equiv_digit_decomposition p (j + 1)).symm) h] <;>
      exact Prod.ext (by simpa [filter_add_step, digit_expansion_pair] using congrArg Prod.fst e)
        (by simpa [filter_add_step, digit_expansion_pair] using congrArg Prod.snd e)
  have local_system_index_fintype : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (gamma_condition W (fun ω => digit_expansion_pair p j 0 1 ω + digit_expansion_pair p j m m' ω)) :=
    def_adjoint_commutator ▸ bounded_degree_property_approximation_growth_bounds.box _ (R.coprimality_of_distinct_indices d0 h_half_dim (by omega)) _ (R.coprimality_of_distinct_indices d1 h_hd_destruct (by omega))
  have h_finite_place_log : witt_congruence_pair Ξ (gamma_condition W (fun ω => modular_pair_from_lifted_values p j 0 1 ω + modular_pair_from_lifted_values p j m m' ω))
      (gamma_condition W (fun ω => digit_expansion_pair p j 0 1 ω + digit_expansion_pair p j m m' ω)) := by
    rw [C_times_plus_T_pow, def_adjoint_commutator]
    refine (busemann_parallel_dist_comparison R.weight_inverse_exists (R.coprimality_of_distinct_indices d0 h_half_dim (by omega)) (R.coprimality_of_distinct_indices d1 h_hd_destruct (by omega))
      (R.pair_sum_coprimality hp d0 h_half_dim (by omega)) (R.pair_sum_coprimality hp d1 h_hd_destruct (by omega))).2 (le_of_eq ?_)
    rw [(indep_pair_map_add_and_orthogonal algebra_map_to_quotient).2, (indep_pair_map_add_and_orthogonal fintype_instance).2]
  have hI := distinct_cosets_dependence_pair (p := p) (j := j) zero_ne_one
  have unit_inverse_in_group := hI.pair_height_add (distinct_cosets_dependence_pair hmm) hIJ
  have h_loc_product_finite : ∀ {Γ : Type} {Z : saturation_set → Γ}, Loc Z →
      measurable_wrt Z (pair_height_add (modular_pair_from_lifted_values p j 0 1) (modular_pair_from_lifted_values p j m m')) →
      fin_sum_inclusion (gamma_condition W Z) (indexed_module_construction W (pair_index_finset p j 0 1 ∪ pair_index_finset p j m m')) = -p_adic_norm_formula (gamma_condition W Z) ^ 2 := by
    intro Γ Z one_point_weighted_sum_probabilistic_independence_bounds hf
    have hon : (partition_block.image_finset_under_embedding_dense_module_evaluation (pair_index_finset p j 0 1 ∪ pair_index_finset p j m m')).is_pull_family (gamma_condition W Z) :=
      is_implies_measurable unit_inverse_in_group.is ((W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds).mono hf)
    have := top_apply_eq hon
    rw [unit_inverse_in_group.is.top (W := W), carrier_eq] at this
    rw [norm_sq_W_eq_H (W := W) one_point_weighted_sum_probabilistic_independence_bounds, ← inner_W_eq_H (W := W) unit_inverse_in_group.equiv_extension_preserves_injectivity.1 hf]
    unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at this
    linarith [normed_smul_metric_space.hermitian_trace_form_symmetric (gamma_condition W Z) (indexed_module_construction W (pair_index_finset p j 0 1 ∪ pair_index_finset p j m m')),
      normed_smul_metric_space.hermitian_trace_form_symmetric (gamma_condition W Z) (gamma_condition W (pair_height_add (modular_pair_from_lifted_values p j 0 1) (modular_pair_from_lifted_values p j m m')))]
  have phi_one_is_lift : Loc fun ω => modular_pair_from_lifted_values p j 0 1 ω + modular_pair_from_lifted_values p j m m' ω := unit_inverse_in_group.equiv_extension_preserves_injectivity.1.pair_relation_base (measurable_pair_function_composition (· + ·))
  have weighted_derivative_combination : measurable_wrt (fun ω => digit_expansion_pair p j 0 1 ω + digit_expansion_pair p j m m' ω) (pair_height_add (modular_pair_from_lifted_values p j 0 1) (modular_pair_from_lifted_values p j m m')) :=
    measurable_pair_function_composition fun x y =>
      Prod.map (zmod_pow_equiv_digit_decomposition p (j + 1)) (zmod_pow_equiv_digit_decomposition p (j + 1)) x + Prod.map (zmod_pow_equiv_digit_decomposition p (j + 1)) (zmod_pow_equiv_digit_decomposition p (j + 1)) y
  have z_j_not_in_T : witt_congruence_pair Ξ (filter_element_from_zmod_pair W j m m') (filter_element_from_digit_pair W j m m') := by
    refine (busemann_parallel_dist_comparison R.weight_inverse_exists local_system_index_fintype khatri_rao_transpose h_finite_place_log (relation_reflexivity_modular_pair_constructions _ _)).2 (le_of_eq ?_)
    rw [h_loc_product_finite (unit_inverse_in_group.equiv_extension_preserves_injectivity.1.pair_relation_base weighted_derivative_combination) weighted_derivative_combination, h_loc_product_finite phi_one_is_lift (measurable_pair_function_composition (· + ·)), h_finite_place_log.measure_m_equals_opaque_constant.2.1]
  have orthogonality_all_levels : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (filter_element_from_digit_pair W j m m') := bounded_degree_property_approximation_growth_bounds.box _ local_system_index_fintype _ khatri_rao_transpose
  have aux_bound_height_house : witt_congruence_pair Ξ u b := by
    unfold witt_congruence_pair; rwa [R.two 0 d0 1 d1 zero_ne_one u b (hu.indep_implies_determined hI.exp_lower_bound_H) (hb.indep_implies_determined hI.exp_lower_bound_H)]
  have h_path_invariant : gamma_condition W (digit_expansion_pair p j 0 1) = gamma_condition W (modular_pair_from_lifted_values p j 0 1) := W_eq_of_mutual_equiv (digit_pair_measurable_wrt_zmod_pair 0 1) (zmod_pair_measurable_wrt_digit_pair 0 1)
  have h_orthogonality_all_levels : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (gamma_condition W (modular_pair_from_lifted_values p j 0 1)) := by
    obtain ⟨D⟩ := dirichlet_data_nonempty (W := W)
    rw [← h_path_invariant, binary_decomposition_of_operator D]
    exact bounded_degree_property_approximation_growth_bounds.box _ (R.coprimality_of_weighted_element D (fun _ => measurable_bdd_above_on_Ico.const 1) d0) _
        (R.coprimality_of_weighted_element D (fun _ => measurable_bdd_above_on_Ico.const 1) d1)
  have h_inner_product_invariant := busemann_inequality_on_ray R.weight_inverse_exists bound_composed h_orthogonality_all_levels (x := u)
  rw [show shifted_distance_infimum Ξ u b = 0 from aux_bound_height_house, zero_mul, add_zero] at h_inner_product_invariant
  obtain ⟨B, hB, h_polarization⟩ := (existence_of_basis_elements_for_disjoint_indices (W := W) hI (distinct_cosets_dependence_pair hmm) hIJ).1
  obtain ⟨B', hB', existence_b_result⟩ := (existence_of_basis_elements_for_disjoint_indices (W := W) (digit_pair_separated zero_ne_one) (digit_pair_separated hmm) hIJ).1
  have h_derivative_2 : stabilizer_of_coloring (digit_expansion_pair p j 0 1) b := hb.mono (zmod_pair_measurable_wrt_digit_pair 0 1)
  have pu := top_apply_eq (is_implies_measurable hB hu)
  have pb := top_apply_eq (is_implies_measurable hB' h_derivative_2)
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at pu pb
  rw [hB.top, h_polarization] at pu
  rw [hB'.top, existence_b_result, h_path_invariant] at pb
  refine ⟨(busemann_parallel_dist_comparison R.weight_inverse_exists bound_composed (bounded_degree_property_approximation_growth_bounds.smul θ _ orthogonality_all_levels) aux_bound_height_house (ultrametric_scalar_mul z_j_not_in_T θ)).2 ?_,
    bounded_degree_property_approximation_growth_bounds.box _ bound_composed _ (bounded_degree_property_approximation_growth_bounds.smul θ _ orthogonality_all_levels)⟩
  rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.inner_smul_right_normed_cone_structure]
  exact mul_le_mul_of_nonneg_left (by unfold filter_element_from_zmod_pair filter_element_from_digit_pair; linarith) θ.coe_nonneg

omit [W.IsDense] in
theorem measure_concentration_on_union {u : W.M.F} (hu : stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j 0 1 ∪ pair_index_finset p j (2 * i + 2) (2 * i + 3)) (shifted_filter_element j θ u i) := by
  have C := (indexed_fixed_set_nonempty_closed (X := W.M.F) (pair_index_finset p j 0 1 ∪ pair_index_finset p j (2 * i + 2) (2 * i + 3))).1
  exact C.box _ ((hu.indep_implies_determined (distinct_cosets_dependence_pair (by omega)).exp_lower_bound_H).mono Finset.subset_union_left) _
    (C.smul θ _ (constructed_vector_satisfies_property (distinct_cosets_dependence_pair (by omega)) (distinct_cosets_dependence_pair (by omega))
      (cosets_disjoint (by omega))))

theorem approximation_bound_with_error (D : dense_data_structure W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i))
    (hγ' : ∀ i, measurable_bdd_above_on_Ico p (γ' i)) (θ : ℝ≥0) {u ξ : W.M.F} (hu : stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 1) u)
    (Z_satisfies_relation : witt_congruence_pair (binary_split_indicator W j) u (digit_weighted_sum D (j + 1) γ (modular_function_lifted_from_index p j 0) ⊞₂ digit_weighted_sum D (j + 1) γ' (modular_function_lifted_from_index p j 1)))
    (hξ : ξ = digit_weighted_sum D (j + 1) (γ - fun _ _ => θ) (modular_function_lifted_from_index p j 0) ⊞₂
      digit_weighted_sum D (j + 1) (γ' - fun _ _ => θ) (modular_function_lifted_from_index p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧
      p_adic_norm_formula (conjugate_tau (fun i => shifted_filter_element j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ p_adic_norm_formula ξ ^ 2 + C / (N + 1) ∧
      ∀ x, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j 0 1) x →
        shifted_distance_infimum (binary_split_indicator W j) x ξ ≤ dist x (conjugate_tau (fun i => shifted_filter_element j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have mem_pow_mul_E := digit_pair_separated (p := p) (j := j) zero_ne_one
  have hU := (distinct_cosets_dependence_pair (p := p) (j := j) zero_ne_one).equiv_extension_preserves_injectivity
  have hs : ∀ {g : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bdd_above_on_Ico p (g i)) →
      (∀ i, measurable_bdd_above_on_Ico p ((g - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i)) ∧
        ∀ i, measurable_bdd_above_on_Ico p ((g ⊓ fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun h => ⟨fun i => (h i).sub_2 measurable_const, fun i => (h i).min measurable_const⟩
  obtain ⟨hα, hβ⟩ := hs hγ
  obtain ⟨hα', hβ'⟩ := hs hγ'
  have h1 : ∀ i, measurable_bdd_above_on_Ico p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => measurable_bdd_above_on_Ico.const 1
  have number_field_height_bounds_2 := (product_distribution_min_max_decomposition (n := j + 1) D hγ θ).pair_map_from_product (product_distribution_min_max_decomposition (n := j + 1) D hγ' θ)
  have norm_sum_eq_m := convolution_decomposition_modular_pair_constructions (j := j) D (γ ⊓ fun _ _ => θ) (γ' ⊓ fun _ _ => θ) 0 1
  set algebraic_structure_data_centralizer_adjoin_approximation := pair_map_from_product (product_distribution_via_fin (n := j + 1) D (γ ⊓ fun _ _ => θ)) (product_distribution_via_fin D (γ' ⊓ fun _ _ => θ)) with h_eval_eq_zero
  have hb : digit_weighted_sum D (j + 1) γ (modular_function_lifted_from_index p j 0) ⊞₂ digit_weighted_sum D (j + 1) γ' (modular_function_lifted_from_index p j 1) =
      ξ ⊞₂ algebraic_structure_data_centralizer_adjoin_approximation (digit_expansion_pair p j 0 1) := by
    rw [hξ, norm_sum_eq_m, ← (product_distribution_additive_split D hα hα' hβ hβ' hU).1]
    congr 2 <;> funext i μ <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply] <;>
      [rcases le_total (γ i μ) θ with h | h; rcases le_total (γ' i μ) θ with h | h] <;>
          simp [h, tsub_add_cancel_of_le, tsub_eq_zero_of_le]
  have h_fixed_point_2 : stabilizer_of_coloring (digit_expansion_pair p j 0 1) ξ := by
    rw [hξ, ← convolution_decomposition_modular_pair_constructions]
    exact equivalence_preserved_under_convolution (product_distribution_is_valid D hα).eqv (product_distribution_is_valid D hα').eqv mem_pow_mul_E.equiv_extension_preserves_injectivity
  have hip : θ * fin_sum_inclusion ξ (gamma_condition W (digit_expansion_pair p j 0 1)) ≤ fin_sum_inclusion ξ (algebraic_structure_data_centralizer_adjoin_approximation (digit_expansion_pair p j 0 1)) := by
    rw [binary_decomposition_of_operator D, norm_sum_eq_m, hξ, (product_distribution_additive_split D hα hα' h1 h1 hU).2, (product_distribution_additive_split D hα hα' hβ hβ' hU).2,
      (weight_family_linearity hα h1 0 (coset_membership_single_index 0).equiv_extension_preserves_injectivity).2.2, (weight_family_linearity hα' h1 0 (coset_membership_single_index 1).equiv_extension_preserves_injectivity).2.2,
      (weight_family_linearity hα hβ 0 (coset_membership_single_index 0).equiv_extension_preserves_injectivity).2.2, (weight_family_linearity hα' hβ' 0 (coset_membership_single_index 1).equiv_extension_preserves_injectivity).2.2]
    apply le_of_eq
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
        rw [← MeasureTheory.integral_const_mul] <;>
      congr 1 <;> funext μ <;> simp only [Pi.sub_apply, Pi.inf_apply]
    all_goals
      rcases le_total (γ i μ) θ with h | h <;> rcases le_total (γ' i μ) θ with h' | h' <;>
        simp [tsub_eq_zero_of_le, h, h', mul_comm]
  refine ⟨p_adic_norm_formula (pair_map_from_product (product_distribution_via_fin (n := j + 1) D ((fun _ _ => θ) - γ)) (product_distribution_via_fin D ((fun _ _ => θ) - γ'))
      (digit_expansion_pair p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, h_dense_subspace, R⟩ := dense_subfield_exists W j (2 * (m + N) + 4)
  have B := number_field_height_bounds_2.conjugate_tau mem_pow_mul_E (J := fun i => pair_index_finset p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (w := fun i => digit_expansion_pair p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (fun i => digit_pair_separated (by omega))
    (fun i => cosets_disjoint (by omega)) (fun i i' h => cosets_disjoint (by omega)) h_fixed_point_2 hip N
  have bound_composed : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (ξ ⊞₂ algebraic_structure_data_centralizer_adjoin_approximation (digit_expansion_pair p j 0 1)) :=
    hb ▸ (relation_set_nonempty R.weight_inverse_exists).box _ (R.coprimality_of_weighted_element D hγ (by omega)) _ (R.coprimality_of_weighted_element D hγ' (by omega))
  have hbf : stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 1) (ξ ⊞₂ algebraic_structure_data_centralizer_adjoin_approximation (digit_expansion_pair p j 0 1)) := by
    rw [← hb, ← convolution_decomposition_modular_pair_constructions]
    exact (equivalence_preserved_under_convolution (product_distribution_is_valid D hγ).eqv (product_distribution_is_valid D hγ').eqv mem_pow_mul_E.equiv_extension_preserves_injectivity).mono (digit_pair_measurable_wrt_zmod_pair 0 1)
  have approximation_by_root_set : witt_congruence_pair (binary_split_indicator W j) u (ξ ⊞₂ algebraic_structure_data_centralizer_adjoin_approximation (digit_expansion_pair p j 0 1)) := hb ▸ Z_satisfies_relation
  let y : ℕ → W.M.F := fun i => if i ≤ N then (ξ ⊞₂ algebraic_structure_data_centralizer_adjoin_approximation (digit_expansion_pair p j 0 1)) ⊞₂ θ • combined_shift_definition W (pair_index_finset p j 0 1 ∪
    pair_index_finset p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (digit_expansion_pair p j 0 1)
      (digit_expansion_pair p j (2 * (m + i) + 2) (2 * (m + i) + 3)) else 0
  let x : ℕ → W.M.F := fun i => if i ≤ N then shifted_filter_element j θ u (m + i) else 0
  have hxy : ∀ i, witt_congruence_pair Ξ (x i) (y i) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (y i) := fun i => by
    by_cases hi : i ≤ N
    · simp only [x, y, if_pos hi]
      exact R.shift_preserves_structure hp ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ hu hbf bound_composed approximation_by_root_set θ
    · simp only [x, y, if_neg hi]
      exact ⟨relation_reflexivity_modular_pair_constructions _ _, (relation_set_nonempty R.weight_inverse_exists).zero⟩
  have m_def_7 := busemann_pythagorean_ineq R.weight_inverse_exists (fun i => (hxy i).2) (fun i => (hxy i).1) N
  have ex : conjugate_tau x N = conjugate_tau (fun i => shifted_filter_element j θ u (m + i)) N := partial_sum_congr_multilinear_form_constructions_3 fun i hi => if_pos hi
  have eval_mv_poly_map := partial_sum_congr_multilinear_form_constructions_3 (u := y) (N := N) fun i hi => if_pos hi
  rw [ex] at m_def_7
  rw [← eval_mv_poly_map] at B
  refine ⟨shifted_distance_infimum Ξ (conjugate_tau (fun i => shifted_filter_element j θ u (m + i)) N) (conjugate_tau y N), busemann_nonneg _ _ _,
    by nlinarith [B.1, m_def_7], ?_⟩
  intro z hz
  have h_valuation_cond : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_index_finset p j 0 1) ξ := h_fixed_point_2.indep_implies_determined mem_pow_mul_E.exp_lower_bound_H
  have e2 : shifted_distance_infimum (binary_split_indicator W j) z ξ = shifted_distance_infimum Ξ z ξ :=
    (R.two 0 (by omega) 1 (by omega) zero_ne_one z ξ hz h_valuation_cond).symm
  have implies_four_properties := Real.abs_le_sqrt B.2
  rw [abs_of_nonneg dist_nonneg] at implies_four_properties
  linarith [busemann_triangle_ineq Ξ z (conjugate_tau (fun i => shifted_filter_element j θ u (m + i)) N) ξ,
    busemann_triangle_ineq Ξ (conjugate_tau (fun i => shifted_filter_element j θ u (m + i)) N) (conjugate_tau y N) ξ,
    busemann_le_dist Ξ z (conjugate_tau (fun i => shifted_filter_element j θ u (m + i)) N), busemann_le_dist Ξ (conjugate_tau y N) ξ]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
