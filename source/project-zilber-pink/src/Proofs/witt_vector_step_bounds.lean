import Proofs.polynomial_bound_statements
import Proofs.witt_weight_filtration
import Proofs.count_bound_symmetry

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

open bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds.over_base_case_monomial in
theorem main_result_76 [size_bound_class] : over_base_case_monomial := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A derivative_extension_analytic hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (structure_equiv_lift ι κ Unit s)) l, 0 ≤ coefficients_small_mod_p T l := fun T l => by unfold coefficients_small_mod_p; split_ifs <;> norm_num
  rw [← evaluation_commutation_witt_weight_filtration_ideal (s := s) p ρ B, split_algebra_map_by_predicate _ _ A (fun a => base_scale_factor k s * N < degree_2 p (coefficients_small_mod_p (false_bool_finset κ)) a)]
  set G := ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : κ => n) (sum_of_ghost_components κ n p) (monomial B 1) with hG
  set σ := ev (probabilistic_independence_bounds.positive_valuation_set p) (constant_weight_function_witt_weight_filtration_ideal κ n) (ghost_component_map_witt_weight_filtration_ideal (n := n) s p ρ) with hσ
  set y := dual_truncated_witt_component (s := s) (k := k) n z ρ pl with hy
  have total_coeff_degree : ∀ a ∈ G.support, degree_2 p (coefficients_small_mod_p (Finset.univ : Finset (Bool × κ))) a = degree_2 p 1 B := fun a ha => by
    have e1 : degree_2 p (1 : κ → ℝ) B = degree_2 p (coefficients_small_mod_p (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [coefficients_small_mod_p]
    rw [e1, norm_of_multi_index_formula (p := p) (dep := constant_weight_function_witt_weight_filtration_ideal κ n) (n := n) (fun _ => le_rfl) _ a,
      norm_of_multi_index_formula (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, weight_preservation_under_sum p B a ha]
  have product_in_graded_ideal : ∀ S : Finset (spanning_communicator_condition (constant_weight_function_witt_weight_filtration_ideal κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ forall_D_t_T_o_m_x_R p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.positive_valuation_set p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := ev_monomial_in_ideal_bound (s := s) p hn hk ρ hρ a
      rw [total_coeff_degree a (hS ha)] at h1
      have h2 := mem_set_mul_add_grade (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_open_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => base_scale_factor k s * N < degree_2 p (coefficients_small_mod_p (false_bool_finset κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.positive_valuation_set p) (y (.inl ()))
          (coefficients_small_mod_p (special_nodes_set (ι := ι) (φ := Unit) (s := s) κ)) (base_scale_factor k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, weighted_ideal_at_zero]
    refine Submodule.sum_mem _ fun a ha => ?_
    have main_implication_one_holds_number_theoretic_transfer := (Finset.mem_filter.1 ha).2
    have h1 := ev_monomial_in_ideal (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weight_gt_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.positive_valuation_set p)
        (coefficients_small_mod_p (special_nodes_set (ι := ι) (φ := Unit) (s := s) κ)) (base_scale_factor k s * N) :=
      mem_open_superlevel_iff.2 fun b hb => main_implication_one_holds_number_theoretic_transfer.trans_le (mem_closed_superlevel_iff.1 h1 b hb)
    have h3 := mem_set4_mul_add_grade h2 (mem_closed_superlevel_iff.2 fun b _ => weighted_sum_nonneg_graded_ideal_witt_constructions (hω _) b : A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_intro_var_33 : ∀ g : ι → Fin (majorant_bound_xkt ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ base_scale_factor k s * N < degree_2 p (coefficients_small_mod_p (false_bool_finset κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.positive_valuation_set p) (y (.inr (.inr (i, g))))
          (coefficients_small_mod_p (prefix_filter_set (ι := ι) (φ := Unit) κ i)) (2 * base_scale_factor k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := Finset.mem_filter.1 ha
    have hsplit : degree_2 p (coefficients_small_mod_p (Finset.univ : Finset (Bool × κ))) a =
        degree_2 p (coefficients_small_mod_p (false_bool_finset κ)) a + degree_2 p (coefficients_small_mod_p (true_bool_finset κ)) a := by
      rw [← weighted_degree_additive_in_omega]; congr 1; funext quarter_min
      rcases quarter_min with ⟨b, c⟩; cases b <;> simp [coefficients_small_mod_p, false_bool_finset, true_bool_finset]
    have hE : 2 * base_scale_factor k s * N < degree_2 p (coefficients_small_mod_p (true_bool_finset κ)) a := by
      have := total_coeff_degree a imaginary_part_inequality; push Not at main_implication_one_holds_number_theoretic_transfer; linarith
    have h1 := ev_monomial_in_ideal_with_index (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.positive_valuation_set p) (y (.inr (.inr (i, g))))
        (coefficients_small_mod_p (prefix_filter_set (ι := ι) (φ := Unit) κ i)) (2 * base_scale_factor k s * N) :=
      Submodule.mem_comap.2 (mem_open_superlevel_iff.2 fun b hb => hE.trans_le (mem_closed_superlevel_iff.1 h1 b hb))
    have h3 := weighted_ideal_mul_right (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold element_in_term_submodule
  refine ⟨add_mem (product_in_graded_ideal _ (Finset.filter_subset _ _)) (product_in_graded_ideal _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y (atom_collection κ n i) ⊔ term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y (scaled_zeta_value κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, product_in_graded_ideal _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, product_in_graded_ideal _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold atom_collection
  refine membership_closed_under_list_operation p _ N y _ _ (h_intro_var_33 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_intro_var_33 _

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition (norm_set_monotone_membership weight_nonneg_graded_ideal_witt_constructions) in
theorem over_some_property [size_bound_class] : over_inductive_step := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A complex_invariance derivative_extension_analytic _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have pair_shift_succ : pair_shift (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (distance_bound_for_approximants_probabilistic_independence_bounds p (fun _ : ι => m + 1) (probabilistic_independence_bounds.positive_valuation_set p) C).support,
        rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) *
          ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) := by
    rw [← witt_vector_filter_evaluation.witt_inl_evaluation (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← witt_vector_filter_evaluation.witt_decomposition_identity (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      ev_add_eq_sum_D _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [witt_vector_filter_evaluation.witt_inr_inl_evaluation]
  have total_coeff_degree : ∀ J : spanning_communicator_condition (fun _ : ι => m + 1),
      rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) *
        ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance := by
    intro J
    have hB := witt_vector_filter_evaluation.filter_element_evaluation_dep (witt_vector_submodule_bounds.over_inductive_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s)) zero_le_one
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_univ (p := p) i) (mem_set_div_grade J hC)
    have hH := witt_vector_filter_evaluation.filter_monomial_evaluation_dep (witt_vector_submodule_bounds.over_inductive_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s))
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_subset (p := p) Finset.univ i) J 1
    rw [witt_vector_filter_evaluation.witt_inr_inl_evaluation, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition.univ_eq_one] at hB
    rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition.univ_eq_one] at hH
    exact norm_set_monotone_membership (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mem_set_mul_add_grade hB hH)
  have hoff : ∀ J : spanning_communicator_condition (fun _ : ι => m + 1), degree_2 p 1 J ≤ 2 * base_scale_factor k s * N → ∀ i' : Fin s, i' < i →
      rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) *
        ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (coefficients_small_mod_p (prefix_filter_set κ i')) (2 * base_scale_factor k s * N) := by
    intro J left_kernel_of_one_minus_eps i' hi'
    have hB := witt_vector_filter_evaluation.filter_element_evaluation_dep (witt_vector_submodule_bounds.over_inductive_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s)) le_rfl
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_for_predecessor (p := p) hi') (mem_set_div_grade J hC)
    have hH := witt_vector_filter_evaluation.filter_monomial_evaluation_dep (witt_vector_submodule_bounds.over_inductive_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s))
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_subset (p := p) (prefix_filter_set κ i') i) J 1
    rw [witt_vector_filter_evaluation.witt_inr_inl_evaluation] at hB
    exact norm_set_monotone_membership (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact left_kernel_of_one_minus_eps) (mem_set_mul_add_grade hB hH)
  refine ⟨(distance_bound_for_approximants_probabilistic_independence_bounds p (fun _ : ι => m + 1) (probabilistic_independence_bounds.positive_valuation_set p) C).support.filter (fun J => degree_2 p 1 J ≤ 2 * base_scale_factor k s * N),
    fun J left_kernel_of_one_minus_eps => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 left_kernel_of_one_minus_eps).2
    exact ⟨hJ', total_coeff_degree J, hoff J hJ'⟩
  ·
    have hsplit : pair_shift (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (distance_bound_for_approximants_probabilistic_independence_bounds p (fun _ : ι => m + 1) (probabilistic_independence_bounds.positive_valuation_set p) C).support.filter
            (fun J => degree_2 p 1 J ≤ 2 * base_scale_factor k s * N),
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) *
            ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (distance_bound_for_approximants_probabilistic_independence_bounds p (fun _ : ι => m + 1) (probabilistic_independence_bounds.positive_valuation_set p) C).support.filter
            (fun J => ¬ degree_2 p 1 J ≤ 2 * base_scale_factor k s * N),
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) *
            ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A := by
      rw [pair_shift_succ, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (distance_bound_for_approximants_probabilistic_independence_bounds p (fun _ : ι => m + 1) (probabilistic_independence_bounds.positive_valuation_set p) C).support (fun J => degree_2 p 1 J ≤ 2 * base_scale_factor k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have product_in_graded_ideal : ∑ J ∈ (distance_bound_for_approximants_probabilistic_independence_bounds p (fun _ : ι => m + 1) (probabilistic_independence_bounds.positive_valuation_set p) C).support.filter
            (fun J => ¬ degree_2 p 1 J ≤ 2 * base_scale_factor k s * N),
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) *
            ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        forall_D_t_T_o_m_x_R p (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.positive_valuation_set p) N :=
      Submodule.sum_mem _ fun J _ => mem_open_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (mem_set_mul_add_grade (total_coeff_degree J) hA) a ha).trans_lt hN
    have existence_special_eigenvector : ∀ g : ι → Fin (majorant_bound_xkt ι (m + 1) s k + 1),
        ∑ J ∈ (distance_bound_for_approximants_probabilistic_independence_bounds p (fun _ : ι => m + 1) (probabilistic_independence_bounds.positive_valuation_set p) C).support.filter
            (fun J => ¬ degree_2 p 1 J ≤ 2 * base_scale_factor k s * N),
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) *
            ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.positive_valuation_set p) (dual_truncated_witt_component (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (coefficients_small_mod_p (prefix_filter_set κ i)) (2 * base_scale_factor k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J left_kernel_of_one_minus_eps => ?_
      have hJ' : 2 * base_scale_factor k s * N < degree_2 p 1 J := not_le.1 (Finset.mem_filter.1 left_kernel_of_one_minus_eps).2
      have hI := witt_vector_filter_evaluation.filter_monomial_unit_evaluation (witt_vector_submodule_bounds.over_inductive_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s))
        (witt_vector_submodule_bounds.over_inductive_step.coefficient_identity_under_symmetry (p := p) i _ (witt_vector_submodule_bounds.over_inductive_step.evaluation_independent_of_inr_inr_inr (m + 1) z ρ pl i g)) hJ'
      have := weighted_ideal_mul_right (weight_nonneg_graded_ideal_witt_constructions _) hI (rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) * A)
      convert this using 1
      ring
    refine ⟨product_in_graded_ideal, ?_⟩
    unfold atom_collection
    refine witt_vector_submodule_bounds.over_inductive_step.membership_closed_under_list_operation _ _ (existence_special_eigenvector _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact existence_special_eigenvector _

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
