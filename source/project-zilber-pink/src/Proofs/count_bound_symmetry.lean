import Proofs.multivariate_witt_bounds
import Proofs.witt_vector_filter_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

namespace over_inductive_step

theorem membership_closed_under_list_operation {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → witt_vector_over_Zp p} {q : forall_D_t_T_o_m_x_R p dep (probabilistic_independence_bounds.positive_valuation_set p) N} (x₀ : boolean_formula (move_type ι V)) (l : List (boolean_formula (move_type ι V)))
    (h0 : q ∈ term_to_submodule p dep N y x₀) (hl : ∀ w ∈ l, q ∈ term_to_submodule p dep N y w) : q ∈ term_to_submodule p dep N y (boolean_formula.supList x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ term_to_submodule p dep N y a ⊓ term_to_submodule p dep N y (boolean_formula.supList x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem count_bound_by_m_plus_one : ∀ t : structure_equiv_lift ι κ Unit s, node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold node_weight_hilbert_nullstellensatz_core
  split <;> omega

theorem coefficient_identity_under_symmetry [Fintype ι] [Fintype κ] (i : Fin s) (y : triplet_structure p (structure_equiv_lift ι κ Unit s) (probabilistic_independence_bounds.positive_valuation_set p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (weighted_ideal_valuation (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.positive_valuation_set p) (m + 1) (prefix_filter_set κ i) y) (-1) m
      (poly_difference_map (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := valuation_on_residual_polynomial (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (K := probabilistic_independence_bounds.positive_valuation_set p) (n := m + 1) (prefix_filter_set κ i)
    y (.inl l : structure_equiv_lift ι κ Unit s) (show m < node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := valuation_on_residual_polynomial (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (K := probabilistic_independence_bounds.positive_valuation_set p) (n := m + 1) (prefix_filter_set κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : structure_equiv_lift ι κ Unit s)
    (show m < node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [witt_vector_filter_evaluation.inl_mem_predecessor_set, witt_vector_filter_evaluation.inr_inr_inr_inl_mem_predecessor_set, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : poly_difference_map (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.positive_valuation_set p) (.inl l) -
          triplet_structure.map (C : probabilistic_independence_bounds.positive_valuation_set p →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s)) y (.inl l)) -
        (teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.positive_valuation_set p) (.inr (.inr (.inr (.inl (i, l))))) -
          triplet_structure.map (C : probabilistic_independence_bounds.positive_valuation_set p →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [poly_difference_map, poly_eval_map, triplet_structure.map, hy]
    abel
  rw [key]
  exact witt_vector_filter_evaluation.filter_add_closed_sub hm hc

theorem evaluation_independent_of_inr_inr_inr [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (majorant_bound_xkt ι n s k + 1)) (l : ι) :
    dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [dual_truncated_witt_component, triplet_structure.main_conclusion_under_induction, truncated_witt_component, node_weight_hilbert_nullstellensatz_core]

end over_inductive_step

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition (norm_set_monotone_membership weight_nonneg_graded_ideal_witt_constructions) in
theorem over_some_property : over_inductive_step := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N _ _ i C A complex_invariance derivative_extension_analytic _ hC hA hN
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
    have hB := witt_vector_filter_evaluation.filter_element_evaluation_dep (over_inductive_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s)) zero_le_one
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_univ (p := p) i) (mem_set_div_grade J hC)
    have hH := witt_vector_filter_evaluation.filter_monomial_evaluation_dep (over_inductive_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s))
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
    have hB := witt_vector_filter_evaluation.filter_element_evaluation_dep (over_inductive_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s)) le_rfl
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_for_predecessor (p := p) hi') (mem_set_div_grade J hC)
    have hH := witt_vector_filter_evaluation.filter_monomial_evaluation_dep (over_inductive_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s))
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
      have hI := witt_vector_filter_evaluation.filter_monomial_unit_evaluation (over_inductive_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s))
        (over_inductive_step.coefficient_identity_under_symmetry (p := p) i _ (over_inductive_step.evaluation_independent_of_inr_inr_inr (m + 1) z ρ pl i g)) hJ'
      have := weighted_ideal_mul_right (weight_nonneg_graded_ideal_witt_constructions _) hI (rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) * A)
      convert this using 1
      ring
    refine ⟨product_in_graded_ideal, ?_⟩
    unfold atom_collection
    refine over_inductive_step.membership_closed_under_list_operation _ _ (existence_special_eigenvector _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact existence_special_eigenvector g

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
