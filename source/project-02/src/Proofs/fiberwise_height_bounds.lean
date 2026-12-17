module
public import Proofs.growth_bound_recurrence
public import Proofs.coefficient_valuation_property
public import Proofs.spectral_sequence_convergence
public import Proofs.polynomial_lifting_pointwise
public import Proofs.bounded_subring_height

@[expose] public section

noncomputable section

open NumberField Module
open bounded_height_framework.height_bound_monomial_system (discr_log_bound_height_bound_monomial_system)

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {J : Ω → ℝ} {d : ℕ} {s : graph_data_with_weight_condition}
  {ψ φ : Type} [Finite ψ] [Finite φ]

theorem cell_solution_data.bounded_height_fiberwise_phi (h_intro_var_48 : main_height_bound_statement_linear_recurrence_and_polynomial_bounds) (hd : ∀ o, finrank ℚ (F o) = d) (left_kernel_of_one_minus_eps : ∀ o, 1 ≤ J o)
    (c : cell_data s φ) (t : cell_solution_data s φ (bounded_subring_linear_recurrence_and_polynomial_bounds F J))
    (ht : ∀ o, (t.pair_data_map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)).validity_conditions_ring_homomorphism_compatibility c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → φ) (b : FinitePlace (F o) → φ), discr_log_bound_height_bound_monomial_system (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.pair_data_map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)).curry_at_pair c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.pair_data_map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)).curry_at_pair c (a v), v z ≤ Real.exp (ρ * J o)) →
      logarithmic_height_sum_diophantine_approximation_framework_2 ((t.pair_data_map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)).summand_weight c) a b < δ * J o := by
  obtain ⟨Z, morphism_evaluation_at_points, hlift⟩ := t.exists_finite_set_lifting
  obtain ⟨t', h_intro_20⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := closure_finite_type morphism_evaluation_at_points
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o).comp (Subring.closure Z).subtype
  have v_le_bound_expr : ∀ o, t.pair_data_map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o) = t'.pair_data_map (T o) := fun o => by
    rw [← h_intro_20, cell_solution_data.map_map_eq_comp]
  have h_analytic_at_7 : t'.validity_conditions_ring_homomorphism_compatibility c :=
    cell_solution_data.validity_conditions_ring_homomorphism_compatibility.t_condition_local_global (bounded_subring_linear_recurrence_and_polynomial_bounds.ring_homomorphism_family_jointly_injective.polynomial_ring_homomorphism_subring _) fun o => by
      rw [← v_le_bound_expr]
      exact ht o
  obtain ⟨ρ, hρ, h_one_le_rho⟩ := adelic_bounded_product_estimate h_intro_var_48 (t'.fiber_finite_v2 c) h_analytic_at_7.component_is_unit
    h_analytic_at_7.coefficient_valuation_property hd T (fun a => bounded_subring_linear_recurrence_and_polynomial_bounds.mem_R_iff_zero.1 a.1.2) left_kernel_of_one_minus_eps hδ
  refine ⟨ρ, hρ, fun o a b h_log_d_le_e hb ha => ?_⟩
  rw [v_le_bound_expr] at hb ha ⊢
  have hm : (t'.pair_data_map (T o)).summand_weight c = fun f => T o (t'.summand_weight c f) := funext (t'.map_component_eq_ring_hom_apply c (T o))
  rw [hm]
  refine h_one_le_rho o a b h_log_d_le_e (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [cell_solution_data.image_2]
    exact ⟨z, hz, rfl⟩
  · rw [cell_solution_data.image_2]
    exact ⟨z, hz, rfl⟩

theorem full_data_linear_recurrence_and_polynomial_bounds.bounded_height_fiberwise_phi (h_intro_var_48 : main_height_bound_statement_linear_recurrence_and_polynomial_bounds) (hT : combined_properties_bundle_structure) (hd : ∀ o, finrank ℚ (F o) = d)
    (left_kernel_of_one_minus_eps : ∀ o, 1 ≤ J o) (c : extended_structure_with_pivot s ψ φ) (t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ (bounded_subring_linear_recurrence_and_polynomial_bounds F J))
    (ht : ∀ o, (t.pair_data_map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)).validity_conditions_ring_homomorphism_compatibility c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → ψ ⊕ φ) (b : FinitePlace (F o) → ψ ⊕ φ),
      discr_log_bound_height_bound_monomial_system (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.pair_data_map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)).curry_at_pair c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.pair_data_map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)).curry_at_pair c (a v), v z ≤ Real.exp (ρ * J o)) →
      logarithmic_height_sum_diophantine_approximation_framework_2 ((t.pair_data_map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)).summand_weight c) a b < δ * J o := by
  obtain ⟨Z, morphism_evaluation_at_points, hlift⟩ := t.exists_finite_set_lifting
  obtain ⟨t', h_intro_20⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := closure_finite_type morphism_evaluation_at_points
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o).comp (Subring.closure Z).subtype
  have v_le_bound_expr : ∀ o, t.pair_data_map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o) = t'.pair_data_map (T o) := fun o => by
    rw [← h_intro_20, full_data_linear_recurrence_and_polynomial_bounds.map_map_eq_comp]
  have h_analytic_at_7 : t'.validity_conditions_ring_homomorphism_compatibility c :=
    full_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.t_condition_local_global (bounded_subring_linear_recurrence_and_polynomial_bounds.ring_homomorphism_family_jointly_injective.polynomial_ring_homomorphism_subring _) fun o => by
      rw [← v_le_bound_expr]
      exact ht o
  obtain ⟨ρ, hρ, h_one_le_rho⟩ := adelic_bounded_product_estimate h_intro_var_48 (t'.fiber_finite_v2 c) h_analytic_at_7.component_is_unit
    (h_analytic_at_7.coefficient_valuation_property hT) hd T (fun a => bounded_subring_linear_recurrence_and_polynomial_bounds.mem_R_iff_zero.1 a.1.2) left_kernel_of_one_minus_eps hδ
  refine ⟨ρ, hρ, fun o a b h_log_d_le_e hb ha => ?_⟩
  rw [v_le_bound_expr] at hb ha ⊢
  have hm : (t'.pair_data_map (T o)).summand_weight c = fun f => T o (t'.summand_weight c f) := funext (t'.map_component_eq_ring_hom_apply c (T o))
  rw [hm]
  refine h_one_le_rho o a b h_log_d_le_e (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [full_data_linear_recurrence_and_polynomial_bounds.image_2]
    exact ⟨z, hz, rfl⟩
  · rw [full_data_linear_recurrence_and_polynomial_bounds.image_2]
    exact ⟨z, hz, rfl⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
