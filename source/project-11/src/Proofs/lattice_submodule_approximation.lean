import Proofs.weighted_solution_construction
import Proofs.filtration_evaluation_bounds
import Proofs.witt_vector_p_adic_bound
import Proofs.weighted_filtration_bound

noncomputable section
namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding
open bounded_height_framework bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)

private theorem membership_in_extended_set_iff {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N} (x₀ : boolean_formula (move_type ι V)) (l : List (boolean_formula
        (move_type ι V))) :
    q ∈ submodule_from_lattice p dep N y (boolean_formula.supList x₀ l) ↔ q ∈ submodule_from_lattice p dep N y x₀ ∧ ∀ w ∈ l, q ∈ submodule_from_lattice p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ submodule_from_lattice p dep N y a ⊓ submodule_from_lattice p dep N y (boolean_formula.supList x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [size_parameter_class]

private theorem monotonicity_of_combinatorial_weight_encoding {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k) → tower_double_exp_bound.entropy_method_data ι κ φ s → ℤ}
    (i : Fin s) :
    submodule_from_lattice p (tower_double_exp_bound.color_assignment ι κ φ n s) N y (tower_double_exp_bound.base_precondition_recursive_bound_estimates κ n i) ≤
        submodule_from_lattice p (tower_double_exp_bound.color_assignment ι κ φ n s) N y (base_precondition_recursive_bound_estimates κ n i) := by
  intro q hq
  unfold tower_double_exp_bound.base_precondition_recursive_bound_estimates at hq
  unfold base_precondition_recursive_bound_estimates
  rw [membership_in_extended_set_iff] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨cast_fin_bound g, by simp, rfl⟩)

theorem auxiliary_approximation_bound_holds : main_step_monomial_case := by
  intro h ι κ φ _ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_34 z ρ u p _ N
      y' hρ hy i B A derivative_extension_analytic h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := tower_double_exp_bound.auxiliary_approximation_bound_holds h ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_34
      z ρ u p N
      y' hρ hy i B A derivative_extension_analytic h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (monotonicity_of_combinatorial_weight_encoding i) _ hA⟩

theorem main_result_23 : main_step_atom_case := by
  intro h ι κ φ _ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_34 z ρ u p _ N
      y' hu hy i f gg E A derivative_extension_analytic h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := tower_double_exp_bound.main_result_23 h ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_34 z ρ u
      p N y'
      hu hy i f gg E A derivative_extension_analytic h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (monotonicity_of_combinatorial_weight_encoding i) _ hA⟩

theorem main_lemma_step_two_holds : main_lemma_step_two := by
  intro h ι κ φ _ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_34 z ρ u p _ N
      y' hy i C A complex_invariance derivative_extension_analytic h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ :=
      tower_double_exp_bound.main_lemma_step_two_holds h ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_34 z ρ u p N
          y' hy i C A complex_invariance derivative_extension_analytic
      h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, monotonicity_of_combinatorial_weight_encoding i hA⟩

end multivariate_polynomial_homogeneous.combinatorial_weight_encoding
