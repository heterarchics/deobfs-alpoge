import Proofs.parametrization_transfer
import Proofs.ideal_membership_bounds_2

noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)

theorem membership_in_intersection {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N} (x₀ : boolean_formula (move_type ι V)) (l : List (boolean_formula (move_type ι V))) :
    q ∈ submodule_from_lattice p dep N y (boolean_formula.supList x₀ l) ↔ q ∈ submodule_from_lattice p dep N y x₀ ∧ ∀ w ∈ l, q ∈ submodule_from_lattice p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ submodule_from_lattice p dep N y a ⊓ submodule_from_lattice p dep N y (boolean_formula.supList x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [size_bound_class]

theorem monotonicity_transcendence_size_parameter {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ} (i : Fin s) :
    submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y (hilbert_nullstellensatz_core.atom_collection κ n i) ≤ submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y (atom_collection κ n i) := by
  intro q hq
  unfold hilbert_nullstellensatz_core.atom_collection at hq
  unfold atom_collection
  rw [membership_in_intersection] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨cast_to_smaller_fin g, by simp, rfl⟩)

theorem monomial_case_bound_proved : monomial_case_bound := by
  intro h ι κ φ _ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_146 z ρ u p _ N y' hρ hy i B A derivative_extension_analytic h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := field_extension_data.monomial_case_bound_proved h ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_146 z ρ u p N y' hρ hy i B A derivative_extension_analytic h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (monotonicity_transcendence_size_parameter i) _ hA⟩

theorem atom_power_case_bound_main : atom_power_case_bound := by
  intro h ι κ φ _ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_146 z ρ u p _ N y' hu hy i f gg E A derivative_extension_analytic h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := field_extension_data.atom_power_case_bound_main h ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_146 z ρ u p N y' hu hy i f gg E A derivative_extension_analytic h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (monotonicity_transcendence_size_parameter i) _ hA⟩

theorem linear_combination_remainder_ideal_bound : linear_combination_remainder_bound := by
  intro h ι κ φ _ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_146 z ρ u p _ N y' hy i C A complex_invariance derivative_extension_analytic h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ := field_extension_data.linear_combination_remainder_ideal_bound h ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_146 z ρ u p N y' hy i C A complex_invariance derivative_extension_analytic h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, monotonicity_transcendence_size_parameter i hA⟩

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
