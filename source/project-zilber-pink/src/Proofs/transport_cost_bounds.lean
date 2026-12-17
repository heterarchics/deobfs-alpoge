import Proofs.box_convolution_bounds_2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace transport_cost_bound_2

def transport_cost_integral (A : masking_structure) (P : A.e7_structure) (y z : A.M.F) : ℝ :=
  ∫ p, |p.1 - p.2| ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure (A.field_map P (y ⊞₂ z)) (A.field_map P y ⊞₂ A.field_map P z)

theorem transport_cost_bound (A : masking_structure) (P : A.e7_structure) {y z : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) :
    dist (A.field_map P (y ⊞₂ z)) (A.field_map P y ⊞₂ A.field_map P z) ^ 2 ≤ 4 * R * transport_cost_integral A P y z ∧
      fin_sum_inclusion (A.field_map P y) (A.field_map P z) - fin_sum_inclusion y z ≤ 2 * R * transport_cost_integral A P y z := by
  have my : step_function_is_staircase y 1 R := bounded_at_one_iff.2 hy
  have lifting_with_ring_hom : step_function_is_staircase z 1 R := bounded_at_one_iff.2 hz
  have h_staircase_2 : step_function_is_staircase (y ⊞₂ z) 1 ((R + R : ℕ) : ℝ) := by
    rw [Nat.cast_add]; exact my.box one_pos lifting_with_ring_hom
  have m₁ : step_function_is_staircase (A.field_map P (y ⊞₂ z)) 1 ((R + R : ℕ) : ℝ) :=
    bounded_at_one_iff.2 (A.preserved_under_submodule_elimination_and_entropy_4 P (bounded_at_one_iff.1 h_staircase_2))
  have m₂ : step_function_is_staircase (A.field_map P y ⊞₂ A.field_map P z) 1 ((R : ℝ) + R) :=
    (bounded_at_one_iff.2 (A.preserved_under_submodule_elimination_and_entropy_4 P hy)).box one_pos (bounded_at_one_iff.2 (A.preserved_under_submodule_elimination_and_entropy_4 P hz))
  rw [Nat.cast_add] at m₁
  obtain ⟨h₁, h₂⟩ := step_function_structure_entropy_decomposition_determinant.distance_bound_by_relative_integral m₁.scaled_component_has m₂.scaled_component_has
  rw [norm_sq_expansion, A.map_preserves_lattice_configuration_box_element_4 P, A.map_preserves_lattice_configuration_box_element_4 P, A.map_preserves_lattice_configuration_box_element_4 P, norm_sq_expansion] at h₂
  unfold transport_cost_integral
  constructor <;> linarith

end transport_cost_bound_2

open transport_cost_bound_2 in
theorem box_distance_inner_product_bound_alias (l1 : box_integral_distance_bound) : transport_cost_bound_2 := by
  intro A y z R _ successor_x frobenius_lift_degree_bound_result hy hz
  have h_prime_bound := fun (P : Nat.Primes) (s : Finset (A.main_hypotheses_bundle_automorphic_transfer_framework_2 →+* witt_vector_over_Zp P)) => l1 A y z R P s successor_x frobenius_lift_degree_bound_result hy hz
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨⟨fun P => sq_nonneg _, fun P s => ?_⟩, ⟨fun P => sub_nonneg.2 (A.integral_monotone_in_distance P y z), fun P s => ?_⟩⟩
  · calc ∑ τ ∈ s, dist (A.field_map ⟨P, τ⟩ (y ⊞₂ z)) (A.field_map ⟨P, τ⟩ y ⊞₂ A.field_map ⟨P, τ⟩ z) ^ 2
        ≤ ∑ τ ∈ s, 4 * R * transport_cost_integral A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (transport_cost_bound A ⟨P, τ⟩ hy hz).1
      _ = 4 * R * ∑ τ ∈ s, transport_cost_integral A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * R * (A.dim * (2 * A.B.vec_single_of_vanishing P y z)) := mul_le_mul_of_nonneg_left (h_prime_bound P s) (by positivity)
      _ = A.dim * (8 * R * A.B.vec_single_of_vanishing P y z) := by ring
  · calc ∑ τ ∈ s, (fin_sum_inclusion (A.field_map ⟨P, τ⟩ y) (A.field_map ⟨P, τ⟩ z) - fin_sum_inclusion y z)
        ≤ ∑ τ ∈ s, 2 * R * transport_cost_integral A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (transport_cost_bound A ⟨P, τ⟩ hy hz).2
      _ = 2 * R * ∑ τ ∈ s, transport_cost_integral A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * R * (A.dim * (2 * A.B.vec_single_of_vanishing P y z)) := mul_le_mul_of_nonneg_left (h_prime_bound P s) (by positivity)
      _ = A.dim * (4 * R * A.B.vec_single_of_vanishing P y z) := by ring

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
