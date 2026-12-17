import Proofs.box_convolution_bounds_3
import Proofs.convolution_index_submodularity

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def box_local_factor (A : masking_structure) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ) (i : ℤ) : ℝ≥0∞ :=
  (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ ((y ⊞₂ z).step (i : ℝ)))
    ((Finset.Icc (-(R : ℤ)) R).sup fun j => A.B.conjugate_tau ℓ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)))

def box_index_step_function : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    A.B.vec_single_of_vanishing ℓ y z = ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R), (box_local_factor A ℓ y z R i).toReal

def box_index_contour_integral : Prop :=
  ∀ (A : masking_structure) (y z : A.M.F) (R : ℕ) (i : ℤ), A.finite_step_range_condition y → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    (∀ ℓ, box_local_factor A ℓ y z R i ≠ ∞) ∧ Summable fun ℓ : Nat.Primes => Real.log ℓ * (box_local_factor A ℓ y z R i).toReal

def bilinear_summability_upper_bound : Prop :=
  ∀ (A : masking_structure) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.finite_step_range_condition y → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    is_admissible_log_weight (fun ℓ => A.B.vec_single_of_vanishing ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R))

def box_reduction_bound : Prop :=
  ∀ (A : masking_structure) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.main_hypotheses_bundle_automorphic_transfer_framework_2 →+* witt_vector_over_Zp P)) (i : ℤ), A.finite_step_range_condition y →
    A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    ∑ τ ∈ s, valued_lattice.rel ((A.field_map ⟨P, τ⟩ (y ⊞₂ z)).step (i : ℝ)) ((A.field_map ⟨P, τ⟩ y ⊞₂ A.field_map ⟨P, τ⟩ z).step (i : ℝ)) ≤
      A.dim * (box_local_factor A P y z R i).toReal

def box_integral_distance_bound : Prop :=
  ∀ (A : masking_structure) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.main_hypotheses_bundle_automorphic_transfer_framework_2 →+* witt_vector_over_Zp P)), A.finite_step_range_condition y → A.finite_step_range_condition z →
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    ∑ τ ∈ s, ∫ p, |p.1 - p.2| ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure (A.field_map ⟨P, τ⟩ (y ⊞₂ z)) (A.field_map ⟨P, τ⟩ y ⊞₂ A.field_map ⟨P, τ⟩ z) ≤
      A.dim * (2 * A.B.vec_single_of_vanishing P y z)

def transport_cost_bound_2 : Prop :=
  ∀ (A : masking_structure) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.finite_step_range_condition y → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    A.morphism_structure (fun P => dist (A.field_map P (y ⊞₂ z)) (A.field_map P y ⊞₂ A.field_map P z) ^ 2) (fun ℓ => 8 * R * A.B.vec_single_of_vanishing ℓ y z) ∧
    A.morphism_structure (fun P => fin_sum_inclusion (A.field_map P y) (A.field_map P z) - fin_sum_inclusion y z) (fun ℓ => 4 * R * A.B.vec_single_of_vanishing ℓ y z)

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
