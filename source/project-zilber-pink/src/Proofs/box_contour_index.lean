import Proofs.box_convolution_bounds_2
import Proofs.submodule_norm_convolution
import Proofs.convolution_inequality_hypotheses

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution

namespace box_index_contour_integral
variable {A : masking_structure}

theorem box_index_equals_contour_integral_index (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R)
    (i : ℤ) : box_local_factor A ℓ y z R i =
      (conv_sub_convolution R (fun j : ℤ => y.step (j : ℝ)) (fun j : ℤ => z.step (j : ℝ)) i).index ℓ := by
  have h := (bounded_at_one_iff.2 hy).add_step_in_D one_pos (bounded_at_one_iff.2 hz) i
  simp only [mul_one, div_one, Nat.floor_natCast] at h
  rw [box_local_factor, product_lattice_type.index, norm_convolution_properties.fst_eq_conv_composition, norm_convolution_properties.conv_second_component_formula, h, ideal_norm_height_bounds.conv]

end box_index_contour_integral

open box_index_contour_integral in
theorem good_implies_box_structure (good : modular_lattice_convolution.index_join_meet_identities) : box_index_contour_integral := by
  intro A y z R i successor_x frobenius_lift_degree_bound_result hy hz
  have hg := index_well_definedness.index_well_defined good (r := R) (Y := fun j : ℤ => y.step (j : ℝ))
    (Z := fun j : ℤ => z.step (j : ℝ)) (fun _ => ⟨successor_x.2 _, frobenius_lift_degree_bound_result.2 _⟩) i
  simp only [box_index_equals_contour_integral_index _ hy hz]
  exact ⟨hg.fin.comap_neBot_2, hg.fin.summable_shifted_product⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box

