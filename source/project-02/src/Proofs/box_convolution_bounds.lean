import Proofs.box_convolution_bounds_2
import Proofs.submodule_norm_convolution

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace box_index_step_function
variable {A : masking_structure}

theorem box_index_eq_step_function (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : step_function_is_staircase y 1 R) (hz : step_function_is_staircase z 1 R) (i : ℤ) :
    (modular_lattice_convolution.conv_sub_convolution R (fun j => y.step ((j : ℝ) * 1)) (fun j => z.step ((j : ℝ) * 1)) i).index ℓ =
      box_local_factor A ℓ y z R i := by
  have h := hy.add_step one_pos hz i
  simp only [div_one, Nat.floor_natCast, mul_one] at h
  simp only [mul_one]
  rw [modular_lattice_convolution.product_lattice_type.index, modular_lattice_convolution.norm_convolution_properties.conv_sub_conv_fst, modular_lattice_convolution.norm_convolution_properties.conv_sub_conv_snd, box_local_factor, h, ideal_norm_height_bounds.conv]

end box_index_step_function

theorem box_instance_box_convolution_bounds_2 (digit_weight : modular_lattice_convolution.norm_convolution_properties) : box_index_step_function := by
  intro A ℓ y z R hy hz
  have hy' : step_function_is_staircase y 1 R := bounded_iff.2 hy
  have hz' : step_function_is_staircase z 1 R := bounded_iff.2 hz
  rw [digit_weight A ℓ one_pos hy' hz', one_mul]
  simp only [div_one, Nat.floor_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [box_index_step_function.box_index_eq_step_function ℓ hy' hz' i]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
