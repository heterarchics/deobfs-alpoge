module
public import Proofs.lattice_height_bound
public import Proofs.reduction_map_congruence
public import Proofs.winding_number_height

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem coefficient_growth_bound_scaled_section_coefficient_bounds (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algebraic_closure_zmod P)} (hgx : g.map ι = one_point_matrix_matrix_step_filtration_foundations x) {y : M.F} {n : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.local_energy_density (toF g) y n ≤ fin_sum_inclusion (Z.field_map y) (Z.filtration_from_basis c (matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations x))) + Z.integrated c x q := by
  have hG := Z.cone_height_bound_det_one c hg hgx hy hq
  have hd : (one_point_matrix_matrix_step_filtration_foundations x).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have hyR := Z.preserves_congruence hy
  rw [← step_function_structure_matrix_step_filtration_foundations.c_trunc_eq_c_finite hd (Z.field_construction_from_M c) hyR] at hG
  have hf := step_function_structure_matrix_step_filtration_foundations.sup_norm_upper_bound hd (Z.field_construction_from_M c) (Z.field_map y)
  have he : Z.filtration_from_basis c (matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations x)) = (Z.field_construction_from_M c).box_sum_over_finite_set (matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations x)) := rfl
  rw [he]
  linarith

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
