module
public import Proofs.norm_coverage_condition
public import Proofs.field_norm_log_identity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_structure_main_existence_theorem.prime_power_norm_properties

open entropy_decomposition_determinant normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def prime_power_norm (p : transcendental_witness L) : ℝ≥0 := (((p.1.P : ℕ) ^ (prime_ideal_conductor p - 1) : ℕ) : ℝ≥0)

theorem prime_power_norm_cast_eq (p : transcendental_witness L) : (prime_power_norm p : ℝ) = prime_power_exponent p := by
  simp [prime_power_norm, prime_power_exponent, prime_ideal_degree]

theorem prime_power_norm_lower_bound (p : transcendental_witness L) : 1 ≤ prime_power_exponent p := (field_norm_log_identity.field_norm_log_identity_2 p).1

theorem antipodal_smul {L' : Type} [valued_complete_lattice L'] {x x' : step_function_structure_entropy_decomposition_determinant L'} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (t : ℝ≥0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (t • x) (t • x') := by
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair at *
  rw [← box_equivariant, h, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]

theorem mirror_smul_x {L' : Type} [valued_complete_lattice L'] {x x' z : step_function_structure_entropy_decomposition_determinant L'} (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x x' z) (t : ℝ≥0) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (t • x) (t • x') z := by
  intro a
  have h' := h a
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level at *
  rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, ← mul_add, h', mul_zero]

theorem val_group_sq_le_one_imp_le_one {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ^ 2 ≤ B ^ 2) : a ≤ B := by
  nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_structure_main_existence_theorem.prime_power_norm_properties
