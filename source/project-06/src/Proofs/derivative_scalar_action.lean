import Proofs.bilinear_form_box_bounds

open MeasureTheory
open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace linear_scaling_identity

theorem derivative_scalar_action (A : masking_structure) (T : A.M.Sub Unit) (x : ℝ≥0) :
    A.D (x • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) = -(x * A.degree_2 T) := by
  have h := A.D_smul_scaling x 0 (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T)
  rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps, A.D_of_lifted_sub] at h
  rw [h, mul_neg]

theorem b_coefficient_formula (A : masking_structure) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (h0 : (A.prime_subgroup q).atom_2 n = 0) :
    (A.prime_subgroup q).b (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) n = A.B.prime_eval_at_point q T n := by
  rw [(A.prime_subgroup q).bilinear_form_integral_representation _ (step_integral_minimizer.step_finite_range T) n h0]
  have htop : (A.prime_subgroup q).T.limit_under_at_top_def ((A.prime_subgroup q).map_stab ⊤) n.pt.1 = 0 := by
    have h := (A.prime_subgroup q).T.limit_of_full_space (ι := Unit) n.pt.2
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id] at h
    rw [(A.prime_subgroup q).matrix_sub_top_eq_pow, h, show (A.prime_subgroup q).T.tonorm_structure_entropy_decomposition_determinant.atom_2 n.pt.1 = 0 from h0, mul_zero]
  have hbot : (A.prime_subgroup q).T.limit_under_at_top_def ((A.prime_subgroup q).map_stab ⊥) n.pt.1 = 0 := by
    rw [(A.prime_subgroup q).lattice_map_bot_is_bot]
    exact (A.prime_subgroup q).T.limit_of_bottom_is_zero n.pt.2
  have e : (fun β => (A.prime_subgroup q).T.limit_under_at_top_def ((A.prime_subgroup q).map_stab ((step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).step β)) n.pt.1) =
      (Set.Ioc 0 1).indicator fun _ => (A.prime_subgroup q).T.limit_under_at_top_def ((A.prime_subgroup q).map_stab T) n.pt.1 := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos T h₀, htop, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_self_unit T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one T h₁, hbot, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [e, integral_indicator_const _ measurableSet_Ioc]
  simp [structure_tate_data.prime_eval_at_point, A.B.uniform_avg_eq_2]

end linear_scaling_identity

theorem linear_scaling_identity_holds : linear_scaling_identity := by
  intro A q n T x h0
  have hb := (A.prime_subgroup q).b_scalar_linearity x 0 (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) n
  rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] at hb
  rw [masking_structure.dual_weighted_def, masking_structure.local_height, linear_scaling_identity.derivative_scalar_action, hb, linear_scaling_identity.b_coefficient_formula A q n T h0]
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
