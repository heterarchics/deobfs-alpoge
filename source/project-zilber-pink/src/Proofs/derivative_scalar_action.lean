import Proofs.bilinear_form_box_bounds

open MeasureTheory
open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace linear_scaling_identity

theorem derivative_scalar_action (A : masking_structure) (T : A.M.Sub Unit) (x : ℝ≥0) :
    A.D (x • step_function_structure_entropy_decomposition_determinant.lift_equiv T) = -(x * A.degree_2 T) := by
  have h := A.D_smul_eq x 0 (step_function_structure_entropy_decomposition_determinant.lift_equiv T)
  rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, A.D_of_lifted_sub] at h
  rw [h, mul_neg]

theorem b_coefficient_formula (A : masking_structure) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (h0 : (A.filter_add_step q).atom_2 n = 0) :
    (A.filter_add_step q).b (step_function_structure_entropy_decomposition_determinant.lift_equiv T) n = A.B.prime_eval_at_point q T n := by
  rw [(A.filter_add_step q).b_as_integral_over_steps _ (step_integral_minimizer.step_range_finite_step_integral_minimizer T) n h0]
  have htop : (A.filter_add_step q).T.limit_under_at_top_def ((A.filter_add_step q).conjugate_tau ⊤) n.pt.1 = 0 := by
    have h := (A.filter_add_step q).T.height_of_full_pow (ι := Unit) n.pt.2
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] at h
    rw [(A.filter_add_step q).matrix_sub_top_eq_pow, h, show (A.filter_add_step q).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n.pt.1 = 0 from h0, mul_zero]
  have hbot : (A.filter_add_step q).T.limit_under_at_top_def ((A.filter_add_step q).conjugate_tau ⊥) n.pt.1 = 0 := by
    rw [(A.filter_add_step q).lattice_map_bot_is_bot]
    exact (A.filter_add_step q).T.height_of_bot_is_zero n.pt.2
  have e : (fun β => (A.filter_add_step q).T.limit_under_at_top_def ((A.filter_add_step q).conjugate_tau ((step_function_structure_entropy_decomposition_determinant.lift_equiv T).step β)) n.pt.1) =
      (Set.Ioc 0 1).indicator fun _ => (A.filter_add_step q).T.limit_under_at_top_def ((A.filter_add_step q).conjugate_tau T) n.pt.1 := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos T h₀, htop, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [step_function_structure_entropy_decomposition_determinant.step_eq_self_when_a_in_zero_one T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one T h₁, hbot, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [e, integral_indicator_const _ measurableSet_Ioc]
  simp [structure_tate_data.prime_eval_at_point, A.B.uniform_avg_eq]

end linear_scaling_identity

theorem linear_scaling_identity_holds : linear_scaling_identity := by
  intro A q n T x h0
  have hb := (A.filter_add_step q).b_scales_linearly x 0 (step_function_structure_entropy_decomposition_determinant.lift_equiv T) n
  rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at hb
  rw [masking_structure.dual_weighted_def, masking_structure.epsilon_lift, linear_scaling_identity.derivative_scalar_action, hb, linear_scaling_identity.b_coefficient_formula A q n T h0]
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
