import Proofs.submodular_summability_bounds
import Proofs.derivative_scalar_action

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace lipschitz_bound_adelic

theorem prime_pl_coeff_zero (A : masking_structure) (q : Nat.Primes) (n : A.X q) : (A.filter_add_step q).b 0 n = 0 := by
  have h := (A.filter_add_step q).b_scales_linearly 0 0 (0 : A.M.F) n
  rwa [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, normed_smul_metric_space.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem lipschitz_bound_log_q_lipschitz_bound_adelic_2 (A : masking_structure) (q : Nat.Primes) (n n' : A.X q) (T : A.M.Sub Unit) :
    |A.epsilon_lift q n T - A.epsilon_lift q n' T| ≤ Real.log q * dist n n' := by
  have nonvanishing_log_representation : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ring_like_structure_on_relation.pure_filter_structure.lipschitz_bound_on_points (T := (A.filter_add_step q).T) (A.B.approx_dual_basis q T).1 n n'
  rw [masking_structure.epsilon_lift, masking_structure.epsilon_lift, show A.degree_2 T + Real.log q * A.B.prime_eval_at_point q T n - (A.degree_2 T + Real.log q * A.B.prime_eval_at_point q T n') =
      Real.log q * (A.B.prime_eval_at_point q T n - A.B.prime_eval_at_point q T n') by ring, abs_mul, abs_of_nonneg nonvanishing_log_representation]
  exact mul_le_mul_of_nonneg_left h nonvanishing_log_representation

theorem lipschitz_bound_with_weight_lipschitz_bound_adelic_2 (A : masking_structure) (q : Nat.Primes) (n n' : A.X q) (hn : (A.filter_add_step q).atom_2 n = 0)
    (hn' : (A.filter_add_step q).atom_2 n' = 0) (y : A.M.F) :
    |A.dual_weighted_def q n y - A.dual_weighted_def q n' y| ≤ Real.log q * (p_adic_norm_formula y.is_rat_of * dist n n') := by
  have nonvanishing_log_representation : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ((A.filter_add_step q).g_lipschitz_and_bilinear_bound y 0).2.2.2.2 n n' hn hn'
  rw [prime_pl_coeff_zero, prime_pl_coeff_zero, sub_zero, sub_zero, step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps] at h
  rw [masking_structure.dual_weighted_def, masking_structure.dual_weighted_def, show A.D y - Real.log q * (A.filter_add_step q).b y n - (A.D y - Real.log q * (A.filter_add_step q).b y n') =
      -(Real.log q * ((A.filter_add_step q).b y n - (A.filter_add_step q).b y n')) by ring, abs_neg, abs_mul, abs_of_nonneg nonvanishing_log_representation]
  exact mul_le_mul_of_nonneg_left h nonvanishing_log_representation

theorem square_root_distance_bound (A : masking_structure) (q : Nat.Primes) (n : A.X q) (hn : (A.filter_add_step q).atom_2 n = 0) (S T : A.M.Sub Unit) :
    |A.B.prime_eval_at_point q S n - A.B.prime_eval_at_point q T n| ≤ √(valued_lattice.D1_lt_d S T) * dist n chain_of_boxes.o := by
  have h := ((A.filter_add_step q).g_lipschitz_and_bilinear_bound (step_function_structure_entropy_decomposition_determinant.lift_equiv S) (step_function_structure_entropy_decomposition_determinant.lift_equiv T)).2.2.2.2 n chain_of_boxes.o hn (A.filter_add_step q).rank_zero_eq_zero
  rw [(A.filter_add_step q).b_at_origin_is_zero, (A.filter_add_step q).b_at_origin_is_zero, sub_zero, sub_zero, linear_scaling_identity.b_coefficient_formula A q n S hn,
    linear_scaling_identity.b_coefficient_formula A q n T hn] at h
  have hc : dist (step_function_structure_entropy_decomposition_determinant.lift_equiv S).is_rat_of (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of ≤ √(valued_lattice.D1_lt_d S T) := by
    refine (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (A.filter_add_step q).sub_unit_trivial _ _).trans_eq ?_
    rw [← step_function_structure_entropy_decomposition_determinant.dist_sq_eq_inner, Real.sqrt_sq dist_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end lipschitz_bound_adelic

theorem lipschitz_conditions_holds : lipschitz_bound_adelic := fun A q n n' hn hn' =>
  ⟨lipschitz_bound_adelic.lipschitz_bound_log_q_lipschitz_bound_adelic_2 A q n n', lipschitz_bound_adelic.lipschitz_bound_with_weight_lipschitz_bound_adelic_2 A q n n' hn hn', lipschitz_bound_adelic.square_root_distance_bound A q n hn⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
