import Proofs.submodular_modular_symbol
import Proofs.derivative_scaling_identities

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace lipschitz_bound_adelic

theorem busemann_b_zero_left (A : masking_structure) (q : Nat.Primes) (n : A.X q) : (A.prime_subgroup q).b 0 n = 0 := by
  have h := (A.prime_subgroup q).b_scalar_linearity 0 0 (0 : A.M.F) n
  rwa [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps, normed_smul_metric_space.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem lipschitz_bound_log_q_lipschitz_bound_adelic_3 (A : masking_structure) (q : Nat.Primes) (n n' : A.X q) (T : A.M.Sub Unit) :
    |A.submodule_e q n T - A.submodule_e q n' T| ≤ Real.log q * dist n n' := by
  have nonvanishing_log_representation : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ring_like_structure_on_relation.pure_filter_structure.weighted_rank_lipschitz (T := (A.prime_subgroup q).T) (A.B.approx_dual_basis q T).1 n n'
  rw [masking_structure.submodule_e, masking_structure.submodule_e, show A.degree_2 T + Real.log q * A.B.prime_eval_at_point q T
      n - (A.degree_2 T + Real.log q * A.B.prime_eval_at_point q T n') =
      Real.log q * (A.B.prime_eval_at_point q T n - A.B.prime_eval_at_point q T n') by ring, abs_mul, abs_of_nonneg nonvanishing_log_representation]
  exact mul_le_mul_of_nonneg_left h nonvanishing_log_representation

theorem lipschitz_bound_with_weight_lipschitz_bound_adelic_3 (A : masking_structure) (q : Nat.Primes) (n n' : A.X q) (hn : (A.prime_subgroup q).atom_2 n = 0)
    (hn' : (A.prime_subgroup q).atom_2 n' = 0) (y : A.M.F) :
    |A.dual_weighted_def q n y - A.dual_weighted_def q n' y| ≤ Real.log q * (norm_from_origin y.shift_by_neg_mean * dist n n') := by
  have nonvanishing_log_representation : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds y 0).2.2.2.2 n n' hn hn'
  rw [busemann_b_zero_left, busemann_b_zero_left, sub_zero, sub_zero, step_function_structure_entropy_decomposition_determinant.zero_eq_zero_orthogonal_pair_lattice_steps] at h
  rw [masking_structure.dual_weighted_def, masking_structure.dual_weighted_def, show A.D y - Real.log q *
      (A.prime_subgroup q).b y n - (A.D y - Real.log q * (A.prime_subgroup q).b y n') =
      -(Real.log q * ((A.prime_subgroup q).b y n - (A.prime_subgroup q).b y n')) by
        ring, abs_neg, abs_mul, abs_of_nonneg nonvanishing_log_representation]
  exact mul_le_mul_of_nonneg_left h nonvanishing_log_representation

theorem bilinear_form_difference_bound_lipschitz_bound_adelic (A : masking_structure) (q : Nat.Primes) (n : A.X q) (hn : (A.prime_subgroup q).atom_2 n = 0)
    (S T : A.M.Sub Unit) :
    |A.B.prime_eval_at_point q S n - A.B.prime_eval_at_point q T n| ≤ √(valued_lattice.join_meet_val_diff S T) * dist n chain_of_boxes.o := by
  have h := ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (step_function_structure_entropy_decomposition_determinant.ite_one_zero T)).2.2.2.2 n chain_of_boxes.o hn (A.prime_subgroup q).rank_of_zero_is_zero
  rw [(A.prime_subgroup q).bilinear_form_at_zero, (A.prime_subgroup q).bilinear_form_at_zero, sub_zero, sub_zero, linear_scaling_identity.b_coefficient_formula A q n S hn,
    linear_scaling_identity.b_coefficient_formula A q n T hn] at h
  have hc : dist (step_function_structure_entropy_decomposition_determinant.ite_one_zero S).shift_by_neg_mean (step_function_structure_entropy_decomposition_determinant.ite_one_zero T).shift_by_neg_mean ≤ √(valued_lattice.join_meet_val_diff S T) := by
    refine (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (A.prime_subgroup q).sub_unit_has_trivial_valuation _ _).trans_eq ?_
    rw [← step_function_structure_entropy_decomposition_determinant.squared_distance_equals_bilinear_form, Real.sqrt_sq dist_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end lipschitz_bound_adelic

theorem lipschitz_property_bundle : lipschitz_bound_adelic := fun A q n n' hn hn' =>
  ⟨lipschitz_bound_adelic.lipschitz_bound_log_q_lipschitz_bound_adelic_3 A q n n', lipschitz_bound_adelic.lipschitz_bound_with_weight_lipschitz_bound_adelic_3 A q n n' hn hn',
      lipschitz_bound_adelic.bilinear_form_difference_bound_lipschitz_bound_adelic A q n hn⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
