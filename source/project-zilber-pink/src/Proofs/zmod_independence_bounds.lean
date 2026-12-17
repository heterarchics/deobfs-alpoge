import Proofs.fiber_degree_bound_chain_3
import Proofs.matrix_sieve_amalgamation

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace conjecture_main_implication

variable {p : ℕ} [Fact p.Prime]

theorem zmod_unit_injective {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => embed_zmod_to_algebraic_closure (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem dist_bound_via_sum_of_coordinates {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F) (s : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)) :
    dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u s) (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := zmod_unit_injective hN
  refine (probabilistic_independence_bounds.sum_dist_le_sum_dist p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem eq_norm_x [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ}
    (hR : encoding_properties ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → saturation_set → ZMod (p ^ n)) {w w' : Matrix σ A (witt_vector_over_Zp p)} (a : σ × Fin n → ℝ≥0) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω))
    (hw : matrix_factorization_of_submodule w) (hw' : matrix_factorization_of_submodule w') : p_adic_norm_formula (ξ Z w a) = p_adic_norm_formula (ξ Z w' a) := by
  have h := hR.gram Z w a a one_point_weighted_sum_probabilistic_independence_bounds hw
  have h' := hR.gram Z w' a a one_point_weighted_sum_probabilistic_independence_bounds hw'
  rw [inner_product_identities.norm_sq_eq_sq_norm] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (inner_product_identities.norm_nonneg_normed_cone_structure_3 _) (inner_product_identities.norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 h

end conjecture_main_implication

open conjecture_main_implication in
theorem holds_fiber_degree_bound_chain : conjecture_main_implication := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s one_point_weighted_sum_probabilistic_independence_bounds hw hinj hI hN hs
  set z : witt_vector_over_Zp p → W.M.F := fun t => ξ Z (matrix_sum_elim_construction top bot t w) a
  set X := p_adic_norm_formula (ξ Z w a)
  have hX : 0 ≤ X := inner_product_identities.norm_nonneg_normed_cone_structure_3 _
  have hzs : p_adic_norm_formula (z s) = X :=
    eq_norm_x hR Z a one_point_weighted_sum_probabilistic_independence_bounds (sieve_bilinear_intersection_axioms.amalgamation_step.matrix_construction_preserves_property hinj s hw) hw
  have hex := hE Z w a top bot k N s one_point_weighted_sum_probabilistic_independence_bounds hw hinj hI hN hs
  have hd := dist_bound_via_sum_of_coordinates hN u (fun v => z (N v : witt_vector_over_Zp p)) (constant_term_to_one_point s)
  have hip := inner_lipschitz_in_second_arg (z s) (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) (fun v => z (N v : witt_vector_over_Zp p)) (constant_term_to_one_point s))
    (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u (constant_term_to_one_point s))
  rw [hermitian_trace_form_symmetric (z s), hermitian_trace_form_symmetric (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : witt_vector_over_Zp p))) = k * X ^ 2 - X * ∑ v, dist (u v) (z (N v : witt_vector_over_Zp p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : witt_vector_over_Zp p))) - top_bot_entropy_difference κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold top_bot_entropy_difference at hex ⊢
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
