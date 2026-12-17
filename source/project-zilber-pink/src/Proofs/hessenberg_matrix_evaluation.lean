import Proofs.special_linear_generation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair transported_element)

namespace hessenberg_distance_frame

variable {p : ℕ} [Fact p.Prime] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

theorem integral_mul_preserves_integrality {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (witt_vector_over_Zp p)} {g : Matrix B B (witt_vector_over_Zp p)}
    (hL : matrix_factorization_of_submodule L) (hg : IsUnit g.det) : matrix_factorization_of_submodule (L * g) := by
  set r : witt_vector_over_Zp p →+* probabilistic_independence_bounds.positive_valuation_set p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold matrix_factorization_of_submodule
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem evaluation_of_identity_is_self (x : W.M.F) : transported_element (finite_strict_complete_distance.preserves_length.identity_is_polynomial_growth W.M) x = x := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem composition_evaluation_order {φ ψ : W.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) (hψ : finite_strict_complete_distance.preserves_length ψ) (x : W.M.F) :
    transported_element (hφ.comp hψ) x = transported_element hψ (transported_element hφ x) := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem cone_op_self_relation (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : witt_congruence_pair x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem relation_transitivity_modular_pair_constructions {x y z : W.M.F} {c c' : ℝ} (h : witt_congruence_pair x y c) (h' : witt_congruence_pair y z c') : witt_congruence_pair x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem zero_represents_one (ξ : encoding_function_type W n) {B : Type} [Fintype B] [DecidableEq B] :
    row_op_closed_property ξ (1 : Matrix B B (witt_vector_over_Zp p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a one_point_weighted_sum_probabilistic_independence_bounds _ => ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, fun ε hε => ?_⟩⟩
  refine ⟨matroid_structure_entropy_decomposition_determinant_4.Hom.identity_is_polynomial_growth _, matroid_structure_entropy_decomposition_determinant_4.Hom.identity_is_polynomial_growth _, finite_strict_complete_distance.preserves_length.identity_is_polynomial_growth W.M, finite_strict_complete_distance.preserves_length.identity_is_polynomial_growth W.M, fun y => by rw [evaluation_of_identity_is_self, evaluation_of_identity_is_self],
    fun i => ?_⟩
  rw [evaluation_of_identity_is_self, Matrix.mul_one]
  exact cone_op_self_relation _ hε.le

theorem matrix_condition_multiplicative (ξ : encoding_function_type W n) {B : Type} [Fintype B] [DecidableEq B] {g h : Matrix B B (witt_vector_over_Zp p)}
    (hg : row_op_closed_property ξ g) (hh : row_op_closed_property ξ h) : row_op_closed_property ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a one_point_weighted_sum_probabilistic_independence_bounds hL => ?_⟩
  obtain ⟨poly_map_2, span_eps_eq_span_h, lie_subalgebra_construction⟩ := hh.2 Z (fun i => L i * g) a one_point_weighted_sum_probabilistic_independence_bounds (fun i => integral_mul_preserves_integrality (hL i) hg.1)
  obtain ⟨eval_permuted_u_factorization, h_eval_factorization, star_pair_index⟩ := hg.2 poly_map_2 L a span_eps_eq_span_h hL
  refine ⟨eval_permuted_u_factorization, h_eval_factorization, fun ε hε => ?_⟩
  obtain ⟨lie_subalg_obtain, h_subalgebra_witness, h_subalgebra, mul_le_mul_bound, h_subalgebra_prop, step_conclusion_2⟩ := lie_subalgebra_construction (ε / 2) (half_pos hε)
  obtain ⟨h_delta_2, term_neg_bound, h_term_neg_result, h_neg_term_2, h_neg_term, h_term_neg_result_2⟩ := star_pair_index (ε / 2) (half_pos hε)
  refine ⟨lie_subalg_obtain.comp h_delta_2, term_neg_bound.comp h_subalgebra_witness, h_term_neg_result.comp h_subalgebra, mul_le_mul_bound.comp h_neg_term_2, fun y => ?_, fun i => ?_⟩
  · rw [composition_evaluation_order mul_le_mul_bound h_neg_term_2, composition_evaluation_order h_term_neg_result h_subalgebra, h_neg_term, h_subalgebra_prop]
  · have step := relation_transitivity_modular_pair_constructions ((module_map_teichmuller.transported_distance_eq h_subalgebra).2 (h_term_neg_result_2 i)) (step_conclusion_2 i)
    rw [add_halves, ← composition_evaluation_order h_term_neg_result h_subalgebra, Matrix.mul_assoc] at step
    exact step

end hessenberg_distance_frame

theorem trivial_proposition_holds_witt_vector_teichmuller_main_properties : hessenberg_distance_frame := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨hessenberg_distance_frame.zero_represents_one ξ, fun _ _ hg hh => hessenberg_distance_frame.matrix_condition_multiplicative ξ hg hh⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
