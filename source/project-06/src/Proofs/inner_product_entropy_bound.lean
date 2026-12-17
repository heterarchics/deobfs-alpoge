import Proofs.fiber_degree_bound_chain_3
import Proofs.matrix_sieve_amalgamation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace inner_product_bounds_zmod

theorem inner_product_identity_zmod {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n}
    {ξ : encoding_function_type W n} {κ : ℝ} (hR : encoding_properties ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] {Z : A → product_finite_type → ZMod (p ^ n)} (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) {w w' : Matrix σ A (witt_vector_over_Zp p)}
    (hw : matrix_submodule_retraction w) (hw' : matrix_submodule_retraction w') (a : σ × Fin n → ℝ≥0) :
    inner_product_form (ξ Z w' a) (ξ Z w' a) = poly_resultant (ξ Z w a) ^ 2 := by
  rw [← dist_self_eq_norm_sq, hR.gram Z w' a a morphism_evaluation_at_points hw', hR.gram Z w a a morphism_evaluation_at_points hw]

theorem sum_bound_by_inner_product {p : ℕ} [Fact p.Prime] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) {k : ℕ}
    {N : Fin k → OnePoint (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2 (matrix_step_filtration_foundations.chain_threshold_structure.iterated_frobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) W.M) (hc : c.martingale_integrable) (s : OnePoint (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    ∑ v, c.congruence_bound (N v) (u v) - c.sup_value ≤ inner_product_form (mackey_prime_characteristic p N u s) (c.ef s) := by
  classical
  have hle := (probabilistic_independence_bounds.satisfies_admissibility p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have last_component_2 := matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.inner_product_monotone_under_evaluation c (probabilistic_independence_bounds.limit_under_at_top_construction p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [probabilistic_independence_bounds.eval_at_point_probabilistic_independence_bounds] at last_component_2
  unfold mackey_prime_characteristic
  rw [dist_symm_normed_cone_structure]
  linarith

end inner_product_bounds_zmod

open inner_product_bounds_zmod in
theorem conjecture_alt_implication_main_result : inner_product_bounds_zmod := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s morphism_evaluation_at_points hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s morphism_evaluation_at_points hw hinj hI hN hs
  have hK : Function.Injective (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sum_bound_by_inner_product W hK (fun v => ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) a) c hc.fin (constant_term_to_one_point s)
  rw [hc.fib] at key
  have total_coeff_degree := hc.deg
  simp only [inner_product_identity_zmod hR morphism_evaluation_at_points hw (sieve_bilinear_intersection_axioms.amalgamation_step.matrix_construction_preserves_property hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total_coeff_degree
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
