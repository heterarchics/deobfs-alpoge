module

public import Proofs.quadratic_form_optimality
public import Proofs.weight_shift_construction
import Proofs.frobenius_approximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev linear_recurrence_and_polynomial_bounds (M : finite_strict_complete_distance.{0} K) := transcendental_extension_transcendental_valuation_approximation_2 (chain_threshold_structure.iterated_frobenius K p) M
def limit_under_at_top_construction (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) : linear_recurrence_and_polynomial_bounds p M :=
  haveI : Nonempty (linear_recurrence_and_polynomial_bounds p M) := ⟨0⟩
  limUnder atTop fun f => ((chain_threshold_structure.iterated_frobenius K p).Q f)⁻¹ • (construct_twisted_object (chain_threshold_structure.iterated_frobenius K p) N z f).mk_step_function_data.martingale_from_chain (chain_threshold_structure.iterated_frobenius K p) f
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → weight_support_and_adic_conditions M)
omit [Infinite K] in
private theorem tendsto_z_v (v : OnePoint K) : Tendsto (frobenius_approximation_convergence.approximation_step_frobenius_approximation_convergence (chain_threshold_structure.iterated_frobenius K p) · (z v)) atTop (𝓝 (z v)) :=
  frobenius_approximation_convergence.tendsto_z_v _ (Fact.out : p.Prime).one_lt _
theorem tendsto_limit_construction : Tendsto (fun f => ((chain_threshold_structure.iterated_frobenius K p).Q f)⁻¹ •
    (construct_twisted_object (chain_threshold_structure.iterated_frobenius K p) N z f).mk_step_function_data.martingale_from_chain (chain_threshold_structure.iterated_frobenius K p) f) atTop (𝓝 (limit_under_at_top_construction p N z)) :=
  haveI := step_function_structure_entropy_decomposition_determinant.complete_space_step_functions (L := type_c (chain_threshold_structure.iterated_frobenius K p) M)
  haveI : Nonempty (linear_recurrence_and_polynomial_bounds p M) := ⟨0⟩
  (matrix_step_filtration_foundations.frobenius_approximation_convergence.cauchy_seq_of_pointwise_convergence (frobenius_approximation_convergence.lifted_approx_is_approximation _ N z) fun v _ => tendsto_z_v p z v).tendsto_limUnder
theorem eval_at_point_probabilistic_independence_bounds (s : OnePoint K) : (limit_under_at_top_construction p N z).support_pair s = limit_of_frobenius_twists p N z s := by
  have realized_L_lipschitz := step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one (type_c.ev (Λ := chain_threshold_structure.iterated_frobenius K p) (M := M) s) (type_c.x1_val_eq s) (type_c.top_eval_is_top_complete_lattice_valuation_rank_2 s)
  exact tendsto_nhds_unique (((realized_L_lipschitz.continuous.tendsto _).comp (tendsto_limit_construction p N z)).congr fun f =>
    frobenius_approximation_convergence.lifted_approx_evaluation _ N z f s) (tendsto_partial_sum p N z s)
theorem satisfies_admissibility : transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_optimality_structure N z (limit_under_at_top_construction p N z) :=
  matrix_step_filtration_foundations.frobenius_approximation_convergence.limit_preserves_relation_evaluation_continuity_cauchy_convergence_2 (frobenius_approximation_convergence.lifted_approx_is_approximation _ N z) (fun v _ => tendsto_z_v p z v) (tendsto_limit_construction p N z)
theorem invariant_under_point (s : OnePoint K) : norm_from_origin (limit_under_at_top_construction p N z) = norm_from_origin (limit_of_frobenius_twists p N z s) := by rw [← eval_at_point_probabilistic_independence_bounds, transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
theorem two_point_formula [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    limit_under_at_top_construction p {a, b} z = transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (z a ⊞₂ z b) :=
  transcendental_extension_transcendental_valuation_approximation_2.map_injective_martingale_evaluation_projection_properties _ _ fun s => by rw [eval_at_point_probabilistic_independence_bounds, agg_pair_eq_binary_op p z s h, transcendental_extension_transcendental_valuation_approximation_2.eval_of_lift]
theorem triangle_inequality_bound_probabilistic_independence_bounds {a b : OnePoint K} (h : a ≠ b) (x y : weight_support_and_adic_conditions M) {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) :
    transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension a x ξ + transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension b y ξ - ξ.sup_value ≤ inner_product_form ξ (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (x ⊞₂ y)) := by
  classical
  have := (satisfies_admissibility p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [two_point_formula p _ h, transcendental_extension_transcendental_valuation_approximation_2.polynomial_dominates, Finset.sum_pair h] at this
  simpa only [ite_true, h.symm, ite_false] using this
theorem functoriality_under_hom {M' : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := M') (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) :
    limit_under_at_top_construction p N (fun v => finite_strict_complete_distance.cone_maps_to_cone φ hφ (z v)) = (limit_under_at_top_construction p N z).hom φ hφ :=
  transcendental_extension_transcendental_valuation_approximation_2.map_injective_martingale_evaluation_projection_properties _ _ fun s => by rw [eval_at_point_probabilistic_independence_bounds, agg_commutes_with_hom, transcendental_extension_transcendental_valuation_approximation_2.hom_map_point, eval_at_point_probabilistic_independence_bounds]
theorem additive_shift_formula {n n' : weight_support_and_adic_conditions M} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z v)) (a : OnePoint K → ℝ≥0) :
    limit_under_at_top_construction p N (fun v => z v ⊞₂ a v • n) = limit_under_at_top_construction p N z ⊞₂ transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ ((∑ v ∈ N, a v) • n) := by
  set m := (∑ v ∈ N, a v) • n
  have const : ∀ s s', inner_product_form (limit_of_frobenius_twists p N z s) m = inner_product_form (limit_of_frobenius_twists p N z s') m := fun s s' => by
    have sum := norm_independent_of_basepoint_probabilistic_independence_bounds_2 p N (fun v => z v ⊞₂ a v • n) s s'
    rw [shift_linearity_of_construction p N z s hn hk, shift_linearity_of_construction p N z s' hn hk] at sum
    have := norm_add_sq_x (limit_of_frobenius_twists p N z s) m
    rw [sum, norm_add_sq_x, norm_independent_of_basepoint_probabilistic_independence_bounds_2 p N z s s'] at this
    linarith
  refine transcendental_extension_transcendental_valuation_approximation_2.map_injective_martingale_evaluation_projection_properties _ _ fun s => ?_
  have lift_poly_with_tau_coefficients := (limit_under_at_top_construction p N z).tendsto_map_cofinite (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ m)
  simp only [eval_at_point_probabilistic_independence_bounds, transcendental_extension_transcendental_valuation_approximation_2.eval_of_lift, const _ s] at lift_poly_with_tau_coefficients
  rw [transcendental_extension_transcendental_valuation_approximation_2.map_add_under_bound, eval_at_point_probabilistic_independence_bounds, eval_at_point_probabilistic_independence_bounds, transcendental_extension_transcendental_valuation_approximation_2.eval_of_lift, shift_linearity_of_construction p N z s hn hk]
  rw [eval_at_point_probabilistic_independence_bounds, transcendental_extension_transcendental_valuation_approximation_2.eval_of_lift]
  exact (tendsto_nhds_unique tendsto_const_nhds lift_poly_with_tau_coefficients).le

theorem ratio_bound_for_exterior_point (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : linear_recurrence_and_polynomial_bounds p M) : inner_product_form (limit_under_at_top_construction p N z) η / ξ ≤ transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s (ξ⁻¹ • limit_of_frobenius_twists p N z s) η :=
  frobenius_approximation_convergence.limit_height_inequality _ N z (tendsto_limit_construction p N z) h2 hs (tendsto_partial_sum p N z s) hξ h0 η
private theorem scaled_point_seminorm_inequality (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (η : linear_recurrence_and_polynomial_bounds p M) :
    inner_product_form (limit_under_at_top_construction p N z) η / ((N.card - 2 : ℕ) : ℝ≥0) ≤ transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s (((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • limit_of_frobenius_twists p N z s) η :=
  ratio_bound_for_exterior_point p N z (by omega) hs _ (by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two])
    (Nat.cast_ne_zero.2 (by omega)) η
theorem distance_squared_bound_via_embedding {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') :
    dist ((limit_under_at_top_construction p N z).map_gen_x d) (limit_under_at_top_construction p N fun v => d.to_module_map (z v)) ^ 2 ≤
      norm_from_origin (limit_under_at_top_construction p N fun v => d.to_module_map (z v)) ^ 2 - norm_from_origin (limit_under_at_top_construction p N z) ^ 2 := by
  have H := satisfies_admissibility p N z
  obtain ⟨fin, deg⟩ := transcendental_extension_transcendental_valuation_approximation_2.finite_height_map_ineq_prop N z d H.fin
  have optimality_variance_bound := (satisfies_admissibility p N fun v => d.to_module_map (z v)).optimality_variance_bound fin
  rw [(transcendental_extension_transcendental_valuation_approximation_2.monotonicity_under_morphism _ (limit_under_at_top_construction p N z) d).2] at optimality_variance_bound
  linarith [H.eq]
private theorem norm_difference_lower_bound {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : norm_from_origin (limit_under_at_top_construction p N z) ^ 2 - (N.card - 2) * (norm_from_origin (limit_under_at_top_construction p N z) *
      (norm_from_origin (limit_under_at_top_construction p N fun v => d.to_module_map (z v)) - norm_from_origin (limit_under_at_top_construction p N z))) ≤
        inner_product_form (d.to_module_map (limit_of_frobenius_twists p N z s)) (((limit_under_at_top_construction p N z).map_gen_x d).support_pair s) := by
  classical
  have H := satisfies_admissibility p N z
  have norm_ratio_bound_special := scaled_point_seminorm_inequality p N z h3 hs (limit_under_at_top_construction p N z)
  set κ : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hκ : (κ : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two]
  have pos : (0 : ℝ) < κ := NNReal.coe_pos.2 (Nat.cast_pos.2 (by omega))
  obtain ⟨fin, deg⟩ := transcendental_extension_transcendental_valuation_approximation_2.finite_height_map_ineq_prop (insert s N) (Function.update z s (κ⁻¹ • limit_of_frobenius_twists p N z s)) d H.fin
  have off : ∀ v ∈ N, Function.update z s (κ⁻¹ • limit_of_frobenius_twists p N z s) v = z v := fun v boolean_component_weight =>
    Function.update_of_ne (ne_of_mem_of_not_mem boolean_component_weight hs) _ _
  rw [matrix_step_filtration_foundations.frobenius_approximation_convergence.sum_decomposition_at_inserted_point hs off, matrix_step_filtration_foundations.frobenius_approximation_convergence.sum_decomposition_at_inserted_point hs fun v boolean_component_weight => congrArg d.to_module_map (off v boolean_component_weight), Function.update_self,
    H.eq] at deg
  have le := ((satisfies_admissibility p N fun v => d.to_module_map (z v)).le _ fin).trans ((le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 ..))
  have fib := ((limit_under_at_top_construction p N z).map_gen_x d).evaluation_upper_bound_via_lattice_projection s (d.to_module_map (κ⁻¹ • limit_of_frobenius_twists p N z s))
  rw [(transcendental_extension_transcendental_valuation_approximation_2.monotonicity_under_morphism _ (limit_under_at_top_construction p N z) d).2] at le
  rw [d.group_action_smul_linear, bregman_smul_left, NNReal.coe_inv, ← div_eq_inv_mul, ← d.group_action_smul_linear] at fib
  rw [inner_self_eq_norm_sq_normed_cone_structure_2] at norm_ratio_bound_special
  rw [← hκ, ← div_le_div_iff_of_pos_right pos, sub_div, mul_div_cancel_left₀ _ pos.ne']
  linarith
theorem truncated_statement_with_let {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := norm_from_origin (limit_of_frobenius_twists p N z s)
    let S' := norm_from_origin (limit_of_frobenius_twists p N (fun v => d.to_module_map (z v)) s)
    dist (d.to_module_map (limit_of_frobenius_twists p N z s)) (limit_of_frobenius_twists p N (fun v => d.to_module_map (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have key := norm_difference_lower_bound p N z d h3 hs
  have to_multilinear_map := distance_squared_bound_via_embedding p N z d
  rw [invariant_under_point p N z s, invariant_under_point p N _ s] at key to_multilinear_map
  refine (dist_triangle _ (((limit_under_at_top_construction p N z).map_gen_x d).support_pair s) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_))
  · rw [dist_sq_formula_geodesic_square_embedding, d.norm_preserved_under_partial_spectral_sum, transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, (transcendental_extension_transcendental_valuation_approximation_2.monotonicity_under_morphism _ (limit_under_at_top_construction p N z) d).2, invariant_under_point p N z s]
    linarith
  · rw [← eval_at_point_probabilistic_independence_bounds]
    exact (pow_le_pow_left₀ dist_nonneg (transcendental_extension_transcendental_valuation_approximation_2.dist_le_of_map ..) 2).trans to_multilinear_map
theorem seminorm_equality_under_embedding {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : norm_from_origin (limit_of_frobenius_twists p N (fun v => d.to_module_map (z v)) s) ≤ norm_from_origin (limit_of_frobenius_twists p N z s)) :
    d.to_module_map (limit_of_frobenius_twists p N z s) = limit_of_frobenius_twists p N (fun v => d.to_module_map (z v)) s := by
  have h₁ := truncated_statement_with_let p N z d h3 hs
  have h₂ := le_antisymm h (weight_monotone_under_embedding p N z s d s)
  simp only [h₂, sub_self, mul_zero, Real.sqrt_zero, add_zero] at h₁
  exact dist_le_zero.1 h₁
end entropy_decomposition_determinant.probabilistic_independence_bounds
