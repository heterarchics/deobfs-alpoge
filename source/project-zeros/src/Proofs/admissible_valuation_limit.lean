module
public import Proofs.quadratic_form_energy_2
public import Proofs.monotone_frobenius_valuation
import Proofs.frobenius_approximation_truncation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev linear_recurrence_and_polynomial_bounds (M : finite_strict_complete_distance.{0} K) := martingale_type_via_monotone_linear_growth (chain_threshold_structure.up_one_order_equiv K p) M
def complex_place_gaussian_factor (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) : linear_recurrence_and_polynomial_bounds p M :=
  haveI : Nonempty (linear_recurrence_and_polynomial_bounds p M) := ⟨0⟩
  limUnder atTop fun f => ((chain_threshold_structure.up_one_order_equiv K p).Q f)⁻¹ • (construct_twisted_object (chain_threshold_structure.up_one_order_equiv K p) N z f).mk_step_function_data.martingale_from_chain (chain_threshold_structure.up_one_order_equiv K p) f
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → weight_support_and_adic_conditions M)
theorem tendsto_normalized_limit : Tendsto (fun f => ((chain_threshold_structure.up_one_order_equiv K p).Q f)⁻¹ •
    (construct_twisted_object (chain_threshold_structure.up_one_order_equiv K p) N z f).mk_step_function_data.martingale_from_chain (chain_threshold_structure.up_one_order_equiv K p) f) atTop (𝓝 (complex_place_gaussian_factor p N z)) :=
  (entropy_decomposition_determinant.matrix_step_filtration_foundations.frobenius_approximation_convergence.cauchy_seq_of_pointwise (fun f => frobenius_approximation_convergence.evaluation_bound_exists _ N z f)
    fun v _ => frobenius_approximation_convergence.lift_tendsto_identity _ (Fact.out : p.Prime).one_lt (z v)).tendsto_limUnder
theorem limit_component_identity (s : OnePoint K) : (complex_place_gaussian_factor p N z).support_pair s = limit_of_frobenius_twists p N z s := by
  have hf : LipschitzWith 1 (fun ξ : linear_recurrence_and_polynomial_bounds p M => ξ.support_pair s) := LipschitzWith.mk_one fun ξ η => martingale_type_via_monotone_linear_growth.projection_distance_contraction ξ η s
  exact tendsto_nhds_unique (((hf.continuous.tendsto _).comp (tendsto_normalized_limit p N z)).congr
    fun f => frobenius_approximation_convergence.lifted_approx_evaluation _ N z f s) (zeta_converges_to_limit p N z s)
theorem limit_satisfies_property : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N z (complex_place_gaussian_factor p N z) :=
  entropy_decomposition_determinant.matrix_step_filtration_foundations.frobenius_approximation_convergence.limit_preserves_relation_evaluation_continuity_cauchy_convergence_3 (fun f => frobenius_approximation_convergence.evaluation_bound_exists _ N z f)
    (fun v _ => frobenius_approximation_convergence.lift_tendsto_identity _ (Fact.out : p.Prime).one_lt (z v)) (tendsto_normalized_limit p N z)
theorem circumcenter_eq_via_one_point (s : OnePoint K) : norm_from_origin (complex_place_gaussian_factor p N z) = norm_from_origin (limit_of_frobenius_twists p N z s) := by
  rw [← limit_component_identity p N z s, martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
theorem two_point_formula [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    complex_place_gaussian_factor p {a, b} z = martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (z a ⊞₂ z b) :=
  martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun s => by rw [limit_component_identity, sum_pair_2 p z s h, martingale_type_via_monotone_linear_growth.principal_projection_identity]
theorem triangle_inequality_circumradius_bound {a b : OnePoint K} (h : a ≠ b) (x y : weight_support_and_adic_conditions M) {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension a x ξ + martingale_type_via_monotone_linear_growth.lipschitz_extension b y ξ - ξ.sup_value ≤ inner_product_form ξ (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (x ⊞₂ y)) := by
  classical
  have H := (limit_satisfies_property p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [two_point_formula p _ h] at H
  simpa [martingale_type_via_monotone_linear_growth.divisibility_relation, Finset.sum_pair h, h.symm] using H
theorem functoriality_under_hom {M' : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := M') (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A) :
    complex_place_gaussian_factor p N (fun v => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z v)) = (complex_place_gaussian_factor p N z).hom φ hφ :=
  martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun s => by rw [limit_component_identity, commorphism_preserves_weighted_sum, martingale_type_via_monotone_linear_growth.hom_app_unit, limit_component_identity]
theorem circumcenter_scaled_sum_decomposition {n n' : weight_support_and_adic_conditions M} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z v)) (a : OnePoint K → ℝ≥0) :
    complex_place_gaussian_factor p N (fun v => z v ⊞₂ a v • n) = complex_place_gaussian_factor p N z ⊞₂ martingale_type_via_monotone_linear_growth.c_of_sub_eval _ ((∑ v ∈ N, a v) • n) := by
  have bound_monotone_exponent : ∑ v ∈ N, inner_product_form (z v) n ≤ inner_product_form (complex_place_gaussian_factor p N z) (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ n) := by
    rw [inner_symm_normed_cone_structure, ← martingale_type_via_monotone_linear_growth.energy_of_embedded]; exact (limit_satisfies_property p N z).le _ (by simp [martingale_type_via_monotone_linear_growth.martingale_integrable, martingale_type_via_monotone_linear_growth.principal_norm_zero])
  refine martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun s => ?_
  rw [martingale_type_via_monotone_linear_growth.map_add_under_bound _ _ s ?_, limit_component_identity, limit_component_identity, martingale_type_via_monotone_linear_growth.principal_projection_identity, sum_add_smul_eq p N z s hn hk a]
  rw [martingale_type_via_monotone_linear_growth.principal_projection_identity, limit_component_identity, martingale_type_via_monotone_linear_growth.principal_smul_compat, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ bound_monotone_exponent) (NNReal.coe_nonneg _)
  have h0 := Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun v boolean_component_weight => (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition hn).1 (hk v boolean_component_weight))
  linarith [sum_seminorm_le_seminorm_sum p N z s n', step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.determinant_increases_distance hn (limit_of_frobenius_twists p N z s)]

theorem ratio_bound_for_exterior_point (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : linear_recurrence_and_polynomial_bounds p M) : inner_product_form (complex_place_gaussian_factor p N z) η / ξ ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s (ξ⁻¹ • limit_of_frobenius_twists p N z s) η :=
  frobenius_approximation_convergence.limit_inequality_frobenius_approximation_convergence _ N z (tendsto_normalized_limit p N z) h2 hs (zeta_converges_to_limit p N z s) hξ h0 η
theorem dist_squared_circumradius_inequality {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') :
    dist ((complex_place_gaussian_factor p N z).map_gen_x d) (complex_place_gaussian_factor p N fun v => d.to_module_map (z v)) ^ 2 ≤
      norm_from_origin (complex_place_gaussian_factor p N fun v => d.to_module_map (z v)) ^ 2 - norm_from_origin (complex_place_gaussian_factor p N z) ^ 2 := by
  have H := limit_satisfies_property p N z
  obtain ⟨hfin, total_coeff_degree⟩ := martingale_type_via_monotone_linear_growth.quadratic_form_monotone_map_bound N z d H.fin
  have hs := (limit_satisfies_property p N fun v => d.to_module_map (z v)).energy_minimizer_inequality hfin
  rw [(martingale_type_via_monotone_linear_growth.pullback_preserves_inner_product_and_invariant (complex_place_gaussian_factor p N z) (complex_place_gaussian_factor p N z) d).2] at hs
  linarith [H.eq]
private theorem circumradius_displacement_bound {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : norm_from_origin (complex_place_gaussian_factor p N z) ^ 2 - (N.card - 2) * (norm_from_origin (complex_place_gaussian_factor p N z) *
      (norm_from_origin (complex_place_gaussian_factor p N fun v => d.to_module_map (z v)) - norm_from_origin (complex_place_gaussian_factor p N z))) ≤
        inner_product_form (d.to_module_map (limit_of_frobenius_twists p N z s)) (((complex_place_gaussian_factor p N z).map_gen_x d).support_pair s) := by
  classical
  set c : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hcR : (c : ℝ) = N.card - 2 := by
    simp only [c, NNReal.coe_natCast, Nat.cast_sub (by omega : 2 ≤ N.card), Nat.cast_ofNat]
  have hcpos : (0 : ℝ) < c := by simp [c]; omega
  have product_bound_theta_110 := ratio_bound_for_exterior_point p N z (by omega) hs c hcR.ge (NNReal.coe_pos.1 hcpos).ne' (complex_place_gaussian_factor p N z)
  rw [norm_sq_eq_sq_norm, div_le_iff₀ hcpos] at product_bound_theta_110
  have e : ∀ v ∈ N, Function.update z s (c⁻¹ • limit_of_frobenius_twists p N z s) v = z v := fun v boolean_component_weight =>
    Function.update_of_ne (by rintro rfl; exact hs boolean_component_weight) _ _
  have H := limit_satisfies_property p N z
  have D1 := entropy_decomposition_determinant.matrix_step_filtration_foundations.frobenius_approximation_convergence.insert_split hs e (complex_place_gaussian_factor p N z)
  obtain ⟨hfin, total_coeff_degree⟩ := martingale_type_via_monotone_linear_growth.quadratic_form_monotone_map_bound (insert s N) (Function.update z s (c⁻¹ • limit_of_frobenius_twists p N z s)) d H.fin
  have D2 := entropy_decomposition_determinant.matrix_step_filtration_foundations.frobenius_approximation_convergence.insert_split hs (fun v boolean_component_weight => congrArg d.to_module_map (e v boolean_component_weight)) ((complex_place_gaussian_factor p N z).map_gen_x d)
  simp only [Function.update_self] at D1 D2
  have cf := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (ξ := (complex_place_gaussian_factor p N z).map_gen_x d) (s := s) (z := d.to_module_map (c⁻¹ • limit_of_frobenius_twists p N z s))
  rw [d.equivariant_map_smul, inner_smul_left_nnreal, NNReal.coe_inv, le_inv_mul_iff₀ hcpos] at cf
  have hle := (limit_satisfies_property p N fun v => d.to_module_map (z v)).le _ hfin
  have hcs := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 ((complex_place_gaussian_factor p N z).map_gen_x d) (complex_place_gaussian_factor p N fun v => d.to_module_map (z v)))
  rw [(martingale_type_via_monotone_linear_growth.pullback_preserves_inner_product_and_invariant (complex_place_gaussian_factor p N z) (complex_place_gaussian_factor p N z) d).2] at hcs
  rw [d.equivariant_map_smul] at D2
  rw [← hcR]
  nlinarith [H.eq, hcpos.le]
theorem circumcenter_let_statement {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := norm_from_origin (limit_of_frobenius_twists p N z s)
    let S' := norm_from_origin (limit_of_frobenius_twists p N (fun v => d.to_module_map (z v)) s)
    dist (d.to_module_map (limit_of_frobenius_twists p N z s)) (limit_of_frobenius_twists p N (fun v => d.to_module_map (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have hip := circumradius_displacement_bound p N z d h3 hs
  have h2 := dist_squared_circumradius_inequality p N z d
  rw [circumcenter_eq_via_one_point p N z s, circumcenter_eq_via_one_point p N _ s] at hip h2
  have h1 : dist (d.to_module_map (limit_of_frobenius_twists p N z s)) (((complex_place_gaussian_factor p N z).map_gen_x d).support_pair s) ^ 2 ≤ 2 * (N.card - 2) * (S * (S' - S)) := by
    rw [dist_sq_expansion_normed_cone_structure, d.determinant_preserves_norm, martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, (martingale_type_via_monotone_linear_growth.pullback_preserves_inner_product_and_invariant (complex_place_gaussian_factor p N z) (complex_place_gaussian_factor p N z) d).2, circumcenter_eq_via_one_point p N z s]
    linarith
  refine (dist_triangle _ _ _).trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt h1)) ?_)
  rw [← limit_component_identity]
  exact (martingale_type_via_monotone_linear_growth.projection_distance_contraction _ _ s).trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))
theorem circumcenter_commutes_with_morphism {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : norm_from_origin (limit_of_frobenius_twists p N (fun v => d.to_module_map (z v)) s) ≤ norm_from_origin (limit_of_frobenius_twists p N z s)) :
    d.to_module_map (limit_of_frobenius_twists p N z s) = limit_of_frobenius_twists p N (fun v => d.to_module_map (z v)) s := by
  have he : norm_from_origin (limit_of_frobenius_twists p N (fun v => d.to_module_map (z v)) s) = norm_from_origin (limit_of_frobenius_twists p N z s) := le_antisymm h (valuation_monotone_under_morphism p N z s d s)
  simpa [he] using circumcenter_let_statement p N z d h3 hs
end entropy_decomposition_determinant.probabilistic_independence_bounds
