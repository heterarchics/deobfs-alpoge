module
public import Proofs.vojta_integral_functional
public import Proofs.eventual_field_threshold
public import Proofs.span_approximation
public import Proofs.field_ext_coprime
public import Proofs.approximate_point_existence
import Proofs.projection_orth_decomp
import Proofs.step_function_integration_2
import Proofs.riemann_sum_norm_bounds
import Proofs.bounded_path_discretization
import Proofs.step_function_norm_bounds
import Proofs.ball_truncation_lattice
import Proofs.group_action_independence
import Proofs.normed_cone_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace valuation_lipschitz_support_properties
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sub_unit_trivial (h : Ext L) : lift_sum_formula (h.W.M.Sub Unit) = 1 := by
  rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass

theorem nonnegativity_of_h_function (h : Ext L) (p : transcendental_witness L) : 0 ≤ h.normalized_log_norm_field_ext_galois_submodule p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

def trivial_valuation_valuation_lipschitz_support_properties (h : masking_structure L) : h.geometric_data := ⟨∅, fun _ => chain_of_boxes.o, fun p => (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).rank_zero_eq_zero⟩

theorem trivial_valuation_eval_eq_norm (h : masking_structure L) (y : h.W.M.F) : h.corrected_integral_def (trivial_valuation_valuation_lipschitz_support_properties h) y = h.conductor_sum y := by
  simp [masking_structure.corrected_integral_def, trivial_valuation_valuation_lipschitz_support_properties]

theorem bilipschitz_bilinear_form (h : masking_structure L) (p : transcendental_witness L) (y y' : h.W.M.F) (n : (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X)
    (hn : (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).atom_2 n = 0) :
    |(h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y n - (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y' n| ≤ dist y y' * dist n chain_of_boxes.o := by
  have key := ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).g_lipschitz_and_bilinear_bound y y').2.2.2.2 n chain_of_boxes.o hn (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).rank_zero_eq_zero
  simp only [(h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b_at_origin_is_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (sub_unit_trivial h.toExt) y y') dist_nonneg)

theorem valuation_lipschitz_bound_valuation_lipschitz_support_properties (h : masking_structure L) (ν : h.geometric_data) (y y' : h.W.M.F) (K : ℝ) (hK : h.conductor_sum y' ≤ h.conductor_sum y + K) :
    h.corrected_integral_def ν y' ≤ h.corrected_integral_def ν y + K + dist y' y * h.weighted_log_distance ν := by
  unfold masking_structure.corrected_integral_def masking_structure.weighted_log_distance
  have key : ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y (ν.n p) -
      ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y' (ν.n p) ≤
      dist y' y * ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) chain_of_boxes.o := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hb := bilipschitz_bilinear_form h p y y' (ν.n p) (ν.atom_2 p)
    rw [dist_comm y y'] at hb
    have hw := nonnegativity_of_h_function h.toExt p
    calc h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y (ν.n p) - h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y' (ν.n p)
        = h.normalized_log_norm_field_ext_galois_submodule p * ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y (ν.n p) - (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y' (ν.n p)) := by ring
      _ ≤ h.normalized_log_norm_field_ext_galois_submodule p * (dist y' y * dist (ν.n p) chain_of_boxes.o) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hw
      _ = dist y' y * (h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) chain_of_boxes.o) := by ring
  linarith

theorem support_subset_monotone {h : Ext L} {K K' : Finset pair_index_type_entropy_decomposition_determinant} {x : h.W.M.F} (hK : K ⊆ K') (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K x) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K' x :=
  fun g I' hg hd => hx g I' hg (hd.mono_left hK)

theorem support_of_neg {h : Ext L} {K : Finset pair_index_type_entropy_decomposition_determinant} {x : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K x) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K x.is_rat_of := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e ⊢
  simp only [step_function_structure_entropy_decomposition_determinant.is_rat_of, admissible_structure_entropy_decomposition_determinant.commutes_with_group_action, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2, e]

theorem support_of_sum {h : Ext L} {K K' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K x) (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K' x') :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := support_subset_monotone Finset.subset_union_left hx g I' hg hd
  have e' := support_subset_monotone Finset.subset_union_right hx' g I' hg hd
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e e' ⊢
  rw [admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action, e, e']

theorem projection_reduces_norm (h : Ext L) (y : h.W.M.F) : p_adic_norm_formula (proj_onto_set y) ≤ p_adic_norm_formula y := by
  obtain ⟨hN, second_component_2, -⟩ := h.orthogonal_decomposition_properties_field_ext_galois_submodule y
  have hip := (h.zero_iff_projection_zero (h.real_cast_bound_at_level y)).1 hN _ (h.quotient_map_is_additive_and_homogeneous y y 0 1).1
  have hsq := norm_sq_expansion (h.real_cast_bound_at_level y) (proj_onto_set y)
  rw [← second_component_2, hip] at hsq
  nlinarith [norm_nonneg_normed_cone_structure_3 (proj_onto_set y), norm_nonneg_normed_cone_structure_3 y, sq_nonneg (p_adic_norm_formula (h.real_cast_bound_at_level y))]

theorem norm_of_projection_le_dist (h : Ext L) (u u' : h.W.M.F) : p_adic_norm_formula (proj_onto_set u) ≤ p_adic_norm_formula (proj_onto_set u') + dist u u' :=
  weighted_triple_approximation.norm_triangle_inequality_via_projection u u'

end valuation_lipschitz_support_properties

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem eventually_holds_above_threshold : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.approximation_extension_property_field_ext_reduction_map supported_by_K_only := by
  classical
  obtain ⟨c0, hc0⟩ := h.toExt.exists_approximation_with_bound_field_ext_galois_submodule
  obtain ⟨inverse_jacobian_column, h_nonvanishing_6⟩ := h.uniform_measure_on_symmetric_interval
  have hd : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have e := Module.finrank_pos (R := ℚ) (M := L)
    rw [Module.finrank_eq_card_basis h.b] at e
    exact_mod_cast e
  set quadratic_form_bounds_and_norm_estimates : ℝ := 8 * (Fintype.card h.D : ℝ) ^ 2 with h_norm_bound_34
  have h_d8_ge_one : 8 ≤ quadratic_form_bounds_and_norm_estimates := by nlinarith
  set index_three := max inverse_jacobian_column 0 with h_index_def
  have corollary_Q : 0 ≤ index_three := le_max_right _ _
  have hB0 : h.triangle_and_distance_bounds index_three := h_nonvanishing_6 index_three (le_max_left _ _)
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := 1 + Real.log (8 * (quadratic_form_bounds_and_norm_estimates + 1)) / Real.log 2 with matrix_def_proof
  have log_eight_eq : 0 ≤ Real.log (8 * (quadratic_form_bounds_and_norm_estimates + 1)) := Real.log_nonneg (by nlinarith)
  have hM : 0 ≤ M := by positivity
  set K : ℝ := index_three * (quadratic_form_bounds_and_norm_estimates + 1) * M + |c0| / Real.log 2 with h_k_def_2
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * quadratic_form_bounds_and_norm_estimates + 3 + K, fun supported_by_K_only supported_by_k_3 => ?_⟩
  intro y R B δ I I₀ hy hI hR hδ hδ1
  clear_value quadratic_form_bounds_and_norm_estimates index_three M K
  have hm := valuation_lipschitz_support_properties.sub_unit_trivial h.toExt
  have r_nonneg : 0 ≤ R := by linarith
  set theta_nonvanishing_teichmuller_lift_congruence := p_adic_norm_formula (proj_onto_set y) with h_theta_def_2
  have h_norm_nonneg : 0 ≤ theta_nonvanishing_teichmuller_lift_congruence := norm_nonneg_normed_cone_structure_3 _
  have h_siegel_exists : theta_nonvanishing_teichmuller_lift_congruence ≤ R :=
    (valuation_lipschitz_support_properties.projection_reduces_norm h.toExt y).trans (lattice_element_bounds_and_evaluations.bound_implies_norm_leq hm r_nonneg hy.range)
  obtain ⟨φ, J, gal_embeddings_transitivity, h_max_ideal_prop, h_subset_product_empty, j_squared_eq_neg_one, card_le_k, hN, h_phi_d_ne_zero⟩ := hc0 y I₀ hy.mean
  rw [← h_theta_def_2] at card_le_k h_phi_d_ne_zero
  set ε := δ / 8 with set_eps
  have hε : 0 < ε := by positivity
  set bad_reduction_condition := quadratic_form_bounds_and_norm_estimates * R + 2 * ε with h_fiber_def
  obtain ⟨yr, h_yr, yr_bound, h_20, h_obtain_11, h_last_component_20⟩ :=
    approximate_point_existence_2.approximate_point_existence h.toExt (R' := bad_reduction_condition) hε hy.fin hy.range (by nlinarith) hI
  obtain ⟨range_characterization_of_embedding, h_range_char, h_embedding_property_2, h_embedding_property, h_embedding_prop, h_embedding⟩ :=
    approximate_point_existence_2.approximate_point_existence h.toExt (R' := bad_reduction_condition) hε gal_embeddings_transitivity card_le_k (by nlinarith) h_subset_product_empty
  have epsilon_bound_4 : ε ≤ bad_reduction_condition := by nlinarith
  clear_value theta_nonvanishing_teichmuller_lift_congruence ε bad_reduction_condition
  have height_product_bound_height_invariance_and_dependence := hB0 yr range_characterization_of_embedding ε bad_reduction_condition hε epsilon_bound_4 h_yr h_range_char yr_bound h_embedding_property_2 (valuation_lipschitz_support_properties.trivial_valuation_valuation_lipschitz_support_properties h) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero, valuation_lipschitz_support_properties.trivial_valuation_eval_eq_norm] at height_product_bound_height_invariance_and_dependence
  set z := yr ⊞₂ range_characterization_of_embedding with z_def
  have h_factorization_3 : h.finite_step_range_condition z := h.subadditivity_of_evaluation h_yr h_range_char
  have h_coord_2 : step_function_threshold_probabilistic_independence_bounds z (2 * bad_reduction_condition) := step_function_threshold_probabilistic_independence_bounds.add_bounded_doubles_radius ⟨yr_bound.2.1, yr_bound.2.2⟩ ⟨h_embedding_property_2.2.1, h_embedding_property_2.2.2⟩
  have monomial_degree_lt : |yr.step_mean| ≤ 2 * ε := by
    have e := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm yr y
    rw [hy.mean, sub_zero] at e
    linarith
  have h_lin_indep_smul : |range_characterization_of_embedding.step_mean| ≤ 2 * ε := by
    have e := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm range_characterization_of_embedding φ
    rw [h_max_ideal_prop, sub_zero] at e
    linarith
  have obtain_decomp : |z.step_mean| ≤ 4 * ε := by
    rw [z_def, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
    have := abs_add_le yr.step_mean range_characterization_of_embedding.step_mean
    linarith
  have hr := Ext.IsRat.is_rat_of (h := h.toExt) h_factorization_3 h_coord_2
  set x := y ⊞₂ φ with h_x_def
  have hxm : x.step_mean = 0 := by rw [h_x_def, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy.mean, h_max_ideal_prop, add_zero]
  have det_nonzero : dist z x ≤ 4 * ε := by
    have := shift_preserves_distance_orthogonal_shift_algebra yr range_characterization_of_embedding y φ
    linarith
  have h_renamed : dist z.is_rat_of x ≤ 4 * ε := ((probabilistic_independence_bounds.proj_dist_le_dist hm z hxm).1).trans det_nonzero
  have phi_coeff_eq : p_adic_norm_formula φ ≤ quadratic_form_bounds_and_norm_estimates * theta_nonvanishing_teichmuller_lift_congruence := lattice_element_bounds_and_evaluations.bound_implies_norm_leq hm (by positivity) card_le_k
  have h_dist_eq_norm : dist x y = p_adic_norm_formula φ := by rw [dist_comm]; exact dist_op_right y φ
  have hdist : dist z.is_rat_of y ≤ quadratic_form_bounds_and_norm_estimates * theta_nonvanishing_teichmuller_lift_congruence + 4 * ε := by
    have := dist_triangle z.is_rat_of x y
    linarith
  have h_proj_zero : proj_onto_set x = 0 := (probabilistic_independence_bounds.zero_iff_projection_zero x).1 hN
  have lift_exists : p_adic_norm_formula (proj_onto_set z.is_rat_of) ≤ 4 * ε := by
    have := valuation_lipschitz_support_properties.norm_of_projection_le_dist h.toExt z.is_rat_of x
    rw [h_proj_zero, norm_zero_normed_cone_structure_3] at this
    linarith
  set Λ := Real.log (2 * R / δ) with h_lambda_def
  have hΛ : Real.log 2 ≤ Λ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have h_norm_nonzero : 0 ≤ Λ := h_log_two_nonneg.le.trans hΛ
  clear_value Λ
  have h_pow_two_bound : 2 * ε ≤ R := by rw [set_eps]; linarith
  have h_fiber_bound_6 : bad_reduction_condition ≤ (quadratic_form_bounds_and_norm_estimates + 1) * R := by rw [h_fiber_def]; linarith
  have h_fiber_pos : 0 < bad_reduction_condition := hε.trans_le epsilon_bound_4
  have complexification_tensor_lift_2 : Real.log (2 * bad_reduction_condition / ε) ≤ Real.log (8 * (quadratic_form_bounds_and_norm_estimates + 1)) + Λ := by
    rw [h_lambda_def, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    calc 2 * bad_reduction_condition / ε = 16 * bad_reduction_condition / δ := by rw [set_eps]; field_simp; ring
      _ ≤ 16 * ((quadratic_form_bounds_and_norm_estimates + 1) * R) / δ := div_le_div_of_nonneg_right (by nlinarith) hδ.le
      _ = 8 * (quadratic_form_bounds_and_norm_estimates + 1) * (2 * R / δ) := by    ring
  have hL2 : Real.log (8 * (quadratic_form_bounds_and_norm_estimates + 1)) ≤ Real.log (8 * (quadratic_form_bounds_and_norm_estimates + 1)) / Real.log 2 * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h_log_two_nonneg]
    exact mul_le_mul_of_nonneg_left hΛ log_eight_eq
  have hL : Real.log (2 * bad_reduction_condition / ε) ≤ M * Λ := by
    calc Real.log (2 * bad_reduction_condition / ε) ≤ Real.log (8 * (quadratic_form_bounds_and_norm_estimates + 1)) + Λ := complexification_tensor_lift_2
      _ ≤ Real.log (8 * (quadratic_form_bounds_and_norm_estimates + 1)) / Real.log 2 * Λ + Λ := by linarith
      _ = M * Λ := by rw [matrix_def_proof]; ring
  have l_pos : 0 ≤ Real.log (2 * bad_reduction_condition / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h_nonneg_bound : 0 ≤ quadratic_form_bounds_and_norm_estimates + 1 := by linarith only [h_d8_ge_one]
  have h_log_bound_4 : index_three * bad_reduction_condition * Real.log (2 * bad_reduction_condition / ε) ≤ index_three * (quadratic_form_bounds_and_norm_estimates + 1) * M * (R * Λ) := by
    calc index_three * bad_reduction_condition * Real.log (2 * bad_reduction_condition / ε) ≤ index_three * ((quadratic_form_bounds_and_norm_estimates + 1) * R) * (M * Λ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_fiber_bound_6 corollary_Q) hL l_pos (mul_nonneg corollary_Q (mul_nonneg h_nonneg_bound r_nonneg))
      _ = index_three * (quadratic_form_bounds_and_norm_estimates + 1) * M * (R * Λ) := by ring
  have height_sum_bound_4 : h.conductor_sum range_characterization_of_embedding ≤ |c0| / Real.log 2 * (R * Λ) := by
    have h1 : c0 * theta_nonvanishing_teichmuller_lift_congruence ≤ |c0| * R :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) h_norm_nonneg).trans (mul_le_mul_of_nonneg_left h_siegel_exists (abs_nonneg _))
    have h2 : |c0| * R ≤ |c0| / Real.log 2 * (R * Λ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h_log_two_nonneg]
      have e := mul_le_mul_of_nonneg_left hΛ (mul_nonneg (abs_nonneg c0) r_nonneg)
      have e' : |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e
      calc |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e'
        _ = |c0| * (R * Λ) := by ring
    linarith only [h1, h2, h_embedding_prop, h_phi_d_ne_zero]
  have r_lambda_nonneg : 0 ≤ R * Λ := mul_nonneg r_nonneg h_norm_nonzero
  have k_le_supported : K ≤ supported_by_K_only := by linarith only [supported_by_k_3, h_d8_ge_one, hK]
  have height_sum_bound_3 : h.conductor_sum z ≤ h.conductor_sum y + supported_by_K_only * R * Λ := by
    have e2 : K * (R * Λ) ≤ supported_by_K_only * (R * Λ) := mul_le_mul_of_nonneg_right k_le_supported r_lambda_nonneg
    have g_inverse_lipschitz : K * (R * Λ) = index_three * (quadratic_form_bounds_and_norm_estimates + 1) * M * (R * Λ) + |c0| / Real.log 2 * (R * Λ) := by rw [h_k_def_2]; ring
    have : supported_by_K_only * R * Λ = supported_by_K_only * (R * Λ) := by ring
    rw [this]
    linarith only [e2, g_inverse_lipschitz, height_product_bound_height_invariance_and_dependence, h_obtain_11, height_sum_bound_4, h_log_bound_4]
  have h_approx_bound_22 : h.conductor_sum z.is_rat_of ≤ h.conductor_sum y + supported_by_K_only * R * Λ := hr.ht.trans height_sum_bound_3
  have hcR : (2 * quadratic_form_bounds_and_norm_estimates + 3) * R ≤ supported_by_K_only * R := mul_le_mul_of_nonneg_right (by linarith only [supported_by_k_3, hK]) r_nonneg
  have h_cont_diff_7 : quadratic_form_bounds_and_norm_estimates * theta_nonvanishing_teichmuller_lift_congruence ≤ supported_by_K_only * theta_nonvanishing_teichmuller_lift_congruence := mul_le_mul_of_nonneg_right (by linarith only [supported_by_k_3, hK, h_d8_ge_one]) h_norm_nonneg
  have h_eps_lt : 8 * ε = δ := by rw [set_eps]; ring
  refine ⟨z.is_rat_of, J, j_squared_eq_neg_one, valuation_lipschitz_support_properties.support_of_neg (valuation_lipschitz_support_properties.support_of_sum h_20 h_embedding_property), ?_, ?_, ?_, ?_⟩
  · refine hr.mono ?_ ?_
    · have e : 2 * bad_reduction_condition = 2 * (quadratic_form_bounds_and_norm_estimates * R) + 4 * ε := by rw [h_fiber_def]; ring
      linarith only [e, obtain_decomp, hcR, h_eps_lt, hδ1, hR]
    · linarith only [hy.ht, height_sum_bound_3]
  · linarith only [hdist, h_cont_diff_7, h_eps_lt, hε]
  · linarith only [lift_exists, h_eps_lt, hε]
  · intro ν
    exact valuation_lipschitz_support_properties.valuation_lipschitz_bound_valuation_lipschitz_support_properties h ν y z.is_rat_of _ h_approx_bound_22

end masking_structure


end additive_combinatorics_sieve.Field
