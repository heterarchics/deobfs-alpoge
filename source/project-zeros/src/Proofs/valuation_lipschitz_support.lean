module
public import Proofs.rat_integral_functional
public import Proofs.eventual_field_ext_property
public import Proofs.uniform_approximation_bound
public import Proofs.field_ext_coprime_decomposition
public import Proofs.approximate_point_nearby
import Proofs.projection_orth_decomp
import Proofs.step_function_integration
import Proofs.riemann_sum_norm_bounds
import Proofs.bounded_path_discretization
import Proofs.step_function_norm_bounds
import Proofs.ball_truncation_lattice
import Proofs.group_action_independence
import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace valuation_lipschitz_support_properties
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sub_unit_trivial (h : Ext L) : top_val (h.W.M.Sub Unit) = 1 := by
  rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass

theorem h_nonneg_sieve_error_offset_bounds (h : Ext L) (p : place_type_measure_minkowski_constructions L) : 0 ≤ h.normalized_log_norm_field_ext_galois_submodule p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

def trivial_valuation_valuation_lipschitz_support_properties (h : masking_structure L) : h.geometric_data := ⟨∅, fun _ => filtration_data_field_galois_approximation.o, fun p => (h.pair_equiv_fin_mul p).rank_zero_eq_zero⟩

theorem trivial_valuation_eval_eq_norm (h : masking_structure L) (y : h.W.M.F) : h.corrected_integral_def (trivial_valuation_valuation_lipschitz_support_properties h) y = h.rat_integral_def y := by
  simp [masking_structure.corrected_integral_def, trivial_valuation_valuation_lipschitz_support_properties]

theorem bilipschitz_bilinear_form (h : masking_structure L) (p : place_type_measure_minkowski_constructions L) (y y' : h.W.M.F) (n : (h.pair_equiv_fin_mul p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X)
    (hn : (h.pair_equiv_fin_mul p).lub_value n = 0) :
    |(h.pair_equiv_fin_mul p).b y n - (h.pair_equiv_fin_mul p).b y' n| ≤ dist y y' * dist n filtration_data_field_galois_approximation.o := by
  have key := ((h.pair_equiv_fin_mul p).g_lipschitz_and_bilinear_bound y y').2.2.2.2 n filtration_data_field_galois_approximation.o hn (h.pair_equiv_fin_mul p).rank_zero_eq_zero
  simp only [(h.pair_equiv_fin_mul p).b_at_origin_is_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (sub_unit_trivial h.toExt) y y') dist_nonneg)

theorem valuation_lipschitz_bound_valuation_lipschitz_support_properties (h : masking_structure L) (ν : h.geometric_data) (y y' : h.W.M.F) (K : ℝ) (hK : h.rat_integral_def y' ≤ h.rat_integral_def y + K) :
    h.corrected_integral_def ν y' ≤ h.corrected_integral_def ν y + K + dist y' y * h.weighted_log_distance ν := by
  unfold masking_structure.corrected_integral_def masking_structure.weighted_log_distance
  have key : ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b y (ν.n p) -
      ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b y' (ν.n p) ≤
      dist y' y * ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) filtration_data_field_galois_approximation.o := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hb := bilipschitz_bilinear_form h p y y' (ν.n p) (ν.lub_value p)
    rw [dist_comm y y'] at hb
    have hw := h_nonneg_sieve_error_offset_bounds h.toExt p
    calc h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b y (ν.n p) - h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b y' (ν.n p)
        = h.normalized_log_norm_field_ext_galois_submodule p * ((h.pair_equiv_fin_mul p).b y (ν.n p) - (h.pair_equiv_fin_mul p).b y' (ν.n p)) := by ring
      _ ≤ h.normalized_log_norm_field_ext_galois_submodule p * (dist y' y * dist (ν.n p) filtration_data_field_galois_approximation.o) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hw
      _ = dist y' y * (h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) filtration_data_field_galois_approximation.o) := by ring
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

theorem projection_reduces_norm (h : Ext L) (y : h.W.M.F) : norm_from_origin (proj_onto_set y) ≤ norm_from_origin y := by
  obtain ⟨hN, second_component_5, -⟩ := h.orthogonal_decomposition_properties_field_ext_galois_submodule y
  have hip := (h.zero_iff_projection_zero (h.frobenius_power_apply y)).1 hN _ (h.quotient_map_is_additive_and_homogeneous y y 0 1).1
  have hsq := norm_sq_expansion (h.frobenius_power_apply y) (proj_onto_set y)
  rw [← second_component_5, hip] at hsq
  nlinarith [norm_nonneg_normed_cone_structure_3 (proj_onto_set y), norm_nonneg_normed_cone_structure_3 y, sq_nonneg (norm_from_origin (h.frobenius_power_apply y))]

theorem norm_of_projection_le_dist (h : Ext L) (u u' : h.W.M.F) : norm_from_origin (proj_onto_set u) ≤ norm_from_origin (proj_onto_set u') + dist u u' :=
  weighted_triple_approximation.norm_of_projection_le_self u u'

end valuation_lipschitz_support_properties

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem eventually_holds_above_threshold : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.approximation_extension_property_field_ext_reduction_map supported_by_K_only := by
  classical
  obtain ⟨c0, hc0⟩ := h.toExt.exists_approximation_with_bound_field_ext_galois_submodule
  obtain ⟨tower_height_base, h_nonvanishing_5⟩ := h.uniform_measure_on_symmetric_interval
  have hd : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have e := Module.finrank_pos (R := ℚ) (M := L)
    rw [Module.finrank_eq_card_basis h.b] at e
    exact_mod_cast e
  set quadratic_form_bounds_and_norm_estimates : ℝ := 8 * (Fintype.card h.D : ℝ) ^ 2 with h_norm_bound_45
  have h_d8_ge_one : 8 ≤ quadratic_form_bounds_and_norm_estimates := by nlinarith
  set index_three := max tower_height_base 0 with h_index_def
  have corollary_Q : 0 ≤ index_three := le_max_right _ _
  have hB0 : h.joint_deficiency_lower_bound index_three := h_nonvanishing_5 index_three (le_max_left _ _)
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
  set theta_nonvanishing_teichmuller_lift_congruence := norm_from_origin (proj_onto_set y) with h_theta_def_2
  have h_norm_nonneg_3 : 0 ≤ theta_nonvanishing_teichmuller_lift_congruence := norm_nonneg_normed_cone_structure_3 _
  have h_siegel_exists : theta_nonvanishing_teichmuller_lift_congruence ≤ R :=
    (valuation_lipschitz_support_properties.projection_reduces_norm h.toExt y).trans (lattice_element_bounds_and_evaluations.bound_implies_norm_leq hm r_nonneg hy.range)
  obtain ⟨φ, J, gal_embeddings_transitivity, h_max_ideal_prop, h_subset_product_empty, j_squared_eq_neg_one, card_le_k, hN, h_phi_d_ne_zero⟩ := hc0 y I₀ hy.mean
  rw [← h_theta_def_2] at card_le_k h_phi_d_ne_zero
  set ε := δ / 8 with set_eps
  have hε : 0 < ε := by positivity
  set geometric_fiber_pullbacks := quadratic_form_bounds_and_norm_estimates * R + 2 * ε with h_fiber_def
  obtain ⟨yr, h_yr, yr_bound, h_15, h_obtain_7, h_last_component_32⟩ :=
    approximate_point_existence_2.approximate_point_existence h.toExt (R' := geometric_fiber_pullbacks) hε hy.fin hy.range (by nlinarith) hI
  obtain ⟨range_characterization_of_embedding, h_range_char, h_embedding_property_2, h_embedding_property, h_embedding_prop, h_embedding⟩ :=
    approximate_point_existence_2.approximate_point_existence h.toExt (R' := geometric_fiber_pullbacks) hε gal_embeddings_transitivity card_le_k (by nlinarith) h_subset_product_empty
  have epsilon_bound_2 : ε ≤ geometric_fiber_pullbacks := by nlinarith
  clear_value theta_nonvanishing_teichmuller_lift_congruence ε geometric_fiber_pullbacks
  have height_product_bound_height_invariance_and_dependence := hB0 yr range_characterization_of_embedding ε geometric_fiber_pullbacks hε epsilon_bound_2 h_yr h_range_char yr_bound h_embedding_property_2 (valuation_lipschitz_support_properties.trivial_valuation_valuation_lipschitz_support_properties h) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero, valuation_lipschitz_support_properties.trivial_valuation_eval_eq_norm] at height_product_bound_height_invariance_and_dependence
  set z := yr ⊞₂ range_characterization_of_embedding with z_def
  have h_factorization_2 : h.finite_step_range_condition z := h.subadditivity_of_evaluation h_yr h_range_char
  have h_coord_3 : step_function_threshold_probabilistic_independence_bounds z (2 * geometric_fiber_pullbacks) := step_function_threshold_probabilistic_independence_bounds.add_bounded_doubles_radius ⟨yr_bound.2.1, yr_bound.2.2⟩ ⟨h_embedding_property_2.2.1, h_embedding_property_2.2.2⟩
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
  have hr := Ext.IsRat.is_rat_of (h := h.toExt) h_factorization_2 h_coord_3
  set x := y ⊞₂ φ with h_x_def
  have hxm : x.step_mean = 0 := by rw [h_x_def, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy.mean, h_max_ideal_prop, add_zero]
  have det_nonzero : dist z x ≤ 4 * ε := by
    have := op_lipschitz yr range_characterization_of_embedding y φ
    linarith
  have h_renamed : dist z.is_rat_of x ≤ 4 * ε := ((probabilistic_independence_bounds.proj_dist_le_dist hm z hxm).1).trans det_nonzero
  have phi_coeff_eq : norm_from_origin φ ≤ quadratic_form_bounds_and_norm_estimates * theta_nonvanishing_teichmuller_lift_congruence := lattice_element_bounds_and_evaluations.bound_implies_norm_leq hm (by positivity) card_le_k
  have h_dist_eq_norm : dist x y = norm_from_origin φ := by rw [dist_comm]; exact dist_op_right y φ
  have hdist : dist z.is_rat_of y ≤ quadratic_form_bounds_and_norm_estimates * theta_nonvanishing_teichmuller_lift_congruence + 4 * ε := by
    have := dist_triangle z.is_rat_of x y
    linarith
  have h_proj_zero : proj_onto_set x = 0 := (probabilistic_independence_bounds.zero_iff_projection_zero x).1 hN
  have lift_exists : norm_from_origin (proj_onto_set z.is_rat_of) ≤ 4 * ε := by
    have := valuation_lipschitz_support_properties.norm_of_projection_le_dist h.toExt z.is_rat_of x
    rw [h_proj_zero, norm_zero_normed_cone_structure_3] at this
    linarith
  set Λ := Real.log (2 * R / δ) with h_lambda_def
  have hΛ : Real.log 2 ≤ Λ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have h_norm_nonzero : 0 ≤ Λ := h_log_two_nonneg.le.trans hΛ
  clear_value Λ
  have h_pow_two_bound_2 : 2 * ε ≤ R := by rw [set_eps]; linarith
  have h_fiber_bound_4 : geometric_fiber_pullbacks ≤ (quadratic_form_bounds_and_norm_estimates + 1) * R := by rw [h_fiber_def]; linarith
  have h_fiber_pos : 0 < geometric_fiber_pullbacks := hε.trans_le epsilon_bound_2
  have complexification_tensor_lift : Real.log (2 * geometric_fiber_pullbacks / ε) ≤ Real.log (8 * (quadratic_form_bounds_and_norm_estimates + 1)) + Λ := by
    rw [h_lambda_def, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    calc 2 * geometric_fiber_pullbacks / ε = 16 * geometric_fiber_pullbacks / δ := by rw [set_eps]; field_simp; ring
      _ ≤ 16 * ((quadratic_form_bounds_and_norm_estimates + 1) * R) / δ := div_le_div_of_nonneg_right (by nlinarith) hδ.le
      _ = 8 * (quadratic_form_bounds_and_norm_estimates + 1) * (2 * R / δ) := by    ring
  have hL2 : Real.log (8 * (quadratic_form_bounds_and_norm_estimates + 1)) ≤ Real.log (8 * (quadratic_form_bounds_and_norm_estimates + 1)) / Real.log 2 * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h_log_two_nonneg]
    exact mul_le_mul_of_nonneg_left hΛ log_eight_eq
  have hL : Real.log (2 * geometric_fiber_pullbacks / ε) ≤ M * Λ := by
    calc Real.log (2 * geometric_fiber_pullbacks / ε) ≤ Real.log (8 * (quadratic_form_bounds_and_norm_estimates + 1)) + Λ := complexification_tensor_lift
      _ ≤ Real.log (8 * (quadratic_form_bounds_and_norm_estimates + 1)) / Real.log 2 * Λ + Λ := by linarith
      _ = M * Λ := by rw [matrix_def_proof]; ring
  have l_pos : 0 ≤ Real.log (2 * geometric_fiber_pullbacks / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h_nonneg_bound_3 : 0 ≤ quadratic_form_bounds_and_norm_estimates + 1 := by linarith only [h_d8_ge_one]
  have h_log_bound_15 : index_three * geometric_fiber_pullbacks * Real.log (2 * geometric_fiber_pullbacks / ε) ≤ index_three * (quadratic_form_bounds_and_norm_estimates + 1) * M * (R * Λ) := by
    calc index_three * geometric_fiber_pullbacks * Real.log (2 * geometric_fiber_pullbacks / ε) ≤ index_three * ((quadratic_form_bounds_and_norm_estimates + 1) * R) * (M * Λ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_fiber_bound_4 corollary_Q) hL l_pos (mul_nonneg corollary_Q (mul_nonneg h_nonneg_bound_3 r_nonneg))
      _ = index_three * (quadratic_form_bounds_and_norm_estimates + 1) * M * (R * Λ) := by ring
  have height_sum_bound_4 : h.rat_integral_def range_characterization_of_embedding ≤ |c0| / Real.log 2 * (R * Λ) := by
    have h1 : c0 * theta_nonvanishing_teichmuller_lift_congruence ≤ |c0| * R :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) h_norm_nonneg_3).trans (mul_le_mul_of_nonneg_left h_siegel_exists (abs_nonneg _))
    have h2 : |c0| * R ≤ |c0| / Real.log 2 * (R * Λ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h_log_two_nonneg]
      have e := mul_le_mul_of_nonneg_left hΛ (mul_nonneg (abs_nonneg c0) r_nonneg)
      have e' : |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e
      calc |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e'
        _ = |c0| * (R * Λ) := by ring
    linarith only [h1, h2, h_embedding_prop, h_phi_d_ne_zero]
  have r_lambda_nonneg : 0 ≤ R * Λ := mul_nonneg r_nonneg h_norm_nonzero
  have k_le_supported : K ≤ supported_by_K_only := by linarith only [supported_by_k_3, h_d8_ge_one, hK]
  have height_sum_bound_3 : h.rat_integral_def z ≤ h.rat_integral_def y + supported_by_K_only * R * Λ := by
    have e2 : K * (R * Λ) ≤ supported_by_K_only * (R * Λ) := mul_le_mul_of_nonneg_right k_le_supported r_lambda_nonneg
    have eval_rename_sum_inr_eq_aeval_map : K * (R * Λ) = index_three * (quadratic_form_bounds_and_norm_estimates + 1) * M * (R * Λ) + |c0| / Real.log 2 * (R * Λ) := by rw [h_k_def_2]; ring
    have : supported_by_K_only * R * Λ = supported_by_K_only * (R * Λ) := by ring
    rw [this]
    linarith only [e2, eval_rename_sum_inr_eq_aeval_map, height_product_bound_height_invariance_and_dependence, h_obtain_7, height_sum_bound_4, h_log_bound_15]
  have h_approx_bound_24 : h.rat_integral_def z.is_rat_of ≤ h.rat_integral_def y + supported_by_K_only * R * Λ := hr.ht.trans height_sum_bound_3
  have hcR : (2 * quadratic_form_bounds_and_norm_estimates + 3) * R ≤ supported_by_K_only * R := mul_le_mul_of_nonneg_right (by linarith only [supported_by_k_3, hK]) r_nonneg
  have h_cont_diff_3 : quadratic_form_bounds_and_norm_estimates * theta_nonvanishing_teichmuller_lift_congruence ≤ supported_by_K_only * theta_nonvanishing_teichmuller_lift_congruence := mul_le_mul_of_nonneg_right (by linarith only [supported_by_k_3, hK, h_d8_ge_one]) h_norm_nonneg_3
  have h_eps_lt : 8 * ε = δ := by rw [set_eps]; ring
  refine ⟨z.is_rat_of, J, j_squared_eq_neg_one, valuation_lipschitz_support_properties.support_of_neg (valuation_lipschitz_support_properties.support_of_sum h_15 h_embedding_property), ?_, ?_, ?_, ?_⟩
  · refine hr.mono ?_ ?_
    · have e : 2 * geometric_fiber_pullbacks = 2 * (quadratic_form_bounds_and_norm_estimates * R) + 4 * ε := by rw [h_fiber_def]; ring
      linarith only [e, obtain_decomp, hcR, h_eps_lt, hδ1, hR]
    · linarith only [hy.ht, height_sum_bound_3]
  · linarith only [hdist, h_cont_diff_3, h_eps_lt, hε]
  · linarith only [lift_exists, h_eps_lt, hε]
  · intro ν
    exact valuation_lipschitz_support_properties.valuation_lipschitz_bound_valuation_lipschitz_support_properties h ν y z.is_rat_of _ h_approx_bound_24

end masking_structure


end additive_combinatorics_sieve.Field
