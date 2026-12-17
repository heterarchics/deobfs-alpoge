module
public import Proofs.witt_vector_modular_forms
public import Proofs.equidistribution_valuation_norm
public import Proofs.cone_truncation_bounds
public import Proofs.witt_vector_teichmuller_3
public import Proofs.cone_eval_mod_p
public import Proofs.det_truncation_invariance
public import Proofs.binomial_triangular_matrix
public import Proofs.gauge_function_additivity
public import Proofs.cone_decomposition_validity
public import Proofs.martingale_eval_projection
public import Proofs.modular_pair_splitting
public import Proofs.inner_product_identities
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Proofs.zmod_coeff_map_surjective
import Proofs.teichmuller_rep_linear_map

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

namespace onepoint_smul_action_compat

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}

omit [W.IsDense] in
theorem onepoint_coe_some_gl2_action_invariance (v : ℤ) : option_int_type.def_height_bounds_and_constructions_3 p (some v) = ((v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  show ((algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (v : ZMod p) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = _
  rw [map_intCast]

omit [W.IsDense] in
theorem onepoint_coe_none_is_infinity_gl2_action_invariance : option_int_type.def_height_bounds_and_constructions_3 p none = (OnePoint.infty : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := rfl

omit [W.IsDense] in
theorem onepoint_smul_eq_add [DecidableEq (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)] (v s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    unipotent_matrix v • (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = ((s + v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [unipotent_matrix, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem zero_left_id_onepoint_smul_action_compat {R : Type*} [CommRing R] (v : R) (y : Fin (r + 1) → R) : binomial_power_matrix (0 : R) (binomial_power_matrix v y) = binomial_power_matrix v y := by
  simp only [binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, zero_add]

variable {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
theorem eval_at_zero_onepoint_smul_action_compat (a : mono_data r) (v : ℤ) :
    cone_with_integer_shift S n a (fun ω => binomial_power_matrix (v : ZMod (p ^ n)) (Z ω)) 0 = cone_with_integer_shift S n a Z v := by
  unfold cone_with_integer_shift
  congr 1
  funext ω
  rw [Int.cast_zero, zero_left_id_onepoint_smul_action_compat]

theorem smul_linearity_onepoint_smul_action_compat_2 {a : mono_data r} (ha : all_satisfy_predicate n a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (t : ℝ≥0) (v : ℤ) :
    cone_with_integer_shift S n (t • a) Z v = t • cone_with_integer_shift S n a Z v := by
  unfold cone_with_integer_shift
  exact additive_combinatorics_sieve.Cone.smul_rational_approximation_construction S ha t (finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)

theorem smul_linearity_onepoint_smul_action_compat_3 {a : mono_data r} (ha : all_satisfy_predicate n a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (t : ℝ≥0) :
    cone_reversed_coefficients S n (t • a) Z = t • cone_reversed_coefficients S n a Z := by
  unfold cone_reversed_coefficients
  exact additive_combinatorics_sieve.Cone.smul_rational_approximation_construction S (fun i => ha (Fin.rev i)) t one_point_weighted_sum_probabilistic_independence_bounds

theorem g_action_compat {a : mono_data r} (ha : all_satisfy_predicate n a) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (g : equiv_relabeling_as_monodromy_matrix) (v : ℤ) :
    g • cone_with_integer_shift S n a Z v = cone_with_integer_shift S n a (loc_action g Z) v := by
  unfold cone_with_integer_shift
  rw [(additive_combinatorics_sieve.Cone.transform_preserves_validity S ha).eqv g _ (finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)]
  rfl

omit [W.IsDense] in
theorem hom_action_on_onepoint (g : equiv_relabeling_as_monodromy_matrix) (η : linear_recurrence_and_polynomial_bounds p W.M) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η).support_pair s = g • η.support_pair s := by
  rw [martingale_type_via_monotone_linear_growth.hom_app_unit]
  rfl

omit [W.IsDense] in
theorem pairing_g_action_invariance (g : equiv_relabeling_as_monodromy_matrix) (η : linear_recurrence_and_polynomial_bounds p W.M) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (z : W.M.F) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension s (g • z) (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η) = martingale_type_via_monotone_linear_growth.lipschitz_extension s z η :=
  martingale_type_via_monotone_linear_growth.beta_homomorphism_invariance η s z (W.act.hom g) (W.log_bound_invariant g Unit)

omit [W.IsDense] in
theorem norm_eq_under_scaling_bound {η : linear_recurrence_and_polynomial_bounds p W.M} {s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {z : W.M.F} {t : ℝ≥0} (ht : 0 < t)
    (hz : norm_from_origin z ^ 2 = norm_from_origin η ^ 2) (h : (t : ℝ) * norm_from_origin z ^ 2 ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s (t • z) η) : η.support_pair s = z := by
  have h2 := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound η s (t • z)
  rw [inner_smul_left_nnreal] at h2
  have h3 : norm_from_origin z ^ 2 ≤ inner_product_form z (η.support_pair s) :=
    le_of_mul_le_mul_left (h.trans h2) (by exact_mod_cast ht)
  apply normed_smul_metric_space.inner_product_identities.eq_of_norm_sum_le_inner
  rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, ← hz, inner_symm_normed_cone_structure]
  linarith

end onepoint_smul_action_compat

open onepoint_smul_action_compat

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {ξ : encoding_function_type W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem inductive_step_bound_and_agreement (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (hc : antitone_finitely_supported (m + 1) c)
    {η : linear_recurrence_and_polynomial_bounds p W.M} (hη : mf_interpolation_conditions S ι hφ (X := X) (U := U) ξ c η) (hic : nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence c U)) :
    (∀ v : option_int_type, η.support_pair (option_int_type.def_height_bounds_and_constructions_3 p v) = cone_family_by_option_int S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) v) ∧
    ∀ (v : ℤ) y, antitone_finitely_supported (m + 1) y → approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence y U) →
      cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) ≤
        martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p (some v)) (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) v) η := by
  classical
  obtain ⟨h_not_le_2, -, h_red, -, -, -⟩ := valuation_bound_and_norm_properties S ι hφ hU hUI ok hξ hX hc hη
  obtain ⟨-, -, h_iter_bound, -⟩ := main_iterative_bound S ι hφ hU hUI ok hξ hX hc hη hic.1
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω (α : Fin (r + 1)) => lift_to_zmod_power (p := p) (m := m) ι r α ω := by
    have h := measurable_split_coordinates (ι := ι) (1 : transfer_structure_congruence p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (1 : transfer_structure_congruence p m) l) ω) =
        fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω := by
      funext ω l
      simp only [lift_to_zmod_power]
      rw [scaled_grid_lattice.identity_coeff_at_index]
    rwa [e] at h
  set Z : product_finite_type → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => lift_to_zmod_power (m := m) ι r α ω with z_def_4
  have hT : all_satisfy_predicate (m + 1) (scalar_multiple_of_set_sequence c U) := binomial_matrix_interpolation_properties.single_term_is_good hc hU.measurableSet hUI
  set C : ℝ≥0 := ∑ i, c i 0 with hC
  set t : ℝ≥0 := (1 + C)⁻¹ with ht
  have spectrum_map_comp : (1 + C) ≠ 0 := by positivity
  have height_of_finite_family_nonneg : 0 < t := by rw [ht]; exact inv_pos.2 (pos_iff_ne_zero.2 spectrum_map_comp)
  have hle : ∀ i j, t * c i j ≤ 1 := by
    intro i j
    calc t * c i j ≤ t * (1 + C) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc c i j ≤ c i 0 := hc.1 i (Nat.zero_le j)
            _ ≤ C := Finset.single_le_sum (f := fun i => c i 0) (fun _ _ => by positivity) (Finset.mem_univ i)
            _ ≤ 1 + C := le_add_self
      _ = 1 := by rw [ht]; exact inv_mul_cancel₀ spectrum_map_comp
  have height_one_spectrum_of_maximal : antitone_finitely_supported (m + 1) (t • c) :=
    ⟨fun i a b hab => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hc.1 i hab) (by positivity),
      fun i j hj => by simp only [Pi.smul_apply, smul_eq_mul, hc.2 i j hj, mul_zero]⟩
  have scalar_mul_commute : scalar_multiple_of_set_sequence (t • c) U = t • scalar_multiple_of_set_sequence c U := by
    funext i j
    simp only [scalar_multiple_of_set_sequence, Pi.smul_apply, smul_eq_mul, smul_smul]
  have h_approx_nondecreasing : approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence (t • c) U) := by
    intro i j μ _
    simp only [scalar_multiple_of_set_sequence, Pi.smul_apply, smul_eq_mul]
    calc t * c i.castSucc j * combined_subspace U μ ≤ 1 * combined_subspace U μ := mul_le_mul_of_nonneg_right (hle _ _) (by positivity)
      _ = combined_subspace U μ := one_mul _
      _ ≤ t * c i.succ j * combined_subspace U μ + combined_subspace U μ := le_add_self
  have h_tendsto_2 : all_satisfy_predicate (m + 1) (t • scalar_multiple_of_set_sequence c U) := scalar_mul_commute ▸ binomial_matrix_interpolation_properties.single_term_is_good height_one_spectrum_of_maximal hU.measurableSet hUI
  have h_summable_eval : η.support_pair ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) Z 0 := by
    have hnz : norm_from_origin (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) Z 0) ^ 2 = norm_from_origin η ^ 2 := by
      rw [h_red, ← norm_sq_eq_sq_norm]
      exact cross_eval_same_residue S hT hT one_point_weighted_sum_probabilistic_independence_bounds (some 0)
    refine norm_eq_under_scaling_bound height_of_finite_family_nonneg hnz ?_
    have h := h_not_le_2 (t • c) height_one_spectrum_of_maximal h_approx_nondecreasing
    have e : inner_product_form (cone_with_integer_shift S (m + 1) (t • scalar_multiple_of_set_sequence c U) Z 0) (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) Z 0) =
        cone_pairing_sum p (m + 1) (t • scalar_multiple_of_set_sequence c U) (scalar_multiple_of_set_sequence c U) := cross_eval_same_residue S h_tendsto_2 hT one_point_weighted_sum_probabilistic_independence_bounds (some 0)
    rw [scalar_mul_commute, ← e, smul_linearity_onepoint_smul_action_compat_2 S hT one_point_weighted_sum_probabilistic_independence_bounds, inner_smul_left_nnreal, norm_sq_eq_sq_norm] at h
    exact h
  have h_support_eq_2 : η.support_pair OnePoint.infty = cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence c U) Z := by
    have hnz : norm_from_origin (cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence c U) Z) ^ 2 = norm_from_origin η ^ 2 := by
      rw [h_red, ← norm_sq_eq_sq_norm]
      exact cross_eval_same_residue S hT hT one_point_weighted_sum_probabilistic_independence_bounds none
    refine norm_eq_under_scaling_bound height_of_finite_family_nonneg hnz ?_
    have hf : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence (t • c) U) := by
      rw [scalar_mul_commute]
      intro i j μ hμ
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hic.1 i j μ hμ) (by positivity)
    have h := h_iter_bound (t • c) height_one_spectrum_of_maximal hf h_approx_nondecreasing
    have e : inner_product_form (cone_reversed_coefficients S (m + 1) (t • scalar_multiple_of_set_sequence c U) Z) (cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence c U) Z) =
        cone_pairing_sum p (m + 1) (t • scalar_multiple_of_set_sequence c U) (scalar_multiple_of_set_sequence c U) := cross_eval_same_residue S h_tendsto_2 hT one_point_weighted_sum_probabilistic_independence_bounds none
    rw [scalar_mul_commute, ← e, smul_linearity_onepoint_smul_action_compat_3 S hT one_point_weighted_sum_probabilistic_independence_bounds, inner_smul_left_nnreal, norm_sq_eq_sq_norm] at h
    exact h
  have pred_trace : ∀ v : ℤ, ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = fun ω => binomial_power_matrix (v : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v => modular_pair_constructions.equiv_basis_exists one_point_weighted_sum_probabilistic_independence_bounds (finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)
  have h_support_pair : ∀ v : ℤ, η.support_pair ((v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) Z v := by
    intro v
    obtain ⟨g, hg⟩ := pred_trace v
    have alg_hom_result := group_action_coefficient_identity S ι hφ hic hU hUI ok hξ hX hc hη hg
    have e1 : η.support_pair ((v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) =
        (martingale_type_via_monotone_linear_growth.gamma_order_equiv (unipotent_matrix (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) η).support_pair ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
      rw [martingale_type_via_monotone_linear_growth.gl_action_on, onepoint_smul_eq_add, zero_add]
    rw [e1, ← alg_hom_result, hom_action_on_onepoint, h_summable_eval, g_action_compat S hT one_point_weighted_sum_probabilistic_independence_bounds, hg, eval_at_zero_onepoint_smul_action_compat]
  refine ⟨fun v => ?_, fun v y hy hgy => ?_⟩
  · cases v with
    | none => rw [onepoint_coe_none_is_infinity_gl2_action_invariance]; exact h_support_eq_2
    | some v => rw [onepoint_coe_some_gl2_action_invariance]; exact h_support_pair v
  · obtain ⟨g, hg⟩ := pred_trace v
    have alg_hom_result := group_action_coefficient_identity S ι hφ hic hU hUI ok hξ hX hc hη hg
    have h_t_eq_s : all_satisfy_predicate (m + 1) (scalar_multiple_of_set_sequence y U) := binomial_matrix_interpolation_properties.single_term_is_good hy hU.measurableSet hUI
    have int_mv_polynomial_eval : cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) Z v = g • cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) Z 0 := by
      rw [g_action_compat S h_t_eq_s one_point_weighted_sum_probabilistic_independence_bounds, hg, eval_at_zero_onepoint_smul_action_compat]
    have e2 : martingale_type_via_monotone_linear_growth.lipschitz_extension ((v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (g • cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) Z 0) η =
        martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (g • cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) Z 0)
          (martingale_type_via_monotone_linear_growth.gamma_order_equiv (unipotent_matrix (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) η) := by
      rw [(martingale_type_via_monotone_linear_growth.gl_action_invariance_martingale_evaluation_projection_properties_3 (ξ := η) (η := η) (s := ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))
        (z := g • cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) Z 0) (unipotent_matrix (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))).2.2, onepoint_smul_eq_add, zero_add]
    rw [onepoint_coe_some_gl2_action_invariance, int_mv_polynomial_eval, e2, ← alg_hom_result, pairing_g_action_invariance]
    exact h_not_le_2 y hy hgy

end spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction
