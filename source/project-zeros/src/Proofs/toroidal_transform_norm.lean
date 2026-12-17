module
public import Proofs.uniform_torsion_bound
public import Proofs.admissible_valuation_limit
public import Proofs.witt_vector_frobenius
public import Proofs.p_adic_approximation_distance
public import Proofs.lattice_projection_contraction
public import Proofs.normed_cone_structure
public import Proofs.lattice_eval_orthogonal
public import Proofs.tor_scalar_central_level

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.truncation_asymptotic_bounds.toroidal_norm_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {N : filtration_pair M}

theorem p_adic_limit_equality {a b K : ℝ} (h : ∀ D : ℕ, |a - b| ≤ K / (p : ℝ) ^ D) : a = b := by
  have lim := spectral_character_approximation.witt_vector_p_adic_framework.p_adic_separation_and_convergence.geometric_decay_to_zero p K
  have h0 : |a - b| ≤ 0 := ge_of_tendsto' lim h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

theorem unit_scalar_norm_invariance {L : Type*} [valued_complete_lattice L] (e : val_preserving_equiv_subgroup L) (x : step_function_structure_entropy_decomposition_determinant L) : norm_from_origin (e • x) = norm_from_origin x := by
  have h := val_preserving_equiv_subgroup.smul_invariant_dist e x x
  rw [norm_sq_eq_sq_norm, norm_sq_eq_sq_norm] at h
  exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 h

theorem toroidal_transform_preserves_norm (zeta_vanishes_on_singleton : ∀ a, N.up.pushforward_measure {a} = 0) (h_nu_in_lattice : N.up.step_mean = 0) (h_det_nonzero : N.eval_composed_with_w_nonzero.step_mean = 0)
    {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥)
    {C : ℝ≥0} (c_pos : 0 < C)
    (box_extension_bound : ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 → ∀ D : ℕ,
      entropy_decomposition_determinant.module_map_teichmuller.corner_distance_structure ((complex_place_gaussian_factor p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up (C⁻¹ • y) N.eval_composed_with_w_nonzero)).support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))
        (units_to_order_iso_sub (N.tor p D (spectral_character_approximation.witt_vector_p_adic_framework.inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D)) :
    norm_from_origin (complex_place_gaussian_factor p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up (C⁻¹ • y) N.eval_composed_with_w_nonzero)) = norm_from_origin (C⁻¹ • y) ∧
      inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ N.up) (complex_place_gaussian_factor p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up (C⁻¹ • y) N.eval_composed_with_w_nonzero)) = inner_product_form N.up (C⁻¹ • y) ∧
      inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ N.eval_composed_with_w_nonzero) (complex_place_gaussian_factor p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up (C⁻¹ • y) N.eval_composed_with_w_nonzero)) = inner_product_form N.eval_composed_with_w_nonzero (C⁻¹ • y) := by
  classical
  set w : M.F := C⁻¹ • y with hw
  set h := complex_place_gaussian_factor p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up w N.eval_composed_with_w_nonzero) with hh
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h_dvd_discr : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by linarith) D
  obtain ⟨m, -, hdist⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 → ∀ D : ℕ,
      dist (h.support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (units_to_order_iso_sub (N.tor p D (spectral_character_approximation.witt_vector_p_adic_framework.inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s))⁻¹ • w)
        ≤ 3 / (p : ℝ) ^ D * m :=
    ⟨_, Real.sqrt_nonneg _, fun s hs D =>
      spectral_character_approximation.witt_vector_p_adic_framework.p_adic_separation_and_convergence.dist_bound_by_epsilon (div_nonneg (by norm_num) (h_dvd_discr D).le) (box_extension_bound s hs D)⟩
  have key : ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 → ∀ z : M.F, N.good_matrix_predicate z →
      inner_product_form z (h.support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) = inner_product_form z w := by
    intro s hs z hz
    refine p_adic_limit_equality (p := p) (K := norm_from_origin z * 3 * m) fun D => ?_
    have h1 := cross_inner_product_approx z (h.support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))
      (units_to_order_iso_sub (N.tor p D (spectral_character_approximation.witt_vector_p_adic_framework.inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s))⁻¹ • w)
    have h2 : inner_product_form z (units_to_order_iso_sub (N.tor p D (spectral_character_approximation.witt_vector_p_adic_framework.inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s))⁻¹ • w) = inner_product_form z w := by
      have := val_preserving_equiv_subgroup.smul_invariant_dist (units_to_order_iso_sub (N.tor p D (spectral_character_approximation.witt_vector_p_adic_framework.inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s))⁻¹) z w
      rwa [torus_twist_zeta.tor_inverse_scalar_action_on_fixed hz] at this
    rw [h2] at h1
    calc |inner_product_form z (h.support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) - inner_product_form z w|
        ≤ norm_from_origin z * dist (h.support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))
          (units_to_order_iso_sub (N.tor p D (spectral_character_approximation.witt_vector_p_adic_framework.inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s))⁻¹ • w) := h1
      _ ≤ norm_from_origin z * (3 / (p : ℝ) ^ D * m) := mul_le_mul_of_nonneg_left (hdist s hs D) (norm_nonneg_normed_cone_structure_3 z)
      _ = norm_from_origin z * 3 * m / (p : ℝ) ^ D := by ring
  have h_red : norm_from_origin h = norm_from_origin w := by
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
    have transition_matrix_existence : k ≠ 0 := fun e => hk (by simp [e])
    have from_membership : k ≠ 1 := fun e => hk (by simp [e])
    have hs : ((Units.mk0 k transition_matrix_existence : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 := by rw [Units.val_mk0]; exact from_membership
    refine p_adic_limit_equality (p := p) (K := 3 * m) fun D => ?_
    rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 h (((Units.mk0 k transition_matrix_existence : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)),
      ← unit_scalar_norm_invariance (units_to_order_iso_sub (N.tor p D (spectral_character_approximation.witt_vector_p_adic_framework.inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D (Units.mk0 k transition_matrix_existence)))⁻¹) w]
    calc _ ≤ dist _ _ := abs_dist_sub_le _ _ 0
      _ ≤ 3 / (p : ℝ) ^ D * m := hdist _ hs D
      _ = 3 * m / (p : ℝ) ^ D := by ring
  haveI : Infinite (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hip : ∀ z : M.F, N.good_matrix_predicate z → inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ z) h = inner_product_form z w := by
    intro z hz
    have hfin : ({OnePoint.infty, ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))} :
        Set (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))).Finite := Set.toFinite _
    have hT := martingale_type_via_monotone_linear_growth.projection_tendsto (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ z) h
    refine (tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_))
    · filter_upwards [hfin.compl_mem_cofinite] with s hs
      induction s using OnePoint.rec with
      | infty => simp at hs
      | coe k =>
        have transition_matrix_existence : k ≠ 0 := by rintro rfl; simp at hs
        have from_membership : k ≠ 1 := by rintro rfl; simp at hs
        have hs1 : ((Units.mk0 k transition_matrix_existence : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 := by rw [Units.val_mk0]; exact from_membership
        have := key (Units.mk0 k transition_matrix_existence) hs1 z hz
        rw [Units.val_mk0] at this
        rw [martingale_type_via_monotone_linear_growth.principal_projection_identity]
        exact this.symm
  exact ⟨h_red, hip N.up (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_point_n N.top_relation), hip N.eval_composed_with_w_nonzero (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.between_self N.top_relation)⟩

end spectral_character_approximation.cone_evaluation_bounds.truncation_asymptotic_bounds.toroidal_norm_invariance
