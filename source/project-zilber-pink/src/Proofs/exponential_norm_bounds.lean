import Proofs.exp_dominates_polynomial
import Proofs.fiber_analytic_lift
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)

theorem norm_exponential_bound {d : Type} [Fintype d] {Z : ℝ} {w : d → ℂ} (h : bounded_rational_point Z w) : ‖w‖ ≤ Real.exp Z := by
  obtain ⟨q, a, hq, -, ha⟩ := h
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos Z).le).2 fun i => ?_
  rw [(ha i).2, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (ha i).1
theorem exponential_bound_monotone_height_bounds_and_theta_series_approximation {d : Type} {Z Z' : ℝ} {w : d → ℂ} (h : bounded_rational_point Z w) (one_point_weighted_sum_probabilistic_independence_bounds : Z ≤ Z') : bounded_rational_point Z' w := by
  obtain ⟨q, a, hq, h1, ha⟩ := h
  have := Real.exp_le_exp.2 one_point_weighted_sum_probabilistic_independence_bounds
  exact ⟨q, a, hq, h1.trans this, fun i => ⟨(ha i).1.trans this, (ha i).2⟩⟩
theorem norm_exp_lam_k (u : ℂ) : ‖ex u‖ = Real.exp (-(2 * Real.pi * u.im)) := by
  rw [ex, Complex.norm_exp]; simp

theorem main_existence_under_covering_and_analytic_lift (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (fiber_nonempty_under_nonvanishing : good_uniformization_hypotheses.galois_module_decomposition) (covering_map_on_nonzero_locus_lemma : good_uniformization_hypotheses.projection_is_covering_map) (analytic_section_extension_lemma : good_uniformization_hypotheses.analytic_lift_along_path) (uniq : analytic_continuation_uniqueness_number_theoretic_transfer_3) (complement_mul_mu : jet_patch_extension)
    (move : conjugate_symmetry_step) (two : polynomial_step_bound) (submatrix_2 : Ab_condition_def) (main_implication_transfer : discriminant_joined_transfer) (nonvanishing_dense : nonvanishing_set_preconnected_dense) (joining_from_preconds : analytic_section_joining_number_theoretic_transfer) (main_implication_one_holds_number_theoretic_transfer : equiv_ratio_beta) (equiv_preserves_unit_coordinate : group_action_bounds) (ch : arc_relation_property)
    (ind : interpolation_property) (bp : bounded_finite_fiber_structure) : main_existence_statement_height_bounds_and_theta_series_approximation_4 := by
  classical
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := main_uniform_bound_theorem group_action_cocycle covering_map_on_nonzero_locus_lemma uniq complement_mul_mu move two submatrix_2 ch
  obtain ⟨c, hc⟩ := exists_dominating_exponent c₁ C 0
  refine ⟨c, fun G G' d e _ _ X h S Γ f π hX log_height_upper_bound_height_bounds_and_monotonicity hz hS hcon hO hf => ?_⟩
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, kernel_nonzero, hD, ho, hfin, hnon, hcard, hsep, log_height_rational_bound⟩ :=
    bp d h X hX log_height_upper_bound_height_bounds_and_monotonicity (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := kernel_nonzero a (mem_ball_self hε) I imaginary_unit_in_upper_half_plane
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_r_bound_le_qy : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have h_pow_le_pow_three : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have valuation_bound_4 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY h_r_bound_le_qy h_pow_le_pow_three valuation_bound_4 n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖zero_t r a I‖ ≤ Real.exp Y := by
    have := norm_exponential_bound (log_height_rational_bound 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 h_r_bound_le_qy)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := norm_exponential_bound (log_height_rational_bound 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (zero_t r a I + o) (zero_t r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 h_r_bound_le_qy]
  have one_le_y_x : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp valuation_bound_4
  have h_zero_set_cover : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have def_delta_weighted_term : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have h_self_of_nhds_2 : ‖zero_t r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, h_theta_param, hc0, hR, hk, h_sigma_beta, has_deriv_at_smul_single, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_r_bound_le_qy))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (fiber_nonempty_under_nonvanishing _ _ e _ S Γ hS hcon.nonempty _ hb)
    (fiber_joined_in_component group_action_cocycle hS covering_map_on_nonzero_locus_lemma main_implication_transfer nonvanishing_dense joining_from_preconds hcon.isPreconnected hD ho)
  have two_pow_k_bound : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have k_at_least_three := (exp_dominates_polynomial k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ transcendence_flatness_framework G' := h_theta_param.2.2 (by rw [hc0]; exact mem_ball_self h_theta_param.1)
  obtain ⟨ε', hε', box_extension_bound⟩ := equiv_analytic_continuation group_action_cocycle hS main_implication_one_holds_number_theoretic_transfer hf hb h_self_of_nhds_2
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have kernel_nonzero_y := kernel_nonzero y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : zero_t r y I ∈ ball (zero_t r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have ball_bounded_prop : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖zero_t r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (zero_t r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, norm_exp_lam_k, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖zero_t r a I‖ := norm_le_pi_norm (zero_t r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨h_height_error_eq, commutator_in_r⟩ := lie_main_result group_action_cocycle analytic_section_extension_lemma uniq hS hO kernel_nonzero_y
  obtain ⟨T₀, hT₀, hTS, h_open_cover_2⟩ := hO (zero_t r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, analytic_section_into_set S r y β ∧ β I = fiber_action_on_point γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : upper_triangle_function G' → upper_triangle_function G''), AnalyticOnNhd ℂ F (transcendence_flatness_framework G') → Set.MapsTo F (transcendence_flatness_framework G') (transcendence_flatness_framework G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', g_inverse_lipschitz⟩ := box_extension_bound _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_height_error_eq I imaginary_unit_in_upper_half_plane _ (hS.u_range_countable γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := equiv_preserves_unit_coordinate G''
    have m1 : f (fiber_action_on_point γ.1 q').1 ∈ transcendence_flatness_framework G' :=
      hf.mem (zero_t r a I, fiber_action_on_point γ.1 q') (hS.u_range_countable γ.1 γ.2 _ hq') (show ‖zero_t r a I‖ ≤ _ by linarith)
    have double_poly_map : f (β I).1 ∈ transcendence_flatness_framework G' := hf.mem _ (hβ.2 I imaginary_unit_in_upper_half_plane) (ball_bounded_prop I imaginary_unit_in_upper_half_plane)
    obtain ⟨one_le_I_one, one_le_two_pow_nat⟩ := ((ch _ k a₀ h_theta_param).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ one_le_I_one).1 _ one_le_two_pow_nat).2.1
    have nonzero_weight_existence_main_implication_chains_2 : f (fiber_action_on_point γ.1 q').1 = extend_action (π γ) (f q'.1) := hf.r_equivariance_under_sl2z γ (zero_t r a I, q') hq'
    rw [hc0, e0, ← nonzero_weight_existence_main_implication_chains_2] at e2
    have eventually_property_c_at_top := g_inverse_lipschitz γ.1 γ.2 G'' F hF hF'
    rw [← e1] at eventually_property_c_at_top
    have bounded_height_and_index_main_implication := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ two_pow_k_bound e2).2.2.1 3 _ zero_le_three eventually_property_c_at_top
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' double_poly_map)).2 _ (by linarith) bounded_height_and_index_main_implication).2.1 _ k_at_least_three
  choose β γ hγ hβ h_mem_dual h_beta_prop using h1
  have h2 := fun i => (commutator_in_r _ (hβ i)).2
  choose affine_transform T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, affine_transform, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, kernel_nonzero_y, hT₀, hβ, fun β' hβ' => ?_, h_height_error_eq, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, ball_bounded_prop, by linarith, h_theta_param, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, h_sigma_beta, has_deriv_at_smul_single,
    fun m Q hQ hm => exponential_bound_monotone_height_bounds_and_theta_series_approximation (log_height_rational_bound m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, h_beta_prop⟩
  have hq := hβ'.2 I imaginary_unit_in_upper_half_plane
  obtain ⟨δ, hδ, hmem⟩ := h_open_cover_2 _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (commutator_in_r _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [h_mem_dual, Equiv.symm_apply_apply, ← group_action_compatibility_height_bounds_and_theta_series_approximation group_action_cocycle hS _ hδ hq, group_action_inverse_height_bounds_and_theta_series_approximation_3 group_action_cocycle hS (Γ.mul_mem (hγ _) hδ) hq]

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
