import Proofs.matrix_mixing_variance

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation

namespace box_combining_step

section Word
variable [bounded_height_framework.schanuel_constants_2.growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

theorem product_eval (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ) [bounded_height_framework.schanuel_constants_2.bounded_by_m (C : ℝ)]
    (h_shift_bound : 36 * c + 183 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter,
    ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F) (R D : ℝ) (cross_block_apply : ∀ p, (𝒮 p).W.M.F)
    (θ : ℝ≥0), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X B.Y) (cross_block_apply p)) → (θ : ℝ) ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2) (3 * D + s.lam ^ C') ∧ almost_every_def (s.sc_inv_lam_pow_c c) fun p =>
      dist (B.g 6 • A.res_functorial_map p.1 w) ((𝒮 p).map_2 (proj_onto_config_range B.Box_g6_eval (box_theta_transform θ B (cross_block_apply p)))) ≤
          3 * dist (A.res_functorial_map p.1 z) ((𝒮 p).map_2 (cross_block_apply p)) + 20 ∧
        norm_from_origin (proj_onto_special_set (box_theta_transform θ B (cross_block_apply p))) ≤ 3 * dist (A.res_functorial_map p.1 z) ((𝒮 p).map_2 (cross_block_apply p)) + 20) := by
  obtain ⟨C₁, normalized_approx, pre⟩ := bounded_height_framework.schanuel_constants_2.approximation_existence_with_distance_control hA h₀ (c + 3) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨C₂, h_m, proj⟩ := bounded_height_framework.schanuel_constants_2.existence_approximate_solution (n := n) hA h₀ (c + 3) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    bounded_height_framework.schanuel_constants_2.frobenius_composition (n := n) hA h₀ (c + 3) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_large_prime h₀,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 18 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.lam_dominates_poly_in_t 1 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_t 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.J_dominates_poly_in_lam 3 m (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 5 0 c (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.seqs_positive_antitone]
    with s pre proj frobenius_composition valuation_bound_abs_norm_power hl drop_prefix_x ht hm left_kernel_of_one_minus_eps small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D cross_block_apply θ hq hq' entropy_of_map hz hR hD fix hθ
  clear h_shift_bound normalized_approx h_m
  have h1 : 1 ≤ s.lam := by linarith
  have power_2 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have sc_inv_lam_pow_le_one : s.sc_inv_lam_pow_c (c + 3) ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le (c + 3))
  have h_inv_lam_pow_ineq : 5 * s.sc_inv_lam_pow_c (c + 3) ≤ s.sc_inv_lam_pow_c c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨power_2 (by omega), power_2 (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), power_2 (show c + 1 ≤ c + 2 by omega), power_2 (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left drop_prefix_x (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.lift_log_sum B hq hq'] at entropy_of_map
  obtain ⟨v, h_pre_condition, -, h_pre_image⟩ := pre (fun i => B.g (degree_triple i) • z) R D B.I θ (fun _ => hz.g hA _)
    (hR.trans (power_2 (by omega))) hD entropy_of_map hθ
  obtain ⟨u, h_projection_bound, -, proj_result⟩ := proj 𝒮 (coordinate_projection_probabilistic_independence_bounds B.I) v _ _ (fun p => morphism_evaluation_at_points p.1 (fun i => (degree_triple i : ℤ))
    (fun i => B.g (degree_triple i) • cross_block_apply p) 6 ⊞₂ θ • indexed_module_construction (𝒮 p).W B.I) (image_preserves_automorphic_data _).1 h_pre_condition (by linarith) (by linarith)
  have h_loc_reindexed : Loc B.Box_g6_eval := Loc.loc_rename ⟨_, depends_on_singleton_modular_update_probability_2 q B.box_dim⟩ _
  obtain ⟨w, term_lhbrtg, -, h_fourth_component_5⟩ := proj 𝒮 B.Box_g6_eval u _ _ (fun p => box_theta_transform θ B (cross_block_apply p)) h_loc_reindexed h_projection_bound (by linarith) (by linarith)
  have h_frobenius_4 := frobenius_composition 𝒮 u _ _ (fun p => box_theta_transform θ B (cross_block_apply p)) h_projection_bound (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (term_lhbrtg.g hA _).mono (by linarith) (by linarith [step m]),
    (((h_pre_image.ramsey_and proj_result).ramsey_and h_fourth_component_5).ramsey_and h_frobenius_4).mono (by linarith [pos (c + 3)]) ?_⟩
  rintro p ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  have h₁ := h₁ fun i => (𝒮 p).map_2 (B.g (degree_triple i) • cross_block_apply p)
  rw [← Lift.lift_eq_sum_shifted B hq hq' (valuation_bound_abs_norm_power p) _ (fix p), dense_embedding_data.map_preserves_addition_core_morphism_isometry_2, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_commutes_with_finset_construction,
    dense_embedding_data.map_commutes_with_linear_combination _ (nat_injective_into_algebraic_closure (valuation_bound_abs_norm_power p))] at h₂
  have approximation_step_frobenius_approximation_convergence : ∀ g : equiv_relabeling_as_monodromy_matrix, dist (A.res_functorial_map p.1 (g • z)) ((𝒮 p).map_2 (g • cross_block_apply p)) = dist (A.res_functorial_map p.1 z) ((𝒮 p).map_2 (cross_block_apply p)) :=
    fun g => by rw [projection_commutes_with_smul_probabilistic_independence_bounds_2, dense_embedding_data.map_preserves_group_action, _root_.dist_smul]
  simp only [approximation_step_frobenius_approximation_convergence, Fin.sum_univ_three] at h₁
  have h₂ := h₂.trans (add_le_add_left h₁ _)
  rw [projection_commutes_with_smul_probabilistic_independence_bounds_2, smul_inv_smul]
  exact ⟨by linarith, by linarith [pos (c + 3)]⟩
end Word

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n : ℕ}

omit [Fact p.Prime] in
theorem trunc_commutes_with_shift {m : ℕ} (h : m ≤ n) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (c : ℤ) :
    lift_to_residue_field p m ∘ span_scaled_element E₁ E₂ c = span_scaled_element (lift_to_residue_field p m ∘ E₁) (lift_to_residue_field p m ∘ E₂) c := by
  have hr : ∀ x : ZMod (p ^ n), lift_to_residue_field p m x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x := fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, lift_to_residue_field]
  funext ω
  simp only [Function.comp, span_scaled_element, hr, map_add, map_mul, map_intCast]

theorem locality_invariant_under_gal_action_galois_equivariance_and_approximation_existence_2 {m : ℕ} [NeZero m] {E : product_finite_type → ZMod m} {V : product_finite_type → ℤ} (hE : Loc E) (hV : Loc V) (g : equiv_relabeling_as_monodromy_matrix) :
    probability_x (fun ω => loc_rename g E ω ≠ int_to_zmod_reduction m (loc_rename g V) ω) = probability_x (fun ω => E ω ≠ int_to_zmod_reduction m V ω) :=
  measure_invariant_under_reindexing g (modular_update_probability.loc_pair_fst_snd hE hV fun e v => e ≠ (v : ZMod m))

theorem exists_close_point (h_ball_def : ball_measurable) {weight_bracket_coefficients : alg_closure_zmod_p_probabilistic_independence_bounds p} {lam η : ℝ} (S : dense_embedding_data weight_bracket_coefficients n lam η) {m : ℕ}
    [NeZero m] {X : product_finite_type → ZMod m} (hX : uniform_random_variable X) {i : ℕ} (hi : i ≤ n) {x : modular_function_space S.W i} (hx : Eqv x)
    {E₀ : product_finite_type → ZMod (p ^ n)} (h₀ : zmod_equidistribution_main s E₀ (zmod_to_int_lift X)) (r : weight_bracket_coefficients.M.F) (e : ℝ) : ∃ a : S.W.M.F, stabilizer_of_fixed_point X a ∧
      ((∀ E, zmod_equidistribution_main s E (zmod_to_int_lift X) → dist r (S.map_2 (x.up n E)) ≤ e) → dist r (S.map_2 a) ≤ e) := by
  have ex : Eqv fun F : product_finite_type → ZMod (p ^ n) => x (lift_to_residue_field p i ∘ F) := hx.comp (lift_map_is_injective hi)
  refine ⟨proj_onto_config_range X (x.up n E₀), projection_is_fixed_point _ _, fun H => h_ball_def S hX.1 h₀.1.1 (ex.holds_operator_norm_indicator_properties h₀.1) fun g hg => ?_⟩
  rw [ex g E₀ h₀.1]
  exact H _ (group_action_preserves_good_under_local h₀ hX.1 (lift_preserves_property_weighted_triple_approximation X) hg)

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {q q' : ℕ} [NeZero q] [NeZero q']

omit [W.IsDense] in
theorem goodness_of_shifted_pair {j : ℕ} {y : modular_function_space W (j + 1)} {y' : modular_function_space W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E₂)) (v : Fin 3) :
    stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E E₂) (y (span_scaled_element E E₂ ((degree_triple v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  cond_set_closed_add ((hy.holds_operator_norm_indicator_properties (combined_seq_pair_property hE _).computable_fst_computable_function_closure_5).mono fun ω ω' h => by
      simp only [span_scaled_element, Prod.mk.injEq] at h ⊢
      rw [h.1, h.2])
    (((hy'.comp (lift_map_is_injective (Nat.le_succ j))).holds_operator_norm_indicator_properties hE.snd).mono (sieve_projection_bounds.relation_right_projection _ _))

theorem galois_equivariance_of_galois_equivariance_and_approximation_existence_2 (hp : 7 ≤ p) {j : ℕ} (θ : ℝ≥0) {y : modular_function_space W (j + 1)} {y' : modular_function_space W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E₂)) (g : equiv_relabeling_as_monodromy_matrix) :
    g • theta_weighted_combination θ y y' E E₂ = theta_weighted_combination θ y y' (loc_rename g E) (loc_rename g E₂) := by
  rw [theta_weighted_combination, theta_weighted_combination, weighted_triple_equivariance hp hE.1 (goodness_of_shifted_pair hy hy' hE) θ g]
  congr 1
  funext v
  rw [smul_add_2, hy g _ (combined_seq_pair_property hE _).computable_fst_computable_function_closure_5, (hy'.comp (lift_map_is_injective (Nat.le_succ j))) g _ hE.snd]
  rfl

theorem approximation_by_integral_element_gaussian_theta_transformations (h_indep_transform : indep_loc_exists_transform) (B : Box q q') (hs : approximation_condition_weighted_triple_approximation s (p ^ n) q q') (hp : 7 ≤ p) {j : ℕ}
    (hj : j < n) {θ : ℝ≥0} {y : modular_function_space W (j + 1)} {y' : modular_function_space W j} (hy : Eqv y) (hy' : Eqv y') {a a' : W.M.F} {e : ℝ}
    (ha : ∀ E, zmod_equidistribution_main s E (zmod_to_int_lift B.X) → dist a (y.up n E) ≤ 2 * e) (ha' : ∀ E, zmod_equidistribution_main s E (zmod_to_int_lift B.Y) → dist a' (y'.up n E) ≤ 2 * e)
    (bilinear_form_add_left_pointwise_product_bilinear_shift : stabilizer_of_fixed_point B.X a) (hfa' : stabilizer_of_fixed_point B.Y a') {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E)
    (h_eval_ne_prob : probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift B.Box_g6_eval) ω) ≤ s.J⁻¹ ^ 4 / 2) :
    ∃ (g : equiv_relabeling_as_monodromy_matrix) (E₂ : product_finite_type → ZMod (p ^ n)), loc_rename g B.Box_g6_eval = B.Box_g6_eval ∧ uniform_random_variable (computable_pair_computable_function_closure_5_2 (loc_rename g E) E₂) ∧
      Indep B.Y (computable_pair_computable_function_closure_5_2 (loc_rename g E) B.Box_g6_eval) ∧ Indep E₂ (computable_pair_computable_function_closure_5_2 (loc_rename g E) B.Box_g6_eval) ∧
      dist (box_theta_transform θ B (a ⊞₂ a')) (theta_weighted_combination θ y y' (lift_to_residue_field p (j + 1) ∘ loc_rename g E) (lift_to_residue_field p (j + 1) ∘ E₂)) ≤ 12 * e := by
  have h_inv_pow6_lower := hs.commutator_satisfies B 6
  obtain ⟨g, hg, hi₁⟩ := h_indep_transform (T := linear_combination_def_weighted_triple_approximation B 6) (Z := B.Y) (E := E) h_inv_pow6_lower.indep_pair_indep hE.1
  obtain ⟨H, hH, h_third_component_3⟩ := hs.invariant_submodule_complement B.Y h_inv_pow6_lower.snd
  obtain ⟨g₂, hg₂, hi₂⟩ := h_indep_transform (T := B.Y) (Z := computable_pair_computable_function_closure_5_2 (loc_rename g E) (linear_combination_def_weighted_triple_approximation B 6)) (E := H) hi₁.symm hH.1
  set E₁ := loc_rename g E
  set E₂ := loc_rename g₂ H
  have indep_shifted_pair_3 : Indep E₂ (computable_pair_computable_function_closure_5_2 E₁ (linear_combination_def_weighted_triple_approximation B 6)) := sieve_projection_bounds.indep_trans_left hi₂ (sieve_projection_bounds.relation_left_projection _ _)
  have proper_analytic_shifted : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂) :=
    indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE.loc_rename g, hH.loc_rename g₂, (sieve_projection_bounds.indep_trans_right indep_shifted_pair_3 (sieve_projection_bounds.relation_left_projection _ _)).symm⟩
  have loc_y := hs.bY_is_local B
  have h_loc_reindexed : Loc (zmod_to_int_lift (linear_combination_def_weighted_triple_approximation B 6)) := h_inv_pow6_lower.computable_fst_computable_function_closure_5.1.pair_is_dependent (lift_preserves_property_weighted_triple_approximation _)
  have h₁ : probability_x (fun ω => E₁ ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift (linear_combination_def_weighted_triple_approximation B 6)) ω) ≤ s.J⁻¹ ^ 4 / 2 := by
    have := locality_invariant_under_gal_action_galois_equivariance_and_approximation_existence_2 hE.1 h_loc_reindexed g
    rw [show loc_rename g (zmod_to_int_lift (linear_combination_def_weighted_triple_approximation B 6)) = zmod_to_int_lift (loc_rename g (linear_combination_def_weighted_triple_approximation B 6)) from rfl, show loc_rename g (linear_combination_def_weighted_triple_approximation B 6) = linear_combination_def_weighted_triple_approximation B 6 from hg] at this
    exact this.trans_le h_eval_ne_prob
  have h₂ : probability_x (fun ω => E₂ ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := by
    have := locality_invariant_under_gal_action_galois_equivariance_and_approximation_existence_2 hH.1 loc_y g₂
    rw [show loc_rename g₂ (zmod_to_int_lift B.Y) = zmod_to_int_lift (loc_rename g₂ B.Y) from rfl, hg₂] at this
    exact this.trans_le h_third_component_3
  have share := hs.share
  have ring_int_embedding : 0 ≤ s.J⁻¹ ^ 5 := hs.inverse_power_nonneg
  have h_equidistribution_2 : zmod_equidistribution_main s E₂ (zmod_to_int_lift B.Y) := ⟨hH.loc_rename g₂, h₂.trans (by linarith)⟩
  have hjn : j + 1 ≤ n := hj
  have eval_mv_poly_map : Eqv fun F : product_finite_type → ZMod (p ^ n) => y (lift_to_residue_field p (j + 1) ∘ F) := hy.comp (lift_map_is_injective hjn)
  have label : ∀ v : Fin 3, dist (B.g (degree_triple v) • (a ⊞₂ a'))
      (y (span_scaled_element (lift_to_residue_field p (j + 1) ∘ E₁) (lift_to_residue_field p (j + 1) ∘ E₂) ((degree_triple v : ℤ) - 6)) ⊞₂ y'.up (j + 1) (lift_to_residue_field p (j + 1) ∘ E₂)) ≤
        4 * e := fun v => by
    set F := span_scaled_element E₁ E₂ ((degree_triple v : ℤ) - 6)
    have hF : zmod_equidistribution_main s F (zmod_to_int_lift (linear_combination_def_weighted_triple_approximation B (degree_triple v))) := by
      refine ⟨(combined_seq_pair_property proper_analytic_shifted _).computable_fst_computable_function_closure_5, ?_⟩
      refine (sieve_projection_bounds.prob_union_bound_modular_update_probability_2 (sieve_projection_bounds.outer_measure_union_bound_sieve_projection_bounds_2 (sieve_projection_bounds.outer_measure_union_bound_sieve_projection_bounds_2 h₁ h₂) (hs.small_v_discrepancy_bound B le_rfl))
        (hs.small_v_discrepancy_bound B (index_v_le_six v)) fun ω e₁ e₂ => ?_).trans (by linarith)
      simp only [not_or, not_not, int_to_zmod_reduction] at e₁ e₂ ⊢
      simp only [F, span_scaled_element, e₁.1.1, e₁.1.2, e₁.2, e₂]
      push_cast
      ring
    have back := ha _ (hs.group_action_preserves_good_at_point B hF)
    have hu : uniform_random_variable (loc_rename (B.g (degree_triple v))⁻¹ F) := hF.1.loc_rename _
    rw [← _root_.dist_smul (B.g (degree_triple v)), eval_mv_poly_map _ _ hu, group_action_double_inverse] at back
    rw [smul_add_2, hfa' _ (B.variable_inl_shifted _), ← trunc_commutes_with_shift hjn]
    have up' : y'.up (j + 1) (lift_to_residue_field p (j + 1) ∘ E₂) = y'.up n E₂ := by
      simp only [modular_function_space.up]
      congr 1
      funext ω
      exact cast_zmod_transitive (Nat.le_succ j) hjn _
    rw [up']
    exact (shift_isometry _ _ _ _).trans (by linarith [ha' E₂ h_equidistribution_2])
  have h_proper_analytic_3 : uniform_random_variable (computable_pair_computable_function_closure_5_2 (lift_to_residue_field p (j + 1) ∘ E₁) (lift_to_residue_field p (j + 1) ∘ E₂)) := lift_reduction_interpolation.pairwise_exponential_sum_preserved_under_reduction hjn hjn proper_analytic_shifted
  have galois_fixes_algebraic_image : ∀ v : Fin 3, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X B.Y) (B.g (degree_triple v) • (a ⊞₂ a')) := fun v =>
    action_preserves_fixed_point B (cond_set_closed_add (bilinear_form_add_left_pointwise_product_bilinear_shift.mono (sieve_projection_bounds.relation_left_projection _ _)) (hfa'.mono (sieve_projection_bounds.relation_right_projection _ _))) _
  refine ⟨g, E₂, hg, proper_analytic_shifted, hi₁.symm, indep_shifted_pair_3, ?_⟩
  have realized_L_lipschitz := weighted_triple_lipschitz hp (B.pair_AD_satisfies hs.two hs.exists_equiv_pair_condition).1 h_proper_analytic_3.1 galois_fixes_algebraic_image (goodness_of_shifted_pair hy hy' h_proper_analytic_3) θ
  simp only [Fin.sum_univ_three] at realized_L_lipschitz
  exact realized_L_lipschitz.trans (by linarith [label 0, label 1, label 2])

end Prime
end box_combining_step
open box_combining_step

theorem main_result_assembly_lattice_approximation_construction (h_base_point : base_point_existence_lattice_approximation_construction_3) (h_param_constraints : parameter_constraints_lattice_approximation_construction) (h_indep_transform_2 : indep_loc_exists_transform)
    (h_ball_measurable : ball_measurable) : box_combining_step := by
  intro K A d C n acc s hn eval_sum_result hC 𝒮 k j B θ v v' R D ς e y y₄ y' hA adm hk hk' hj hθ boolean_component_weight hv' hR hD he heqv h_k_g_snd
    hX hY
  obtain ⟨C₁, rfl, box⟩ := bounded_height_framework.schanuel_constants_2.sum_rational_approximation (C₀ := 10) hA le_rfl 2 (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨C₂, rfl, P_holds⟩ := product_eval (n := n) (C₀ := 10) hA le_rfl 2 (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨box, P_holds, sizes, valuation_bound_abs_norm_power, hl, ht, left_kernel_of_one_minus_eps, small, -, -, pos, anti⟩ := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1
    (box.and <| P_holds.and <| (bounded_height_framework.schanuel_constants_2.eventually_monotone_sequence n le_rfl).and <| (bounded_height_framework.schanuel_constants_2.eventually_large_prime le_rfl).and <|
      (bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 3 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))).and <|
      (bounded_height_framework.schanuel_constants_2.eventually_c_le_t 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))).and <|
      (bounded_height_framework.schanuel_constants_2.J_dominates_poly_in_lam 3 8 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))).and <|
      (bounded_height_framework.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 2 0 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))).and bounded_height_framework.schanuel_constants_2.seqs_positive_antitone) s adm.ok
  obtain ⟨-, -, -, -, -, -, degree_bound_via_growth, nonvanishing_log_representation⟩ := h_param_constraints adm
  have hjn : j + 1 ≤ n := hj
  have h1 : 1 ≤ s.lam := by linarith
  have hJ1 : 1 ≤ s.J := by nlinarith [one_le_pow₀ (n := 8) h1]
  have sz : ∀ p : divisibility_constraints_full 10 s.J, approximation_condition_weighted_triple_approximation s (((p.1 : ℕ)) ^ n) (s.S_bound n 10 k) (s.S_bound n 10 1) := fun p => sizes p 1 k le_rfl (by omega)
  have two := Sc.sc_lower_bound_sc_parameter_definitions s n 10 k
  have exists_equiv_pair_condition := Sc.sc_lower_bound_sc_parameter_definitions s n 10 1
  have uXY := B.pair_AD_satisfies two exists_equiv_pair_condition
  have hat : ∀ p : divisibility_constraints_full 10 s.J, 2 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 / 2 := fun p => by
    linarith [(sz p).share, (sz p).inverse_power_nonneg]
  have mono : Monotone fun i => (s.S_bound n 10 i : ℝ) := monotone_nat_of_le_succ fun i => by
    have := degree_bound_via_growth i
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(s.S_bound n 10 i).cast_nonneg (α := ℝ)]
  have h_log_nonneg_20 : 0 ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (Sc.sc_lower_bound_sc_parameter_definitions s n 10 _).trans' one_le_two)
  have entropy_of_map : Real.log (s.S_bound n 10 k) + Real.log (s.S_bound n 10 1) ≤ bounded_height_framework.schanuel_constants_2.scale_param s ^ 2 := by
    have l₁ := Real.log_le_log (by show (0 : ℝ) < s.S_bound n 10 k; exact_mod_cast (show 0 < s.S_bound n 10 k by omega)) (mono (show k ≤ 3 * n + 51 - 0 by omega))
    have l₂ := Real.log_le_log (by show (0 : ℝ) < s.S_bound n 10 1; exact_mod_cast (show 0 < s.S_bound n 10 1 by omega)) (mono (show 1 ≤ 3 * n + 51 - 0 by omega))
    have : (1 : ℝ) ≤ n := by exact_mod_cast adm.order
    nlinarith
  have intersection_of_kers : ∀ p : divisibility_constraints_full 10 s.J, ∃ a : (𝒮 p).W.M.F, stabilizer_of_fixed_point B.X a ∧ ((∀ E, zmod_equidistribution_main s E (zmod_to_int_lift B.X) →
      dist (A.res_functorial_map p.1 v) ((𝒮 p).map_2 ((y p).up n E)) ≤ e) → dist (A.res_functorial_map p.1 v) ((𝒮 p).map_2 a) ≤ e) := fun p => by
    obtain ⟨E₀, h_disjoint_surj_2, hpr⟩ := (sz p).implies_sieve_eventually B.X uXY.computable_fst_computable_function_closure_5
    exact exists_close_point h_ball_measurable (𝒮 p) uXY.computable_fst_computable_function_closure_5 hjn (heqv p).1 ⟨h_disjoint_surj_2, hpr.trans (by linarith [(sz p).share, (sz p).inverse_power_nonneg])⟩ _ e
  have ad_projection : ∀ p : divisibility_constraints_full 10 s.J, ∃ a : (𝒮 p).W.M.F, stabilizer_of_fixed_point B.Y a ∧ ((∀ E, zmod_equidistribution_main s E (zmod_to_int_lift B.Y) →
      dist (A.res_functorial_map p.1 v') ((𝒮 p).map_2 ((y' p).up n E)) ≤ e) → dist (A.res_functorial_map p.1 v') ((𝒮 p).map_2 a) ≤ e) := fun p => by
    obtain ⟨E₀, h_disjoint_surj_2, hpr⟩ := (sz p).invariant_submodule_complement B.Y uXY.snd
    exact exists_close_point h_ball_measurable (𝒮 p) uXY.snd hj.le (heqv p).2 ⟨h_disjoint_surj_2, hpr.trans (by linarith [(sz p).share, (sz p).inverse_power_nonneg])⟩ _ e
  choose a fa le_add_dup using intersection_of_kers
  choose a' fa' na' using ad_projection
  have cubic_polynomial_log_height_main_inequality : ∀ p, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X B.Y) (a p ⊞₂ a' p) := fun p =>
    cond_set_closed_add ((fa p).mono (sieve_projection_bounds.relation_left_projection _ _)) ((fa' p).mono (sieve_projection_bounds.relation_right_projection _ _))
  have q_times_H1_times_exp_le_H1_pi : 9 ≤ s.lam ^ 2 := by nlinarith
  have modular_form_estimates : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  obtain ⟨z, box_component_weight, -, h_box_result⟩ := box v v' R R D D boolean_component_weight hv' (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨w, term_lhbrtg, equiv_pair_result⟩ := P_holds 𝒮 B z _ _ (fun p => a p ⊞₂ a' p) θ two exists_equiv_pair_condition entropy_of_map box_component_weight (by nlinarith)
    (by rw [show 3 * 2 + 2 = 8 from rfl]; linarith) cubic_polynomial_log_height_main_inequality hθ
  have lt := one_le_pow₀ (n := 2) ht
  have galois_gl_finite_fiber_2 : s.lam ^ 9 ≤ s.lam ^ 255 := pow_le_pow_right₀ h1 (by norm_num)
  refine ⟨B.g 6 • w, fun p => proj_onto_config_range B.Box_g6_eval (box_theta_transform θ B (a p ⊞₂ a' p)), (term_lhbrtg.g hA _).mono (by nlinarith [mul_le_mul hl lt (by norm_num) (by linarith)])
    (by rw [show 3 * 2 + 2 = 8 from rfl, show 36 * 2 + 183 = 255 from rfl]; nlinarith [pow_succ s.lam 8, mul_le_mul_of_nonneg_left hl (pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) 8)]), fun p => projection_is_fixed_point _ _, (((h_box_result.ramsey_and equiv_pair_result).ramsey_and hX).ramsey_and hY).mono
    (by rw [pow_zero, mul_one] at small; linarith) fun p ⟨⟨⟨hz, hw⟩, hx⟩, hy⟩ => ?_⟩
  have h_tau_pow : s.sc_inv_lam_pow_c 2 ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le 2)
  have decode_integer_from_nat : dist (A.res_functorial_map p.1 z) ((𝒮 p).map_2 (a p ⊞₂ a' p)) ≤ 2 * e + 1 := by
    rw [dense_embedding_data.map_preserves_addition_core_morphism_isometry_2]
    linarith [dist_triangle (A.res_functorial_map p.1 z) (A.res_functorial_map p.1 v ⊞₂ A.res_functorial_map p.1 v') ((𝒮 p).map_2 (a p) ⊞₂ (𝒮 p).map_2 (a' p)),
      shift_isometry (A.res_functorial_map p.1 v) (A.res_functorial_map p.1 v') ((𝒮 p).map_2 (a p)) ((𝒮 p).map_2 (a' p)), le_add_dup p hx, na' p hy]
  have h_y_in_ball := (h_k_g_snd p)
  have mul_e2_eq_self : ∀ E, zmod_equidistribution_main s E (zmod_to_int_lift B.X) → dist (a p) ((y p).up n E) ≤ 2 * e := fun E hE => by
    rw [← dense_embedding_data.map_preserves_distance_core_morphism_isometry_2 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).map_2 (a p)) ((𝒮 p).map_2 ((y p).up n E)) (A.res_functorial_map p.1 v), hx E hE, le_add_dup p hx,
      dist_comm (A.res_functorial_map p.1 v) ((𝒮 p).map_2 (a p))]
  have anticommute : ∀ E, zmod_equidistribution_main s E (zmod_to_int_lift B.Y) → dist (a' p) ((y' p).up n E) ≤ 2 * e := fun E hE => by
    rw [← dense_embedding_data.map_preserves_distance_core_morphism_isometry_2 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).map_2 (a' p)) ((𝒮 p).map_2 ((y' p).up n E)) (A.res_functorial_map p.1 v'), hy E hE, na' p hy,
      dist_comm (A.res_functorial_map p.1 v') ((𝒮 p).map_2 (a' p))]
  have of_target := fun E : product_finite_type → ZMod ((p.1 : ℕ) ^ n) => approximation_by_integral_element_gaussian_theta_transformations (E := E) h_indep_transform_2 B (sz p) (valuation_bound_abs_norm_power p) hj (θ := θ) (heqv p).1 (heqv p).2 mul_e2_eq_self anticommute (fa p) (fa' p)
  refine ⟨?_, fun E' E₂' h_k_exists_2 => ?_, fun E hE hpr => ?_⟩
  · rw [projection_commutes_with_smul_probabilistic_independence_bounds_2]
    exact hw.1.trans (by linarith)
  · obtain ⟨E₀, h_disjoint_surj_2, hpr⟩ := (sz p).implies_sieve_eventually (linear_combination_def_weighted_triple_approximation B 6) ((sz p).commutator_satisfies B 6).computable_fst_computable_function_closure_5
    obtain ⟨g, E₂, -, h_proper_analytic_3, -, -, hn⟩ := of_target E₀ h_disjoint_surj_2 (hpr.trans (hat p))
    obtain ⟨h, rfl, rfl⟩ := uniform_random_variable.congruence_pair_local (lift_reduction_interpolation.pairwise_exponential_sum_preserved_under_reduction hjn hjn h_proper_analytic_3) h_k_exists_2
    rw [← galois_equivariance_of_galois_equivariance_and_approximation_existence_2 (valuation_bound_abs_norm_power p) θ (heqv p).1 (heqv p).2 (lift_reduction_interpolation.pairwise_exponential_sum_preserved_under_reduction hjn hjn h_proper_analytic_3), (canonical_projection_properties _ _).1]
    linarith [norm_of_map_bounded (theta_weighted_combination θ (y p) (y' p) (lift_to_residue_field (p.1 : ℕ) (j + 1) ∘ loc_rename g E₀) (lift_to_residue_field (p.1 : ℕ) (j + 1) ∘ E₂))
      (box_theta_transform θ B (a p ⊞₂ a' p)), dist_comm (theta_weighted_combination θ (y p) (y' p) (lift_to_residue_field (p.1 : ℕ) (j + 1) ∘ loc_rename g E₀) (lift_to_residue_field (p.1 : ℕ) (j + 1) ∘ E₂))
      (box_theta_transform θ B (a p ⊞₂ a' p)), hw.2]
  · obtain ⟨g, E₂, hg, h_proper_analytic_3, iY, indep_shifted_pair_3, hn⟩ := of_target E hE hpr
    have constant_times_variable := lift_reduction_interpolation.pairwise_exponential_sum_preserved_under_reduction hjn hjn h_proper_analytic_3
    have hu : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.Y (linear_combination_def_weighted_triple_approximation B 6)) (box_theta_transform θ B (a p ⊞₂ a' p)) := by
      have : stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds B.I) (box_theta_transform θ B (a p ⊞₂ a' p)) := by
        rw [Lift.lift_eq_sum_shifted B two exists_equiv_pair_condition (valuation_bound_abs_norm_power p) θ (cubic_polynomial_log_height_main_inequality p)]
        exact projection_is_fixed_point _ _
      exact this.mono (sieve_projection_bounds.measurable_wrt_trans (B.depends_on_subset two exists_equiv_pair_condition).2 (commutator_property B 6))
    have hc := (weighted_triple_preserves_membership (valuation_bound_abs_norm_power p) constant_times_variable.1 (goodness_of_shifted_pair (heqv p).1 (heqv p).2 constant_times_variable) θ).mono
      (sieve_projection_bounds.indep_pair_projection (sieve_projection_bounds.relation_right_projection _ _) (sieve_projection_bounds.relation_left_projection _ _))
    have proj_eq_indep_2 := proj_eq_when_indep iY (sieve_projection_bounds.relation_right_projection _ _) hu
    have proj_eq_indep := proj_eq_when_indep (E := lift_to_residue_field (p.1 : ℕ) (j + 1) ∘ loc_rename g E) (V := lift_to_residue_field (p.1 : ℕ) (j + 1) ∘ E₂) (sieve_projection_bounds.indep_trans_left indep_shifted_pair_3 fun ω ω' h => congrArg (lift_to_residue_field (p.1 : ℕ) (j + 1)) h)
      (fun ω ω' h => congrArg (lift_to_residue_field (p.1 : ℕ) (j + 1)) (congrArg Prod.fst h)) hc
    have bounded_rational_projection_from_linear_map : Eqv fun F : product_finite_type → ZMod ((p.1 : ℕ) ^ n) => y₄ p (lift_to_residue_field (p.1 : ℕ) (j + 1) ∘ F) := (h_k_g_snd p).1.comp (lift_map_is_injective hjn)
    have key : dist (proj_onto_config_range B.Box_g6_eval (box_theta_transform θ B (a p ⊞₂ a' p))) (y₄ p (lift_to_residue_field (p.1 : ℕ) (j + 1) ∘ loc_rename g E)) ≤ 12 * e := by
      rw [(h_k_g_snd p).2 _ _ constant_times_variable, ← proj_eq_indep_2, theta_weighted_combination, ← proj_eq_indep]
      exact (projection_lipschitz_sieve_projection_bounds _ _ _).trans hn
    rw [← _root_.dist_smul g, projection_is_fixed_point _ _ g hg]
    exact (bounded_rational_projection_from_linear_map g E hE).symm ▸ key
end bounded_height_framework.E.lattice_approximation_construction
