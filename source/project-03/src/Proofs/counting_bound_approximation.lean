module

public import Proofs.weighted_triple_approx

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space sieve_projection_bounds weighted_triple_approximation

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ Δ : Type} {n : ℕ}

theorem approx_condition_A.of_target {lam η : ℝ} {T : bounded_computable_fn W n lam η} {q : ℕ} [NeZero q] {j δ e} {yo h_y_in_o : (product_finite_type → ZMod q) → W.M.F}
    (h : approx_condition_A T j δ yo) (h' : Eqv h_y_in_o) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) (hd : dist (yo X) (h_y_in_o X) ≤ e) :
    approx_condition_A T j (δ + 2 * e) h_y_in_o := by
  have all : ∀ X', uniform_random_variable X' → dist (yo X') (h_y_in_o X') ≤ e := fun X' hX' => (equiv_dist_invariant h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((boxop_contractive_right _ _ _).trans
      (dist_comm (yo X') _ ▸ all X' hX')) (h.eval_composed_with_w_nonzero X' hX' E hE hi)
      ((boxop_contractive_right _ _ _).trans (all X' hX'))).trans_eq ?_)
    ring
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((boxop_contractive_left _ _ _).trans
      (dist_comm (yo _) _ ▸ all _ (pointwise_sum_is_sum_free hE))) (h.up E E' hE)
      ((boxop_contractive_left _ _ _).trans (all E (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).1))).trans_eq ?_)
    ring

namespace weighted_triple_approximation
variable [W.IsDense]
omit [NeZero p] in
theorem group_action_fixed_point_weighted_triple_approximation [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (h_kernel_cond : θ + ϱ = 3 * l) {X₀ C : product_finite_type → Γ}
    {Z : product_finite_type → Δ} (h₀ : uniform_random_variable X₀) (hi : Indep X₀ Z) (hC : measurable_wrt C Z) {y : Fin 3 → W.M.F} (hy : ∀ v, stabilizer_of_fixed_point Z (y v))
    {g : equiv_relabeling_as_monodromy_matrix} (g₀ : loc_rename g X₀ = X₀) (gap_expression : loc_rename g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • kernel_quotient_path_construction W X₀ ⊞₂ y v) = l • kernel_quotient_path_construction W X₀ ⊞₂ y v) :
    g • proj_onto_config_range C (weighted_triple_map_definition θ y) ⊞₂ ϱ • kernel_quotient_path_construction W X₀ = proj_onto_config_range C (weighted_triple_map_definition θ y) ⊞₂ ϱ • kernel_quotient_path_construction W X₀ := by
  have main_upper_bound_expression : ∀ c : ℝ≥0, stabilizer_of_fixed_point X₀ (c • kernel_quotient_path_construction W X₀) := cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 h₀.1)
  have split : (weighted_triple_map_definition θ fun v => l • kernel_quotient_path_construction W X₀ ⊞₂ y v) = ϱ • kernel_quotient_path_construction W X₀ ⊞₂ weighted_triple_map_definition θ y := by
    rw [weighted_triple_map_definition, scalar_extraction_from_sum (nat_injective_into_algebraic_closure hp) h₀ hi hy, Nat.cast_ofNat, ← h_kernel_cond, flow_shift_decomposition_probabilistic_independence_bounds h₀ hi (eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) hy 6) le_self_add,
      add_tsub_cancel_left]
  have keep := weighted_triple_equivariance hp (h₀.1.computable_pair_computable_function_closure_5_2 hi.2.1) (y := fun v => l • kernel_quotient_path_construction W X₀ ⊞₂ y v)
    (fun v => cond_set_closed_add ((main_upper_bound_expression l).mono (relation_left_projection _ _)) ((hy v).mono (relation_right_projection _ _))) θ g
  simp only [gy, split] at keep
  have part : loc_rename g (computable_pair_computable_function_closure_5_2 X₀ C) = computable_pair_computable_function_closure_5_2 X₀ fun ω => C ω + X₀ ω := 
    funext fun ω => Prod.ext (congrFun g₀ ω) (congrFun gap_expression ω)
  have := projection_group_action_bound (g := g) (Z := computable_pair_computable_function_closure_5_2 X₀ C) (part ▸ by main_implication_chain_3_holds_equivalence_block_matrix_properti) (part ▸ fun ω ω' e => ?_)
    (ϱ • kernel_quotient_path_construction W X₀ ⊞₂ weighted_triple_map_definition θ y)
  · rw [keep, dist_self, dist_le_zero, proj_add_independent_left hi hC ((loc_implies_of_map h₀.1).smul ϱ) (main_upper_bound_expression ϱ) (weighted_triple_preserves_membership hp hi.2.1 hy θ),
      smul_add_2, main_upper_bound_expression ϱ g g₀] at this
    rw [add2_comm, this, add2_comm]
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

variable {s : Sc} {T : bounded_computable_fn W n s.lam s.inv_sq} {κ ℓ : ℝ} (ok : valid_encoding_structure_conditional_midpoint_protocol (p ^ n) s.lam s.inv_sq (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : approximation_condition_weighted_triple_approximation s (p ^ n) q q')
include ok hj
omit hp in
theorem dist_bound_same_V {E E' : product_finite_type → ZMod (p ^ n)} {V : product_finite_type → ℤ} (h : zmod_equidistribution_main s E V) (h' : zmod_equidistribution_main s E' V) :
    dist (s.s_eq_lam • T.G j E) (s.s_eq_lam • T.G j E') ≤ s.lam * κ := by
  simpa only [Sc.s_eq_lam, ok.lam_to_nnreal_coe_id] using ok.mutual_info_fano_bound_fintype.dist_bound_exact (equivalence_preserved_under_scaling (T.S_G_is j hj.le).eqv s.s_eq_lam)
    ((T.g_monotone_in_gamma j hj.le).smul s.s_eq_lam) h.1 h'.1 (good_functions_agree_mostly h h')

include hp sz
section admissible_sequence_structure
variable {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) (hi : Indep B.X (computable_pair_computable_function_closure_5_2 E B.Y)) {Y_sum_component : W.M.F}
  (unique_derivation_implies_homogeneous_irreducibility : Y_sum_component = weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) fun v => s.s_eq_lam • kernel_quotient_path_construction W (linear_combination_def_weighted_triple_approximation B (degree_triple v)) ⊞₂ s.s_eq_lam • T.G j E)
include hE hi unique_derivation_implies_homogeneous_irreducibility
theorem covering_bound_main (h_winding_integral : probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : norm_from_origin (proj_onto_special_set Y_sum_component) ≤ π) :
    approximate_independence_bound (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (linear_combination_def_weighted_triple_approximation B 6)
      (fun x => (x.val : ZMod (p ^ n))) (proj_onto_config_range (linear_combination_def_weighted_triple_approximation B 6) Y_sum_component) := by
  have h_linear_comb_preserves := linear_comb_preserves_property B (relation_left_projection B.X (computable_pair_computable_function_closure_5_2 E B.Y)) (measurable_wrt_trans (relation_right_projection _ _) (relation_right_projection _ _))
  have measurable_shifted_pair : measurable_wrt E (computable_pair_computable_function_closure_5_2 B.X (computable_pair_computable_function_closure_5_2 E B.Y)) := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  have measurable_reduction : measurable_wrt (int_to_zmod_reduction (p ^ n) (zmod_to_int_lift B.X)) (computable_pair_computable_function_closure_5_2 B.X (computable_pair_computable_function_closure_5_2 E B.Y)) := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  have small : ∀ v : ℕ, v ≤ 6 →
      probability_x (fun ω => span_scaled_element (int_to_zmod_reduction _ (zmod_to_int_lift B.X)) E v ω ≠ ((linear_combination_def_weighted_triple_approximation B v ω).val : ZMod (p ^ n))) ≤ 2 * s.J⁻¹ ^ 4 := fun v boolean_component_weight => by
    have := sz.combined_approximation_bound_weighted_triple_approximation B (prob_empty (A := fun ω => int_to_zmod_reduction (p ^ n) (zmod_to_int_lift B.X) ω ≠ _) fun _ h => h rfl).le h_winding_integral boolean_component_weight
    simp only [int_to_zmod_reduction, zmod_to_int_lift, Int.cast_natCast] at this ⊢
    linarith [sz.share, sz.inverse_power_nonneg]
  have h_small_six := small 6 le_rfl
  rw [Nat.cast_ofNat] at h_small_six
  refine main_density_estimate_weighted_triple_approximation ok hp hj (.inl rfl) (hi.1.computable_pair_computable_function_closure_5_2 hi.2.1) hE measurable_shifted_pair measurable_reduction (c := fun v => s.s_eq_lam • kernel_quotient_path_construction W (linear_combination_def_weighted_triple_approximation B (degree_triple v)))
    (fun v => cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 (hi.1.loc_rename _)).mono (h_linear_comb_preserves _)) _) (fun v L hL iL => ?_) unique_derivation_implies_homogeneous_irreducibility hπ (h_linear_comb_preserves 6) h_small_six
  have hf := equivalence_preserved_under_scaling (T.lifted_G_satisfies_condition j hj).eqv s.s_eq_lam
  have le := (T.f_eval_valuation_le_one j hj).smul s.s_eq_lam
  have sc_inv_lam_pow_c := equiv_independent_smoothing_identity hf le hL (indep_trans_right iL (h_linear_comb_preserves (degree_triple v))) fun x => (x.val : ZMod (p ^ n))
  have threshold_power := ok.mutual_info_fano_bound_fintype.dist_bound_exact hf le (shift hL iL (shift_preserves_condition_weighted_triple_approximation measurable_reduction measurable_shifted_pair (degree_triple v))).1
    (shift (f := fun ω => ((linear_combination_def_weighted_triple_approximation B (degree_triple v) ω).val : ZMod (p ^ n))) hL iL fun _ _ e => by simp only [h_linear_comb_preserves _ _ _ e]).1
    ((prob_mono_modular_update_probability fun ω h e => h (congrArg (L ω + ·) e)).trans (small _ (index_v_le_six v)))
  rw [show (s.s_eq_lam : ℝ) = s.lam from ok.lam_to_nnreal_coe_id] at threshold_power
  exact le_trans (sc_inv_lam_pow_c ▸ boxop_contractive_left _ _ _) threshold_power

theorem auxiliary_bound_zero : pairwise_approximate_independence 0 (transport_point_along_coloring (linear_combination_def_weighted_triple_approximation B 6) (proj_onto_config_range (linear_combination_def_weighted_triple_approximation B 6) Y_sum_component)) fun X => epsilon_bound_v2 s.inv_sq s.lam • kernel_quotient_path_construction W X := by
  have h_linear_comb_preserves := linear_comb_preserves_property B (relation_left_projection B.X (computable_pair_computable_function_closure_5_2 E B.Y)) (measurable_wrt_trans (relation_right_projection _ _) (relation_right_projection _ _))
  have prob_indep_bound : ∀ v, uniform_random_variable (linear_combination_def_weighted_triple_approximation B v) := fun v => (indep_pair_iff_probabilistic_independence_bounds_2.1 (sz.commutator_satisfies B v)).1
  have main_upper_bound_expression : ∀ v, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X (computable_pair_computable_function_closure_5_2 E B.Y)) (s.s_eq_lam • kernel_quotient_path_construction W (linear_combination_def_weighted_triple_approximation B v)) := fun v =>
    cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 (prob_indep_bound v).1).mono (h_linear_comb_preserves v)) _
  have constraint_function : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X (computable_pair_computable_function_closure_5_2 E B.Y)) (s.s_eq_lam • T.G j E) :=
    cond_set_closed_smul (((T.S_G_is j hj.le).eqv.holds_operator_norm_indicator_properties hE).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) _
  obtain ⟨X₀, h₀, i₀⟩ := exists_independent_surjective (ZMod q) (hi.1.computable_pair_computable_function_closure_5_2 hi.2.1)
  obtain ⟨g, variable_inl, shift_preserves_span_pair⟩ := exists_group_element_adding_function (f := X₀) (indep_pair_iff_probabilistic_independence_bounds_2.1 (B.pair_AD_satisfies sz.two sz.exists_equiv_pair_condition)).1 (i₀.shift_assoc hi).2
    (relation_left_projection _ _)
  have g₀ : loc_rename g X₀ = X₀ := stabilizer_preserves_dependent shift_preserves_span_pair (relation_left_projection _ _)
  have next_n_formula : loc_rename g E = E := stabilizer_preserves_dependent shift_preserves_span_pair (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have weighted_support_sup := group_action_additive_shift B variable_inl (stabilizer_preserves_dependent shift_preserves_span_pair (by main_implication_chain_3_holds_equivalence_block_matrix_properti))
  have h_proper_analytic_3 : ∀ v, uniform_random_variable (computable_pair_computable_function_closure_5_2 (linear_combination_def_weighted_triple_approximation B v) X₀) := fun v => indep_pair_join_finite (prob_indep_bound v) h₀ (indep_trans_right i₀ (h_linear_comb_preserves v)).symm
  have keep := group_action_fixed_point_weighted_triple_approximation hp ok.sum_eq_three_lambda h₀ i₀ (h_linear_comb_preserves 6) (fun v => cond_set_closed_add (main_upper_bound_expression (degree_triple v)) constraint_function) g₀ (weighted_support_sup 6) fun v => by
    rw [(isometry_and_assoc_independent i₀ ((loc_implies_of_map h₀.1).smul _) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 h₀.1) _) (main_upper_bound_expression _) constraint_function).2, smul_add_2, Sc.s_eq_lam, ← smul_sup_x,
      smul_comm g, smul_comm g, smul_add_2, group_action_on g h₀.1, group_action_on g (prob_indep_bound _).1, (T.S_G_is j hj.le).eqv g _ hE, g₀, next_n_formula, weighted_support_sup,
      add2_comm (kernel_quotient_path_construction W X₀), le_const_map _ _ (h_proper_analytic_3 _), add2_comm (kernel_quotient_path_construction W X₀)]
  obtain ⟨eqv, base⟩ := equiv_and_proj_fixed_point (prob_indep_bound 6) (projection_is_fixed_point (linear_combination_def_weighted_triple_approximation B 6) Y_sum_component)
  refine approx_dist_criterion eqv (equivalence_preserved_under_scaling gaussian_measure_finite_type_equivalence _) (h_proper_analytic_3 6) ?_
  rw [← weighted_support_sup, satisfies_eval_eq_smul (projection_is_fixed_point _ Y_sum_component), base, unique_derivation_implies_homogeneous_irreducibility, keep, dist_self]

theorem covering_bound_simplified (h_winding_integral : probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : norm_from_origin (proj_onto_special_set Y_sum_component) ≤ π) :
    approx_condition_A T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (transport_point_along_coloring (linear_combination_def_weighted_triple_approximation B 6) (proj_onto_config_range (linear_combination_def_weighted_triple_approximation B 6) Y_sum_component)) := by
  have prob_indep_bound := (indep_pair_iff_probabilistic_independence_bounds_2.1 (sz.commutator_satisfies B 6)).1
  refine ⟨(equiv_and_proj_fixed_point prob_indep_bound (projection_is_fixed_point _ Y_sum_component)).1, fun X' hX' L hL iL => ?_,
    fun X X' hX => (auxiliary_bound_zero ok hp hj B sz hE hi unique_derivation_implies_homogeneous_irreducibility X X' hX).trans ?_⟩
  · obtain ⟨g, rfl⟩ := exists_equiv_of_measurable prob_indep_bound hX'
    rw [satisfies_eval_eq_smul (projection_is_fixed_point _ Y_sum_component)]
    exact (approx_group_action_covariance (T.h_eqv_measurable j hj).eqv (covering_bound_main ok hp hj B sz hE hi unique_derivation_implies_homogeneous_irreducibility h_winding_integral hπ) g L hL iL).trans_eq (by ring)
  · have := ok.log_sum_nonneg
    have := ok.kappa_nonneg_epsilon_bound_formulas
    positivity
end admissible_sequence_structure

theorem existence_of_good_center : ∃ z : W.M.F, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X B.Y) z ∧
    (∀ E, zmod_equidistribution_main s E (zmod_to_int_lift B.Y) → dist z (s.s_eq_lam • kernel_quotient_path_construction W B.X ⊞₂ s.s_eq_lam • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, norm_from_origin (proj_onto_special_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z)) ≤ π →
      approx_condition_A T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (transport_point_along_coloring B.Box_g6_eval (proj_onto_config_range B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z))) := by
  have uXY := B.pair_AD_satisfies sz.two sz.exists_equiv_pair_condition
  obtain ⟨prob_indep_bound, h_indep, prob_indep_bounds_third⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 uXY
  obtain ⟨E₀, h₀, p₀⟩ := sz.invariant_submodule_complement B.Y h_indep
  obtain ⟨E, hE, hi, pE⟩ := exists_equidistributed_sequence_minimizing_disagreement (V := int_to_zmod_reduction _ (zmod_to_int_lift B.Y)) prob_indep_bounds_third.symm (by main_implication_chain_3_holds_equivalence_block_matrix_properti) h₀
  have hat : zmod_equidistribution_main s E (zmod_to_int_lift B.Y) := ⟨hE, (pE.trans p₀).trans (by linarith [sz.share, sz.inverse_power_nonneg])⟩
  set z := proj_onto_config_range (computable_pair_computable_function_closure_5_2 B.X B.Y) (s.s_eq_lam • kernel_quotient_path_construction W B.X ⊞₂ s.s_eq_lam • T.G j E)
  have cubic_polynomial_log_height_main_inequality : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X B.Y) z := projection_is_fixed_point _ _
  have of_target : ∀ E', zmod_equidistribution_main s E' (zmod_to_int_lift B.Y) → dist z (s.s_eq_lam • kernel_quotient_path_construction W B.X ⊞₂ s.s_eq_lam • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' h_k_exists_2 => by
      have h₁ := dist_bound_via_group_action (computable_pair_computable_function_closure_5_2 B.X B.Y) (s.s_eq_lam • kernel_quotient_path_construction W B.X ⊞₂ s.s_eq_lam • T.G j E) (δ := s.lam * κ) fun g hg => by
        rw [smul_add_2, cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 prob_indep_bound.1) _ g (stabilizer_preserves_dependent hg (relation_left_projection _ _)), smul_comm g,
          (T.S_G_is j hj.le).eqv g _ hE]
        exact (boxop_contractive_right _ _ _).trans (dist_bound_same_V ok hj (group_action_preserves_good_under_local hat uXY.1 (by main_implication_chain_3_holds_equivalence_block_matrix_properti) hg) hat)
      have h₂ := (boxop_contractive_right (s.s_eq_lam • kernel_quotient_path_construction W B.X) _ _).trans (dist_bound_same_V (T := T) ok hj hat h_k_exists_2)
      linarith [dist_triangle_left z (s.s_eq_lam • kernel_quotient_path_construction W B.X ⊞₂ s.s_eq_lam • T.G j E') (s.s_eq_lam • kernel_quotient_path_construction W B.X ⊞₂ s.s_eq_lam • T.G j E)]
  refine ⟨z, cubic_polynomial_log_height_main_inequality, of_target, fun π hπ => ?_⟩
  set Y_sum_component := weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) fun v => s.s_eq_lam • kernel_quotient_path_construction W (linear_combination_def_weighted_triple_approximation B (degree_triple v)) ⊞₂ s.s_eq_lam • T.G j E with unique_derivation_implies_homogeneous_irreducibility
  have h_indep_pair_4 := (indep_pair_iff_probabilistic_independence_bounds_2.1 (sz.commutator_satisfies B 6)).1
  have close : dist Y_sum_component (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z) ≤ 6 * (s.lam * κ) := by
    refine (weighted_triple_lipschitz hp (uXY.1.computable_pair_computable_function_closure_5_2 hE.1) uXY.1 (fun v => cond_set_closed_add (cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 (prob_indep_bound.1.loc_rename _)).mono
      (measurable_wrt_trans (linear_comb_preserves_property B (relation_left_projection _ _) (relation_right_projection _ _) _) (relation_left_projection _ _))) _)
      (cond_set_closed_smul (((T.S_G_is j hj.le).eqv.holds_operator_norm_indicator_properties hE).mono (relation_right_projection _ _)) _)) (fun v => action_preserves_fixed_point B cubic_polynomial_log_height_main_inequality _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => ?_).trans_eq (by simp; ring))
    have := of_target _ (sz.group_action_preserves_good_at_bY B hat (degree_triple v))
    rwa [← _root_.dist_smul (B.g (degree_triple v)), smul_add_2, smul_comm (B.g _), smul_comm (B.g _), group_action_on _ prob_indep_bound.1,
      (T.S_G_is j hj.le).eqv _ _ (hE.loc_rename _), group_action_double_inverse, dist_comm] at this
  have main := covering_bound_simplified ok hp hj B sz hE hi.symm unique_derivation_implies_homogeneous_irreducibility (pE.trans p₀) ((norm_of_map_bounded _ _).trans (add_le_add hπ close))
  obtain ⟨eqv, base⟩ := equiv_and_proj_fixed_point h_indep_pair_4 (projection_is_fixed_point (linear_combination_def_weighted_triple_approximation B 6) (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z))
  refine (main.of_target eqv h_indep_pair_4 (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [base, (equiv_and_proj_fixed_point h_indep_pair_4 (projection_is_fixed_point _ Y_sum_component)).2]
  exact (projection_lipschitz_sieve_projection_bounds _ _ _).trans close

end weighted_triple_approximation
end entropy_decomposition_determinant.probabilistic_independence_bounds
