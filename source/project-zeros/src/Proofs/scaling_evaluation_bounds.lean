module

public import Proofs.zmod_tuple_bijections
import Proofs.approximate_covering_bounds
import Proofs.entropy_log_bound
import Proofs.cocycle_fourier_bound
import Proofs.step_projection_volume
import Proofs.normed_cone_structure
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations
import Proofs.kernel_equivariance_local
import Proofs.entropy_dependence_restriction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.scaling_evaluation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

private theorem truncation_idempotent_on_truncated {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) : (t • u).is_rat_trunc (R : ℝ≥0) = t • u := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ height_of_finite_family_nonneg, neg_mul, div_mul_cancel₀ _ height_of_finite_family_nonneg.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) height_of_finite_family_nonneg

private theorem distance_bound_under_scaling {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) (hud : dist u x ≤ o) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have inverse_complexity_factor : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • x).is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [truncation_idempotent_on_truncated ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ((t • x).is_rat_trunc (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ((t • x).is_rat_trunc (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem evaluation_map_injective_scaling_evaluation_bounds {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) :
    Function.Injective (lifted_eval 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

private theorem evaluation_value_bounded {κ m N : ℕ} [NeZero N] {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {b : ℝ}
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ b) (x : lifted_state (curried_finset_map E) N) (α : is_norm_on_R2 κ m) :
    |((lifted_eval (curried_finset_map E) N x α : ℤ) : ℝ)| ≤ N * (b + 1) := by
  have hz : |((x.1.1 α : ℤ) : ℝ)| ≤ b := by
    have hx := x.1.2
    simp only [curried_finset_map, Finset.mem_map] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    rw [← hxa]
    exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure a ha α.1 α.2
  have cons_le_sum_pairs : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := Nat.cast_nonneg _
  have boolean_component_weight : ((x.2 α).val : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt (x.2 α)).le
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold lifted_eval
  push_cast
  calc |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ) + ((x.2 α).val : ℝ)|
      ≤ |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
    _ = N * |((x.1.1 α : ℤ) : ℝ)| + (x.2 α).val := by rw [abs_mul, abs_of_nonneg valuation_bound_submodule_2, abs_of_nonneg cons_le_sum_pairs]
    _ ≤ N * b + N := add_le_add (mul_le_mul_of_nonneg_left hz valuation_bound_submodule_2) boolean_component_weight
    _ = N * (b + 1) := by ring

private theorem sqrt_power_bound {Θ m c ϖ R : ℝ} (hΘ : 100 ≤ Θ) (hm0 : 0 ≤ m) (h_m_le_theta : m ≤ Θ) (hc : c ≤ 4)
    (hϖ : 0 < ϖ) (hR : ϖ * Θ ^ 10 ≤ R) :
    c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log ((2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)))))) ≤ R / ϖ := by
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have theorem_aux : (2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)) = 64 * Θ ^ 4 := by field_simp; ring
  rw [theorem_aux]
  have h_size_bound : (1 : ℝ) ≤ 64 * Θ ^ 4 := by
    have : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have nonvanishing_log_representation : 1 + Real.log (64 * Θ ^ 4) ≤ 64 * Θ ^ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 * Θ ^ 4 by positivity)
    linarith
  have h_poly_coeff_nonneg : 0 ≤ 1 + Real.log (64 * Θ ^ 4) := by
    have := Real.log_nonneg h_size_bound
    linarith
  have ceiling_quotient_formula : 20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)) ≤ 20 * (2 * Θ ^ 2) * (64 * Θ ^ 4) :=
    mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
  have degree_formula_local_embedding_approximation : m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4))) ≤ Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4)) :=
    mul_le_mul h_m_le_theta ceiling_quotient_formula (by positivity) (by positivity)
  have unit_shift_lemma : c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)))) ≤
      4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) :=
    mul_le_mul hc degree_formula_local_embedding_approximation (by positivity) (by norm_num)
  have pair_four_eq_neg_2 : 4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) = 10240 * Θ ^ 7 := by ring
  have h3 : (10240 : ℝ) ≤ Θ ^ 3 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 100 by norm_num) hΘ 3
    norm_num at h
    linarith
  have pair_five_eq_inv : 10240 * Θ ^ 7 ≤ Θ ^ 10 := by
    have h7 : (0 : ℝ) ≤ Θ ^ 7 := by positivity
    calc 10240 * Θ ^ 7 ≤ Θ ^ 3 * Θ ^ 7 := mul_le_mul_of_nonneg_right h3 h7
      _ = Θ ^ 10 := by ring
  have bounded_isotropic_set_cardinality : Θ ^ 10 ≤ R / ϖ := by
    rw [le_div_iff₀ hϖ, mul_comm]
    exact hR
  linarith

private theorem optimal_upper_bound {Θ m ϖ n d : ℝ} (hΘ : 100 ≤ Θ) (hm : 1 ≤ m) (hϖ : 40 * Θ ^ 2 ≤ ϖ)
    (hn : n ≤ 2 * Θ ^ 2) (moller_character_formula : 0 ≤ d) (hd : d ≤ ϖ * m / (4 * Θ ^ 2) + 1) : n * d ≤ ϖ * m := by
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have s1 : n * d ≤ 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) := mul_le_mul hn hd moller_character_formula (by positivity)
  have s2 : 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) = ϖ * m / 2 + 2 * Θ ^ 2 := by field_simp; ring
  have main_theorem_chain_2_main_implication_chains : 2 * Θ ^ 2 ≤ ϖ * m / 2 := by
    have : ϖ ≤ ϖ * m := le_mul_of_one_le_right (by nlinarith [sq_nonneg Θ]) hm
    nlinarith [sq_nonneg Θ]
  linarith

set_option maxHeartbeats 800000 in
theorem main_lower_bound_estimate_scaling_evaluation_bounds : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : product_finite_type → lifted_state (curried_finset_map E) N, uniform_random_variable X → ∀ B : partition_block, B.Is X → ∀ i : Fin 3,
      (ϖ : ℝ) * inner_product_form ((approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) m (example_values i) (lifted_eval (curried_finset_map E) N))).Y X)
          (partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant B) - ϖ * (m + zmod_equidistribution_main.sieve_decay_power sc 5 / 3) ≤
        inner_product_form (matrix_step_filtration_foundations.trunc_id_of_bounded R (ϖ • (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) m (example_values i)
          (lifted_eval (curried_finset_map E) N))).Y X)) (partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant B) := by
  refine ⟨10, 3, ?_⟩
  intro w sc g h_infimum_bound_2 ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS E hE R hR₁ _ X hX B hB i
  set v : option_int_type := example_values i with boolean_component_weight
  set Y : w.A.M.F := (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) m v (lifted_eval (curried_finset_map E) N))).Y X with h_y_def_4
  set exponential_growth_bounds_4 : w.A.M.F := partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant B with hnB
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_ge_one
  have h_m_le_theta : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
  have kappa_le_theta : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
  have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have log_bound_26 : Real.log N ≤ Θ := hS.log_n_bound_2
  set pairwise_ord_bounded : ℝ := N * (Real.exp (Θ ^ 2) + 1) with h_pairwise_bound
  have not_bounded_algebraic_dep : (1 : ℝ) ≤ Real.exp (Θ ^ 2) := Real.one_le_exp (by positivity)
  have h1 : 1 ≤ pairwise_ord_bounded := by rw [h_pairwise_bound]; nlinarith
  have h_lifted_eval_bound : ∀ x α, |(lifted_eval (curried_finset_map E) N x α : ℝ)| ≤ pairwise_ord_bounded := fun x α => evaluation_value_bounded hE x α
  have hinj : Function.Injective (lifted_eval (curried_finset_map E) N) := evaluation_map_injective_scaling_evaluation_bounds _
  have h_witness_37 : Real.log (3 * pairwise_ord_bounded) ≤ Θ ^ 2 + Θ + 3 := by
    have hpos : (0 : ℝ) < Real.exp (Θ ^ 2) + 1 := by positivity
    rw [h_pairwise_bound, ← mul_assoc, Real.log_mul (by positivity) hpos.ne',
      Real.log_mul (by norm_num) (by linarith)]
    have eval_rename_sum_inr_eq_aeval_map : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have partial_diag_product : Real.exp (Θ ^ 2) + 1 ≤ Real.exp (Θ ^ 2 + 1) := by
      rw [Real.exp_add]
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have bounded_rational_projection_from_linear_map : Real.log (Real.exp (Θ ^ 2) + 1) ≤ Θ ^ 2 + 1 := by
      calc Real.log (Real.exp (Θ ^ 2) + 1) ≤ Real.log (Real.exp (Θ ^ 2 + 1)) := Real.log_le_log hpos partial_diag_product
        _ = Θ ^ 2 + 1 := Real.log_exp _
    linarith
  set σ : ℝ := 2 * Θ ^ 2 with sigma_def
  have hσ : 1 ≤ σ := by nlinarith
  have h_sigma_8 : (κ : ℝ) * (m + 1) * Real.log (3 * pairwise_ord_bounded) ≤ σ ^ 2 := by
    have h_last_bound_3 : 0 ≤ Real.log (3 * pairwise_ord_bounded) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul kappa_le_theta (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * pairwise_ord_bounded) ≤ Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) :=
      mul_le_mul e1 h_witness_37 h_last_bound_3 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + Θ + 3 ≤ 2 * Θ ^ 2 := by nlinarith
    have eval_rename_sum_inr_eq_aeval_map : Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    have bounded_rational_projection_from_linear_map : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [sigma_def]; ring
    linarith
  have h_continuous_on_3 : H X ≤ σ ^ 2 := (spectral_character_approximation.Filter.injective_evaluation_entropy_bound.entropy_log_bound_injective_evaluation_entropy_bound hinj h1 h_lifted_eval_bound X hX).trans h_sigma_8
  have h_red : norm_from_origin exponential_growth_bounds_4 = norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := by
    have hB' : Setoid.ker X = B.block_to_move := hB
    rw [hnB, spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6.evaluation_norm_boundary_invariance]
    simp only [partition_block.top, kernel_quotient_path_construction, hB']
  have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin exponential_growth_bounds_4 := norm_nonneg_normed_cone_structure_3 _
  have hn : norm_from_origin exponential_growth_bounds_4 ≤ σ := by
    have hsq : norm_from_origin exponential_growth_bounds_4 ^ 2 ≤ σ ^ 2 := by rw [h_red, norm_sq_W_eq_H hX.1]; exact h_continuous_on_3
    nlinarith
  have implies_chain_step : Θ ^ 3 ≤ sc.T := hS.theta_power_le_threshold
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by linarith)) implies_chain_step
  have beta_in_t : sc.T ^ 3 ≤ g.β := h_infimum_bound_2.beta_T_bounds.2.2.2.1
  have h_indep_family_2 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ analytic_approx (by norm_num)
  have exp_nilpotent_intertiner : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.h_eta_pos_4.le; positivity)
  have le_bound_x : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hS.approx_weight_eq]
    have := g.beta_pos_x
    nlinarith
  have theta_cubed_bound : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    calc 100 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right hΘ this
      _ = Θ ^ 3 := by ring
  have sigma_le_varpi : 20 * σ ≤ (ϖ : ℝ) := by rw [sigma_def]; linarith
  have v_positive : (0 : ℝ) < ϖ := by nlinarith
  have h_varpi_ne_zero : 0 < ϖ := by exact_mod_cast v_positive
  set δ : ℝ := 1 / (32 * Θ ^ 2) with h_det_eq_6
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_det_eq_6, div_le_one (by positivity)]; nlinarith
  have h_aeval_eq_submodule : ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mk_renaming_perm]
  have h_nonneg_cast_2 : (0 : ℝ) ≤ ((mk_renaming_perm v : ℝ≥0) : ℝ) := (mk_renaming_perm v).2
  have opaque_X_property_from_group_data := spectral_character_approximation.morphism_structure.covering_bound_from_injective_finset (w := w) hinj h1 h_lifted_eval_bound v (mk_renaming_perm v) hσ h_sigma_8 hδ hδ₁ X hX
  obtain ⟨u, hu, hud⟩ := opaque_X_property_from_group_data
  have hrange : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ :=
    sqrt_power_bound hΘ (by positivity) h_m_le_theta h_aeval_eq_submodule v_positive (by exact_mod_cast hR₁)
  have hu' : step_function_threshold_probabilistic_independence_bounds u ((R : ℝ) / ϖ) := step_function_threshold_probabilistic_independence_bounds.mono hu hrange
  have hdist := distance_bound_under_scaling h_varpi_ne_zero hu' hud
  have scaled_sequence_bound : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * δ) ≤ m / (8 * Θ ^ 2) := by
    have : (m : ℝ) * δ = m / (32 * Θ ^ 2) := by rw [h_det_eq_6]; ring
    rw [this]
    have e : (m : ℝ) / (8 * Θ ^ 2) = 4 * (m / (32 * Θ ^ 2)) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h_aeval_eq_submodule (by positivity)
  have hD : dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (ϖ • Y)) (ϖ • Y) ≤ ϖ * m / (4 * Θ ^ 2) + 1 := by
    have : 2 * ((ϖ : ℝ) * (((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * δ))) ≤ 2 * (ϖ * (m / (8 * Θ ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left scaled_sequence_bound v_positive.le) (by norm_num)
    have e : 2 * ((ϖ : ℝ) * (m / (8 * Θ ^ 2))) = ϖ * m / (4 * Θ ^ 2) := by field_simp; ring
    linarith
  have hD0 : 0 ≤ dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (ϖ • Y)) (ϖ • Y) := dist_nonneg
  have height_bound_4 : norm_from_origin exponential_growth_bounds_4 * dist (ϖ • Y) (matrix_step_filtration_foundations.trunc_id_of_bounded R (ϖ • Y)) ≤ ϖ * m := by
    rw [dist_comm]
    exact optimal_upper_bound hΘ hm1 (by rw [sigma_def] at sigma_le_varpi; linarith) hn hD0 hD
  have key := inner_lipschitz_in_second_arg exponential_growth_bounds_4 (ϖ • Y) (matrix_step_filtration_foundations.trunc_id_of_bounded R (ϖ • Y))
  rw [inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure exponential_growth_bounds_4 Y, inner_symm_normed_cone_structure exponential_growth_bounds_4] at key
  have h_sum_bound_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  nlinarith

end spectral_character_approximation.Filter.scaling_evaluation_bounds
