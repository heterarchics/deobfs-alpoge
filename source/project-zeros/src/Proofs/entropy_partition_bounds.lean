module

public import Proofs.spectral_frame_parameters
public import Proofs.gauss_sum_multi_estimate
public import Proofs.convex_foldr_approximation
public import Proofs.finite_sum_convex_fubini
public import Proofs.additive_combination_sieve
public import Proofs.additive_sieve_properties
public import Proofs.cone_divergence_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.entropy_partition_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private theorem predicate_monotone_in_parameter_entropy_partition_approximation {c c' : ℕ} (hcc : c ≤ c') {sc : sieve_parameter_context} {g : Parameters} {S z : ℝ}
    (h : approx_condition_D c' sc g S z) : approx_condition_D c sc g S z := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) (h.h_z_lower_bound.trans h.kappa_z_bound)
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx) h.beta_T_bounds.2.2.2.1
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact ⟨main_hypothesis_bundle_main_sieve_estimate.mono hcc h.beta_T_bounds, h.h_z_lower_bound, h.kappa_z_bound, le_trans (pow_le_pow_right₀ hS1 hcc) h.s_bound_t, h.n_le_two_en,
    h.log_bound_34, h.lower_monotone_in_level, h.exp_neg_keta_le_three_pow, h.eta_bound_7, le_trans (pow_le_pow_right₀ h_product_ge_one hcc) h.threshold_bound_5⟩

private theorem product_swap_fubini (w : main_construction_data_additive_combinatorics_sieve) {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] {Γ : σ × ι → Type} {Z : ∀ k, product_finite_type → Γ k} (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).step_mean = 0 ∧ stabilizer_of_coloring (Z k) (u k)) :
    span_of_finset_pairwise Finset.univ u = span_of_finset_pairwise Finset.univ fun i => span_of_finset_pairwise Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family one_point_weighted_sum_probabilistic_independence_bounds (x := u) fun k => ⟨zero_implies_vanishing_under_hypothesis w.A.prod (hu k).1, (hu k).2⟩
  exact finite_sum_fubini hK u hmem

private theorem zero_is_in_zero_set (A : matroid_structure_entropy_decomposition_determinant_3) : convex_cone_with_addition {x : A.M.F | x.step_mean = 0} :=
  ⟨step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, fun c u hu => by
    show (c • u).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, show u.step_mean = 0 from hu, mul_zero], fun u hu v boolean_component_weight => by
    show (u ⊞₂ v).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, show u.step_mean = 0 from hu, show v.step_mean = 0 from boolean_component_weight, add_zero]⟩

private theorem technical_inequality_chain {T S β : ℝ} {N c₁ c₂ c : ℕ} (hT : 100 ≤ T) (hS : 100 ≤ S) (hST : S ^ c ≤ T)
    (hβ : T ^ c ≤ β) (hcc : c₁ + c₂ + 8 ≤ c) (hN1 : 1 ≤ N) (h_meet_step : (N : ℝ) ≤ T) :
    0 < (T ^ 2)⁻¹ / 4 ∧ (T ^ 2)⁻¹ / 4 ≤ 1 ∧ 4 * N * ((T ^ 2)⁻¹ / 4) ≤ √N * (S ^ c₁)⁻¹ ∧
      2 * (N * (S ^ c₂ + 2)) ≤ 2 * N * S ^ (c₂ + 1) ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
        Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 2 * N * β * S ^ (c₂ + 1) := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by linarith
  have hc1 : 1 ≤ c := by omega
  have h_s_le_bound : S ≤ T := le_trans (by simpa using pow_le_pow_right₀ hS1 hc1) hST
  have h_pow_le_t_4 : S ^ c₁ ≤ T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hST
  have h_pow_pos_12 : 0 < S ^ c₁ := pow_pos hS0 _
  have one_le_pow_10 : 1 ≤ S ^ c₂ := one_le_pow₀ hS1
  have power_succ_lower_bound : S ^ c₂ + 2 ≤ S ^ (c₂ + 1) := by
    rw [pow_succ]
    nlinarith
  have iterated_tower_bounds_2 : 0 < T ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · have : (T ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  · have h1 : 4 * N * ((T ^ 2)⁻¹ / 4) = N / T ^ 2 := by ring
    have h2 : (N : ℝ) / T ^ 2 ≤ T⁻¹ := by
      rw [div_le_iff₀ iterated_tower_bounds_2, pow_two, ← mul_assoc, inv_mul_cancel₀ valuation_subring_integral.ne', one_mul]
      exact h_meet_step
    have h3 : T⁻¹ ≤ (S ^ c₁)⁻¹ := inv_anti₀ h_pow_pos_12 h_pow_le_t_4
    have h4 : (S ^ c₁)⁻¹ ≤ √N * (S ^ c₁)⁻¹ :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hN)
    rw [h1]
    linarith
  · nlinarith
  ·
    have hA : 0 < 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) := by positivity
    have hA' : 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) = 8 * N * (S ^ c₂ + 2) * T ^ 2 := by
      field_simp
      ring
    have hSc : S ^ (c₂ + 1) ≤ T ^ (c₂ + 1) := pow_le_pow_left₀ hS0.le h_s_le_bound _
    have nonvanishing_log_representation : Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 8 * T ^ (c₂ + 4) := by
      have h1 := Real.log_le_sub_one_of_pos hA
      rw [hA'] at h1 ⊢
      have h2 : 8 * N * (S ^ c₂ + 2) * T ^ 2 ≤ 8 * T * T ^ (c₂ + 1) * T ^ 2 := by
        have := mul_le_mul h_meet_step (power_succ_lower_bound.trans hSc) (by positivity) valuation_subring_integral.le
        nlinarith [pow_pos valuation_subring_integral 2]
      have h3 : 8 * T * T ^ (c₂ + 1) * T ^ 2 = 8 * T ^ (c₂ + 4) := by ring
      linarith
    have house_pow_le_pow_house : 16000 * T ^ (c₂ + 5) ≤ T ^ c := by
      have h1 : T ^ (c₂ + 8) ≤ T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
      have h2 : T ^ (c₂ + 8) = T ^ (c₂ + 5) * T ^ 3 := by ring
      have h3 : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
        norm_num at this ⊢
        linarith
      have h4 : 0 < T ^ (c₂ + 5) := by positivity
      nlinarith
    have v_le_bound_expr : 2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ β := by
      have h5 : 2000 * (N : ℝ) * (8 * T ^ (c₂ + 4)) ≤ 16000 * T ^ (c₂ + 5) := by
        have : T ^ (c₂ + 5) = T * T ^ (c₂ + 4) := by ring
        rw [this]
        nlinarith [pow_pos valuation_subring_integral (c₂ + 4)]
      have reduction_coordinate_height_dichotomy : 2000 * (N : ℝ) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
          2000 * N * (8 * T ^ (c₂ + 4)) := mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
      linarith
    have beta_ne_zero : 0 ≤ β := le_trans (by positivity) hβ
    have e1 : N * (β * S ^ c₂) ≤ N * β * S ^ (c₂ + 1) := by
      have : S ^ c₂ ≤ S ^ (c₂ + 1) := pow_le_pow_right₀ hS1 (by omega)
      have := mul_le_mul_of_nonneg_left this (mul_nonneg valuation_bound_submodule_2.le beta_ne_zero)
      nlinarith
    have e2 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
        N * β * S ^ (c₂ + 1) := by
      have h7 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) =
          (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) := by ring
      rw [h7]
      have z_sub_x_ne_zero : (N : ℝ) * (S ^ c₂ + 2) ≤ N * S ^ (c₂ + 1) := mul_le_mul_of_nonneg_left power_succ_lower_bound valuation_bound_submodule_2.le
      calc (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)))
          ≤ (N * S ^ (c₂ + 1)) * β := by
            rcases le_or_gt 0 (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) with h | h
            · exact mul_le_mul z_sub_x_ne_zero v_le_bound_expr h (by positivity)
            · nlinarith [mul_pos valuation_bound_submodule_2 (by positivity : (0:ℝ) < S ^ c₂ + 2)]
        _ = N * β * S ^ (c₂ + 1) := by ring
    linarith

theorem main_construction_bound_entropy_partition_approximation (hH : uniform_nonempty_property) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ),
    approx_condition_D c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.consistent_weighting (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (N : ℕ), 1 ≤ N → (N : ℝ) ≤ sc.T →
    ∀ X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1), uniform_random_variable (fun ω k => X k ω) →
      w.approximation_sequence (w.build_mf_from_j_x N J X) (2 * N * S ^ c₂) (2 * N * g.β * S ^ c₂) (2 * Real.sqrt N * (S ^ c₁)⁻¹) := by
  intro c₁
  obtain ⟨c₂, c₀, hC⟩ := spectral_character_approximation.multi_dimensional_estimate hH c₁
  refine ⟨c₂ + 1, max c₀ (c₁ + c₂ + 8), ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hqz J N hN1 h_meet_step X hX
  have hc0 : c₀ ≤ max c₀ (c₁ + c₂ + 8) := le_max_left _ _
  have hcc : c₁ + c₂ + 8 ≤ max c₀ (c₁ + c₂ + 8) := le_max_right _ _
  have omega1_relation : approx_condition_D c₀ sc g S z := predicate_monotone_in_parameter_entropy_partition_approximation hc0 hM
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_height_bound_6 : (100 : ℝ) ≤ S := hM.h_z_lower_bound.trans hM.kappa_z_bound
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_beta_bound_12 : sc.T ^ max c₀ (c₁ + c₂ + 8) ≤ g.β := hM.beta_T_bounds.2.2.2.1
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx) h_beta_bound_12
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have zero_character_bounded_denominator : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    have house_pow_le_pow_house : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ (c₁ + c₂ + 8) := pow_le_pow_right₀ h_product_ge_one hc0
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left house_pow_le_pow_house hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  let param_index_for_constant : (product_finite_type → ∀ α : σ, ZMod (q α)) → w.A.M.F := fun E => w.multi_sieve_apply J fun α ω => E ω α
  have h_diag_eq_pow : Eqv param_index_for_constant := by
    intro g' E hE
    show g' • span_of_finset_pairwise Finset.univ _ = span_of_finset_pairwise Finset.univ _
    rw [smul_finite_sum]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) (independent_projection_additive_combinatorics_sieve (X := fun α ω => E ω α) hE α)]
    rfl
  have h_ring_int_ne_zero : ∀ E, uniform_random_variable E → (param_index_for_constant E).step_mean = 0 := fun E hE =>
    (zero_is_in_zero_set w.A).span_of_finset_pairwise fun α _ => (J α).mean _ (independent_projection_additive_combinatorics_sieve (X := fun α ω => E ω α) hE α)
  have hy₀ : ∀ E, uniform_random_variable E → ∃ y₀, IsRat w.d y₀ (S ^ c₂) (g.β * S ^ c₂) ∧ dist y₀ (param_index_for_constant E) ≤ (S ^ c₁)⁻¹ :=
    fun E hE => hC w sc g S z omega1_relation σ hσ a ha q zero_character_bounded_denominator hqz J (fun α ω => E ω α) hE
  have h_det_unit : ∀ k, uniform_random_variable (X k) := (indep_pi_iff.mp hX).1
  have hXI : mutually_independent X := (indep_pi_iff.mp hX).2
  let equiv_reflexive_equivariant_group_action_invariance : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → ∀ α : σ, ZMod (q α)) :=
    { toFun := fun F i α => F (α, i), invFun := fun G k => G k.2 k.1,
      left_inv := fun F => rfl, right_inv := fun G => rfl }
  let is_bounded_element_bounded_integer_matrix_constructions : Fin N → product_finite_type → ∀ α : σ, ZMod (q α) := fun i ω α => X (α, i) ω
  have hXs : uniform_random_variable fun ω i => is_bounded_element_bounded_integer_matrix_constructions i ω := hX.comp (equiv_is_valid equiv_reflexive_equivariant_group_action_invariance)
  have proper_analytic_action_7 : ∀ i, uniform_random_variable (is_bounded_element_bounded_integer_matrix_constructions i) := (indep_pi_iff.mp hXs).1
  obtain ⟨to_onnf_abbrev, I, hId, not_indep_x⟩ := mutually_independent.cardinality_injection_bound (indep_pi_iff.mp hXs).2
  let reindexed_process_def : Fin N → product_finite_type → ∀ α : σ, ZMod (q α) := fun i => loc_action to_onnf_abbrev (is_bounded_element_bounded_integer_matrix_constructions i)
  let h_matrix_map : Fin N → product_finite_type → Unit := fun _ _ => ()
  let eval_preserved_under_equivalence : (Fin N → ∀ α : σ, ZMod (q α)) ≃ (Fin N → (∀ α : σ, ZMod (q α)) × Unit) :=
    { toFun := fun G i => (G i, ()), invFun := fun G i => (G i).1,
      left_inv := fun G => rfl, right_inv := fun G => rfl }
  have proper_analytic_data_6 : uniform_random_variable fun ω i => reindexed_process_def i ω := hXs.loc_action to_onnf_abbrev
  have hU : uniform_random_variable fun ω i => (reindexed_process_def i ω, h_matrix_map i ω) := proper_analytic_data_6.comp (equiv_is_valid eval_preserved_under_equivalence)
  have hIn : ∀ i, DependsOn (shifted_pair (reindexed_process_def i) (h_matrix_map i)) (I i : Set pair_index_type_entropy_decomposition_determinant) := fun i ω ω' h =>
    Prod.ext (not_indep_x i h) rfl
  obtain ⟨y, hyR, -, h_directed, -⟩ := approximation_with_independence_field_galois_approximation w param_index_for_constant h_diag_eq_pow h_ring_int_ne_zero hy₀ hN1 reindexed_process_def h_matrix_map hU I hIn hId
  have h_build_mf_eq : w.build_mf_from_j_x N J X = span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i) :=
    product_swap_fubini w hXI (fun k => (J k.1).Y (X k))
      (fun k => ⟨(J k.1).mean _ (h_det_unit k), (J k.1).fix _ (h_det_unit k)⟩)
  have hg : (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (reindexed_process_def i)) = to_onnf_abbrev • span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i) := by
    rw [smul_finite_sum]
    congr 1
    funext i
    exact (h_diag_eq_pow to_onnf_abbrev (is_bounded_element_bounded_integer_matrix_constructions i) (proper_analytic_action_7 i)).symm
  have hST : S ^ max c₀ (c₁ + c₂ + 8) ≤ sc.T := hM.s_bound_t
  obtain ⟨h_delta_nonneg_3, hδ1, hdist, hrange, h_log_height_sum⟩ :=
    technical_inequality_chain (N := N) (c₁ := c₁) (c₂ := c₂) h_sc_lower_bound h_height_bound_6 hST h_beta_bound_12 hcc hN1 h_meet_step
  have hR1 : (1 : ℝ) ≤ S ^ c₂ := one_le_pow₀ hS1
  obtain ⟨v, boolean_component_weight, h_val_lt_one_6, -⟩ := rational_approximation_finset_field_galois_approximation w (Finset.univ : Finset (Fin N)) (N := N) (by simp) y
    (fun i _ => (hyR i).mean) (fun _ => g.β * S ^ c₂) (fun _ => 0)
    (fun i _ => ⟨y i, hyR i, by simp⟩) h_delta_nonneg_3 hδ1 hR1 rfl rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, zero_add] at boolean_component_weight h_val_lt_one_6
  refine ⟨to_onnf_abbrev⁻¹ • v, (IsRat.g w.f_prime_additive boolean_component_weight to_onnf_abbrev⁻¹).mono hrange h_log_height_sum, ?_⟩
  rw [h_build_mf_eq]
  calc dist (to_onnf_abbrev⁻¹ • v) (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i))
      = dist v (to_onnf_abbrev • span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) := by
        rw [← dist_smul to_onnf_abbrev, smul_inv_smul]
    _ = dist v (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (reindexed_process_def i)) := by rw [hg]
    _ ≤ dist v (span_of_finset_pairwise Finset.univ y) + dist (span_of_finset_pairwise Finset.univ y) (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (reindexed_process_def i)) :=
        dist_triangle _ _ _
    _ ≤ √N * (S ^ c₁)⁻¹ + √N * (S ^ c₁)⁻¹ := add_le_add (h_val_lt_one_6.trans hdist) h_directed
    _ = 2 * √N * (S ^ c₁)⁻¹ := by ring

end spectral_character_approximation.entropy_partition_approximation

end
