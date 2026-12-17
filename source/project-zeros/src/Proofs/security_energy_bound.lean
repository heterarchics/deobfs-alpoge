module
public import Proofs.multidimensional_sieve_approximation
public import Proofs.approximate_linear_combination
public import Proofs.cone_divergence_independence
public import Proofs.bounded_path_discretization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.security_energy_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

private theorem bound_monotone_in_radius_security_energy_estimates {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] (y : approximation_data_field_sieve_construction w Γ) {R B o ρ : ℝ}
    (h : ∀ X : product_finite_type → Γ, uniform_random_variable X → w.approximation_sequence (y.Y X) R B o) (hρ : R ≤ ρ) : matrix_word_data.approximable_by_ball y ρ o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, entropy_decomposition_determinant.probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds.shift_error_bound hu.range hρ, hd⟩

private theorem volume_bound_inequality_cone_evaluation_bounds_2 {G e N S : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * G) (hS : S = N * (G + 2)) :
    8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3 ≤ (G / e) ^ 20 := by
  set K := e⁻¹ with hK
  have hK1 : 1 ≤ K := one_le_inv_iff₀.2 ⟨he, he1⟩
  have h_min_spec : 0 ≤ G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have alg_dep_matroid_closure : S ≤ 4 * G ^ 2 := by
    rw [hS]; nlinarith
  have h_house_bound_10 : 1 ≤ 2 * S / e := by
    rw [le_div_iff₀ he, hS]; nlinarith
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg h_house_bound_10
  have nonvanishing_log_representation : Real.log (2 * S / e) ≤ 8 * G ^ 2 * K := by
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    rw [div_eq_mul_inv, ← hK]
    nlinarith
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have implication_chain_2 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_g_le_iterate : (10 : ℝ) ^ 20 ≤ G ^ 10 := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ G ^ 10 := pow_le_pow_left₀ (by norm_num) hG 10
  have k_subset_k' : K ≤ K ^ 20 := le_self_pow₀ hK1 (by norm_num)
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / 1 ^ 3
      = 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) := by ring
    _ ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * ((2 * G) * G + 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 2 * K)) := by
        gcongr
    _ = 256 * G ^ 5 * (2 * G ^ 2 + 128000 * G ^ 5 * K) := by ring
    _ ≤ 256 * G ^ 5 * (130000 * G ^ 5 * K) := by
        gcongr
        nlinarith [mul_le_mul implication_chain_2 hK1 zero_le_one (by positivity : (0 : ℝ) ≤ G ^ 5)]
    _ = 33280000 * G ^ 10 * K := by ring
    _ ≤ G ^ 10 * G ^ 10 * K ^ 20 := by
        have hK0 : 0 ≤ K := by linarith
        have h1 : 33280000 * G ^ 10 * K ≤ G ^ 10 * G ^ 10 * K := by
          have : (33280000 : ℝ) ≤ G ^ 10 := by linarith
          have point_map_eval : 0 ≤ G ^ 10 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg point_map_eval hK0)]
        exact h1.trans (mul_le_mul_of_nonneg_left k_subset_k' (by positivity))
    _ = (G / e) ^ 20 := by rw [div_eq_mul_inv, mul_pow, ← hK]; ring

theorem main_security_bound (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      matrix_word_data.approximable_by_ball (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u) ρ (sc.T ^ c₁)⁻¹ ∧
      matrix_word_data.approximable_by_ball (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N) ρ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c_prime, h_deriv_bound_4⟩ := main_approximation_existence_multidimensional_sieve hS c₁
  refine ⟨max c_prime (c₁ + 2), fun c hc w sc g hR hβ Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton J u hu ρ hρ => ?_⟩
  have h_closed_bound := h_deriv_bound_4 c (le_of_max_le_left hc) w sc g hR hβ e st m l L q₀ N Q H h_set_eq_singleton J u hu
  refine ⟨?_, bound_monotone_in_radius_security_energy_estimates _ h_closed_bound.2.2.2.1 hρ⟩
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have analytic_approx : 1 ≤ sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine h_set_eq_singleton.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  set ceiling_of_N := Fintype.card σ + 1 with h_n_inl
  have h_ceil_le_t : (ceiling_of_N : ℝ) ≤ sc.T + 1 := by rw [h_n_inl]; push_cast; linarith
  have card_pos_inst : (1 : ℝ) ≤ ceiling_of_N := by rw [h_n_inl]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one (by linarith)]; linarith)
  intro X hX
  have hXs : uniform_random_variable fun o => e.rel_update u (X o) := matrix_word_data.composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality u) X hX
  have proper_analytic_action_4 : ∀ α, uniform_random_variable fun o => e.rel_update u (X o) α := fun α =>
    independent_projection_additive_combinatorics_sieve (X := fun α o => e.rel_update u (X o) α) hXs α
  obtain ⟨lt_max_right, -⟩ := w.approximate_linear_combination_bound Finset.univ (N := ceiling_of_N) (by rw [h_n_inl, Finset.card_univ]; omega)
    (by rw [h_n_inl]; omega) (fun α => (J α).Y fun o => e.rel_update u (X o) α) (fun _ => 1) sc.ω
    (fun α _ => (J α).mean _ (proper_analytic_action_4 α)) (fun α _ => (J α).approx _ (proper_analytic_action_4 α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) he he1 one_pos rfl
    ((volume_bound_inequality_cone_evaluation_bounds_2 (by linarith) he he1 card_pos_inst (by linarith) rfl).trans sc.scale_bound)
  simp only [one_smul] at lt_max_right
  obtain ⟨y, hy, hd⟩ := lt_max_right
  refine ⟨y, entropy_decomposition_determinant.probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds.shift_error_bound hy.range ?_, hd.trans ?_⟩
  · have h_min_spec : 0 ≤ sc.G := by linarith
    have h3 : (12 : ℝ) ≤ sc.G ^    3 := by
      calc (12 : ℝ) ≤ 100 ^ 3 :=   by norm_num
        _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h5 : sc.G ^ 5 = sc.G ^    2 * sc.G ^ 3 := by ring
    have three_n_le_gn : (ceiling_of_N : ℝ) ≤ 2 * sc.G := by linarith
    have : 2 * ((ceiling_of_N : ℝ) * (sc.G + 2)) ≤ 12 * sc.G ^ 2 := by nlinarith
    refine le_trans ?_ hρ
    rw [h5]
    nlinarith [sq_nonneg sc.G]
  · have h_cd_positive : 0 < sc.T := by linarith
    have valued_unique_under_divisibility : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
      refine hR.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx ?_))
      exact le_trans (le_max_right _ _) hc
    have h_pow_le_pow_48 : 20 * (ceiling_of_N : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have hsplit : (sc.T ^ (c₁ +    2))⁻¹ * sc.T ^ 2 = (sc.T ^ c₁)⁻¹ := by
      rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    calc 20 * (ceiling_of_N : ℝ) * sc.e ≤ sc.T ^ 2 * (sc.T ^ (c₁ + 2))⁻¹ :=
          mul_le_mul h_pow_le_pow_48 valued_unique_under_divisibility he.le (by positivity)
      _ = (sc.T ^ c₁)⁻¹ := by rw   [mul_comm, hsplit]

end spectral_character_approximation.global_zeta_properties.security_energy_estimates
