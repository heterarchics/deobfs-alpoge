module

public import Proofs.iterated_sequence_build
public import Proofs.galois_field_decomposition
public import Proofs.diophantine_approximation_bounds_3
public import Proofs.energy_residual_bounds
public import Proofs.continuous_lub_selection
public import Proofs.continuous_lub_embedding_2
public import Proofs.lattice_step_functions
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_threshold_annihilation_and_distance_bound : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m q : ℕ) [NeZero q] (a : bounded_measurable_function L) (X : product_finite_type → vec_mod_q E.w.D q), E.parameter_size_constraints_complexity_degree_bounds m a q → uniform_random_variable X →
      E.S.lub_value (E.S.base_point (E.A • E.ℛ.sieve_map_definition a q X)) = 0 ∧ dist (E.S.base_point (E.A • E.ℛ.sieve_map_definition a q X)) filtration_data_field_galois_approximation.o ≤ E.A * E.Z ^ 2 := by
  obtain ⟨c, hc⟩ := exists_uniform_residual_bound (L := L)
  refine ⟨c, fun E hE m q _ a X h_good_regime hX => ⟨(E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (E.A • E.ℛ.sieve_map_definition a q X) 0).2.1, ?_⟩⟩
  have h1 := hc E hE m q a X h_good_regime hX
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have h0 := norm_nonneg_normed_cone_structure_3 (E.ℛ.sieve_map_definition a q X)
  have hn : norm_from_origin (E.ℛ.sieve_map_definition a q X) ≤ E.Z := by nlinarith
  have hc' : norm_from_origin (E.ℛ.sieve_map_definition a q X).is_rat_of ≤ norm_from_origin (E.ℛ.sieve_map_definition a q X) := by
    have h2 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp (by rw [finite_strict_complete_distance.val_eq_M_val]; exact E.w.W.mass) (E.ℛ.sieve_map_definition a q X)
    have h3 := norm_nonneg_normed_cone_structure_3 (E.ℛ.sieve_map_definition a q X).is_rat_of
    nlinarith [sq_nonneg (E.ℛ.sieve_map_definition a q X).step_mean]
  calc dist (E.S.base_point (E.A • E.ℛ.sieve_map_definition a q X)) filtration_data_field_galois_approximation.o = norm_from_origin (E.A • E.ℛ.sieve_map_definition a q X).is_rat_of :=
        E.S.pair_equiv_fin_mul.dist_projection_to_origin_eq_norm _
    _ = E.A * norm_from_origin (E.ℛ.sieve_map_definition a q X).is_rat_of := by rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal]
    _ ≤ E.A * E.Z := mul_le_mul_of_nonneg_left (hc'.trans hn) E.A.2
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) E.A.2

theorem sum_beta_bound_under_injectivity (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r₀ q : ℕ) [NeZero q] (g : quotient_valid_sections L) (X : product_finite_type → vec_mod_q E.w.D q) (n : E.S.X), 1 ≤ m → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, g τ j ≤ m) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, g x.1 x.2 ≠ 0 → g y.1 y.2 ≠ 0 → E.galois_action_shift x = E.galois_action_shift y → x = y) →
      (∀ V, E.fiber_sum g V ≤ r₀) → E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word g) q → E.good_norm_condition m r₀ q → uniform_random_variable X → E.S.lub_value n = 0 →
      dist n filtration_data_field_galois_approximation.o ≤ E.A * E.Z ^ 2 →
      ∑ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, E.S.b (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ j (g τ j))) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.sieve_map_definition (E.mk_word g) q X) n := by
  intro k
  obtain ⟨c, hc⟩ := sum_lower_bound_approximation_diophantine_approximation_main_10 hH k
  refine ⟨c, fun E hE m r₀ q _ g X n hm hr hg huniq bound_second h_good_regime depth_bound_hypothesis hX hvol hdist => ?_⟩
  classical
  have h_step_fn_eq_word : ∀ f : quotient_valid_sections L, E.weighted_step_function (fun τ j k => if k < f τ j then 1 else 0) = E.mk_word f := by
    intro f
    funext τ k μ
    simp only [main_structure_spectral_character_approximation.weighted_step_function, main_structure_spectral_character_approximation.mk_word]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ f : quotient_valid_sections L, (∀ τ, ∀ j < E.alg_closure_zmod_p_unitary_approximation_setup, f τ j = 0) → E.S.b (E.ℛ.sieve_map_definition (E.mk_word f) q X) n = 0 := by
    intro f hf
    have e : E.mk_word f = 0 := by
      funext τ k μ
      simp only [main_structure_spectral_character_approximation.mk_word, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hf τ j (Finset.mem_range.1 hj)]
      simp
    rw [e, E.ℛ.zero]
    exact E.S.pair_equiv_fin_mul.prime_pl_coeff_zero n
  set v : weight_function_type L := fun τ j k => if k < g τ j then 1 else 0 with boolean_component_weight
  have h_selector_def : E.weighted_step_function v = E.mk_word g := h_step_fn_eq_word g
  have hu := hc E hE m r₀ q v g X n hm h_good_regime.2.2.1 h_good_regime.2.1 hr hg (by rw [h_selector_def]; exact h_good_regime.2.2.2.1)
    (fun τ j μ => by rw [h_selector_def]) bound_second h_good_regime.2.2.2.2 depth_bound_hypothesis hX hvol hdist
  rw [h_selector_def] at hu
  refine le_trans (sub_le_sub_right ?_ _) hu
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := E.galois_action_shift) (t := E.product_of_G)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_le_sum fun V _ => ?_
  set g_in_v : quotient_valid_sections L := fun τ j => if E.galois_action_shift (τ, j) = V then g τ j else 0 with hgV
  have hres : E.fiber_restriction v V = fun τ j k => if k < g_in_v τ j then 1 else 0 := by
    funext τ j k
    simp only [main_structure_spectral_character_approximation.fiber_restriction, boolean_component_weight, hgV]
    by_cases hV : E.galois_action_shift (τ, j) = V
    · rw [if_pos hV, if_pos hV]
    · rw [if_neg hV, if_neg hV, if_neg (Nat.not_lt_zero k)]
  rw [hres, h_step_fn_eq_word]
  by_cases hex : ∃ x ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = V), g x.1 x.2 ≠ 0
  · obtain ⟨x₀, hx₀, g_nonzero_at_x⟩ := hex
    have x0_in_omega : E.galois_action_shift x₀ = V := (Finset.mem_filter.1 hx₀).2
    have house_one_le_one_house_function_and_theta_polynomials : g_in_v = single_embedding_indicator x₀.1 x₀.2 (g x₀.1 x₀.2) := by
      funext τ j
      simp only [hgV, single_embedding_indicator]
      by_cases h_tau_le_j : (τ, j) = x₀
      · subst h_tau_le_j
        simp [x0_in_omega]
      · have hn : ¬ (τ = x₀.1 ∧ j = x₀.2) := fun h => h_tau_le_j (Prod.ext h.1 h.2)
        rw [if_neg hn]
        split_ifs with hV
        · by_contra kernel_nonzero_2
          exact h_tau_le_j (huniq (τ, j) x₀ kernel_nonzero_2 g_nonzero_at_x (hV.trans x0_in_omega.symm))
        · rfl
    rw [Finset.sum_eq_single x₀, house_one_le_one_house_function_and_theta_polynomials]
    · intro x hx kernel_nonzero_2
      have hgx : g x.1 x.2 = 0 := by
        by_contra h
        exact kernel_nonzero_2 (huniq x x₀ h g_nonzero_at_x ((Finset.mem_filter.1 hx).2.trans x0_in_omega.symm))
      rw [hgx]
      exact house_zero_eq_zero_house_function_and_theta_polynomials _ fun τ j _ => by simp [single_embedding_indicator]
    · intro h
      exact absurd hx₀ h
  · push_neg at hex
    rw [house_zero_eq_zero_house_function_and_theta_polynomials g_in_v ?_]
    · refine Finset.sum_nonpos fun x hx => ?_
      rw [hex x hx]
      exact (house_zero_eq_zero_house_function_and_theta_polynomials _ fun τ j _ => by simp [single_embedding_indicator]).le
    · intro τ j hj
      simp only [hgV]
      split_ifs with hV
      · exact hex (τ, j) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, hV⟩)
      · rfl

end spectral_character_approximation.main_structure_spectral_character_approximation

end
