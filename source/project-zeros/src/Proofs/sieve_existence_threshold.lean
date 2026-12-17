module

public import Proofs.index_type_extension
public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.zeta_approximation_bundle
public import Proofs.iterative_zeta_existence
public import Proofs.chinese_remainder_lift
public import Proofs.bounded_integer_exponential
public import Proofs.main_existence_approximation
public import Proofs.sieve_main_estimate_2
public import Proofs.gauss_sum_transfer
public import Proofs.sieve_zeta_extension
public import Proofs.free_lattice_independence
public import Proofs.predicate_height_bounds
import Proofs.pl_preserves_distance

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

open Classical

theorem main_sieve_existence_sieve_iteration_core (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ power_bound_property : ℝ, 0 < power_bound_property → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → sc.n = n → threshold_conditions c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → parameter_conditions η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ power_bound_property * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : approximation_data_admissible_function_sieve w sc h η (fun α => grid_function_type.exists_J_prime_halved (g α)) (fun _ => 2 ^ side) D (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5),
    zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α => (grid_function_type.exists_J_prime_halved (g α)).iterative_join h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (2 * δ + zmod_equidistribution_main.sieve_decay_power sc 5) →
    Nonempty (approximation_data_structure_sieve_construction_estimates w sc h η (σ₁ × Fin N) (fun α => g (Sum.inl α.1)) (2 ^ side)
      (N * D - N * h * (∑ i : σ₀, grid_function_type.wt (grid_function_type.exists_J_prime_halved (g (Sum.inr i))) η m 0 (log_threshold_exponent η)) * (side * Real.log 2) +
        C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + zmod_equidistribution_main.sieve_decay_power sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c₀ * Real.log sc.T) (C * δ + zmod_equidistribution_main.sieve_decay_power sc 9)) := by
  obtain ⟨c₀, coproduct_pair_prop⟩ := main_sieve_estimate.main_transference_theorem_main_sieve_estimate hH
  obtain ⟨zeta_assembly_result, quadratic_fourier_bound⟩ := iterative_zeta_approximation_assembly.main_assembly_theorem_iterative_zeta_approximation_assembly c₀
  obtain ⟨zeta_approximation, h_in_restrict_support⟩ := iterative_zeta_approximation_assembly.iterative_zeta_existence hH c₀
  obtain ⟨main_approx, index_membership⟩ := extension_existence_and_fiber_construction.main_existence_and_approximation hH
  obtain ⟨h_existence_2, mem_adjoin_inverse_eval⟩ := extension_existence_and_fiber_construction.sieve_main_estimate_sieve_approximation_existence c₀
  refine ⟨zeta_assembly_result + zeta_approximation + main_approx + h_existence_2, fun power_bound_property hKc => ?_⟩
  obtain ⟨C, spectrum_map_comp, noetherian_factorization⟩ := mem_adjoin_inverse_eval power_bound_property hKc
  refine ⟨C, spectrum_map_comp, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := quadratic_fourier_bound ce (by omega)
  obtain ⟨c₂, left_kernel_of_one_minus_eps⟩ := h_in_restrict_support ce (by omega)
  obtain ⟨c₃, h_aeval_eq_2⟩ := index_membership ce (by omega)
  obtain ⟨c₄, hN⟩ := noetherian_factorization ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + 20, fun c hc => ?_⟩
  intro Θ B x w sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hS hn matrix_reduction nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hm intro_hypothesis_6 hg hK hN1 hN2 hz hq hη
    hD h_nonneg_product_15 hε0 epsilon_minus_one_mem h_o_nonneg h_eq_image hδ extension_defect threshold_bound_indexing_construction s h_threshold_bound_9
  haveI : Nonempty (σ₁ ⊕ σ₀) := ⟨Sum.inl (Classical.arbitrary σ₁)⟩
  have hh : 0 < h := lt_of_lt_of_le (by have := sc.sc_T_lower_bound; positivity) hS.t_pow_le_h
  have h_cc_nonzero : 0 < η := matrix_reduction.coeff_at_shifted_index
  have eta_bound : η ≤ 1 / 50 := matrix_reduction.eta_le_s_neg_three.trans (by norm_num)
  have hβ : (geometric_grid_existence.geometric_grid_config hh h_cc_nonzero eta_bound 0 (log_threshold_exponent η)).β = h := by simp [geometric_grid_existence.geometric_grid_config]
  have hP : ∀ α, (grid_function_type.exists_J_prime_halved (g α)).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) := fun α =>
    extension_existence_and_fiber_construction.support_finite_window h_cc_nonzero (hg α) (fun k hk => intro_hypothesis_6 α k hk)
  have scaled_N_def : iterative_zeta_approximation_assembly.main_hypothesis_bundle_iterative_zeta_approximation_assembly ce c Θ B x sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
      (fun α => grid_function_type.exists_J_prime_halved (g α)) (fun _ => side) U :=
    ⟨hS, hn, matrix_reduction, inferInstance, by linarith [matrix_reduction.names, matrix_reduction.ge], hN1, hN2, by exact_mod_cast hm, hP,
      fun _ => le_rfl, fun _ => hq, hz, hη, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, extension_defect⟩
  obtain ⟨h_omega_tends_zero, h_card_bound_14, ⟨Ω, h_main_4⟩, h_remainder_11⟩ := hR c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀)
    (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => grid_function_type.exists_J_prime_halved (g α)) (fun _ => side) U hh h_cc_nonzero eta_bound scaled_N_def
  obtain ⟨j_squared_eq_neg_one, hM1, hM2, hM3, h_growth_conditions, h_log_inverse_eq, h5, h_34, h_unit_submodule_prod⟩ := left_kernel_of_one_minus_eps c (by omega) Θ B x w sc h η n m
    (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => grid_function_type.exists_J_prime_halved (g α)) (fun _ => side) U scaled_N_def
  obtain ⟨⟨h_iteration_bounds, h_triple_component_3, degree_triple_data, aux_component, h_triple, h_cubic_bound⟩, ⟨h_poincare, symmetric_matrix_found, h_triple_bound_3, obtain_cubic_bounds, h_obtain, h_tuple_component, product_bound_cubic, last_tuple_component⟩, degree_triple, square_cubic_bound, triple_product_cubic_bound, product_bound_cubic_analytic_iteration_bounds, main_hypotheses_chain_one, h_cubic_analytic_bound, product_bound_cubic_2,
    h_bound_2, h_analytic_bound, h_pow_ne_zero_8, h_cubic_bound_16⟩ := hN c (by omega) Θ B x sc h η n m σ₁ σ₀ g side N D o ε U δ hS hn matrix_reduction nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hm intro_hypothesis_6 hg
    hK hN1 hN2 hz hq hη hD h_nonneg_product_15 hε0 epsilon_minus_one_mem h_o_nonneg h_eq_image hδ extension_defect threshold_bound_indexing_construction
  obtain ⟨y, hyR, h_approx_growth, hyA⟩ := h_aeval_eq_2 c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
    (fun α => grid_function_type.exists_J_prime_halved (g α)) U scaled_N_def hD h_cubic_bound (by positivity) le_rfl h_iteration_bounds h_triple_component_3 degree_triple_data aux_component h_triple threshold_bound_indexing_construction s h_threshold_bound_9
  let J : ∀ α : σ₁ ⊕ σ₀, w.field_sieve_data sc (2 ^ side) ((grid_function_type.exists_J_prime_halved (g α)).iterative_join h η) := fun α => (j_squared_eq_neg_one α).some
  let graded_module_and_diophantine_approximation : σ₁ ⊕ σ₀ → ℕ := fun _ => 2 ^ (side + 2 * sc.n)
  have h_m_ge_one : ∀ α, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α : ℕ) : ℝ) *
      ((geometric_grid_existence.geometric_grid_config hh h_cc_nonzero eta_bound 0 (log_threshold_exponent η)).β * sc.T) ^ c₀ ≤ graded_module_and_diophantine_approximation α := by
    intro α
    rw [hβ]
    exact hM1 α
  have h_graded_approx : ∀ α (Q : ℕ) [NeZero Q], graded_module_and_diophantine_approximation α ≤ Q → Q ≤ graded_module_and_diophantine_approximation α * (fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α →
      Nonempty (w.field_sieve_data sc Q ((grid_function_type.exists_J_prime_halved (g α)).iterative_join h η)) := fun α Q _ h1 h2 => hM3 α Q h1 h2
  let q' : σ₀ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have h_radius : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have hypothesis_6 : ∀ i, (q' i : ℝ) * ((geometric_grid_existence.geometric_grid_config hh h_cc_nonzero eta_bound 0 (log_threshold_exponent η)).β * sc.T) ^ (2 * c₀) ≤
      (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr i) : ℕ) : ℝ) := by
    intro i
    rw [hβ]
    push_cast [q']
    exact h_34 (Sum.inr i)
  let ζ' : ∀ i, structure_with_cell_distance_bound w sc (q' i) ((grid_function_type.exists_J_prime_halved (g (Sum.inr i))).iterative_join h η) := fun i =>
    (h_unit_submodule_prod (Sum.inr i)).choose
  have hζ' : ∀ i (X : product_finite_type → ZMod (q' i)), uniform_random_variable X →
      |norm_from_origin ((ζ' i).Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n ((grid_function_type.exists_J_prime_halved (g (Sum.inr i))).iterative_join h η)
        ((grid_function_type.exists_J_prime_halved (g (Sum.inr i))).iterative_join h η)| ≤ 1 / sc.T :=
    fun i X hX => (h_unit_submodule_prod (Sum.inr i)).choose_spec.sq_norm_eq_integral_sq X hX
  have hy₀ : ∀ X : product_finite_type → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod ((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) k.1), uniform_random_variable X →
      w.approximation_sequence (y.Y X) (Θ ^ 5 * Real.sqrt N) (N * D + h)
          (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧
        dist (y.Y X) (w.build_mf_from_j_x N J fun k ω => X ω k) ≤
          (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5 + zmod_equidistribution_main.sieve_decay_power sc 6) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) :=
    fun X hX => ⟨hyR X hX, h_approx_growth J X hX⟩
  have hI : isometry_on_units w.A := fun ℓ x x' hx hx' => pl_preserves_distance w.exact ℓ hx hx'
  obtain ⟨ceiling_of_N, h_n_inl, y', -, hnr, monic_root_height_bound, -, hkp, -⟩ := coproduct_pair_prop w hI sc (geometric_grid_existence.geometric_grid_config hh h_cc_nonzero eta_bound 0 (log_threshold_exponent η))
    (2 * Θ) (side * Real.log 2) h_card_bound_14 σ₁ σ₀ N (fun α => (grid_function_type.exists_J_prime_halved (g α)).iterative_join h η) (fun _ => 2 ^ side) Ω
    h_main_4 J graded_module_and_diophantine_approximation h_m_ge_one hM2 h_graded_approx q' h_radius hypothesis_6 ζ' hζ' y _ _ _ (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5 + zmod_equidistribution_main.sieve_decay_power sc 6) hy₀ h_poincare symmetric_matrix_found h_triple_bound_3
    (by rw [hβ]; exact obtain_cubic_bounds) h_obtain h_tuple_component product_bound_cubic last_tuple_component ((h * sc.T) ^ 2) sc.T (1 / sc.T) h_remainder_11 degree_triple (by rw [hβ]; exact square_cubic_bound)
    (by rw [hβ]; exact triple_product_cubic_bound)
  have h_nu_eval : (20 : ℝ) ≤ ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 20 ≤ c₁ + c₂ + c₃ + c₄ + 20)
  have hUle : U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T ≤
      U - 20 * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right h_nu_eval h_cubic_bound_16
    linarith
  have valuation_subring_condition : zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α : σ₁ × Fin N => (grid_function_type.exists_J_prime_halved (g (Sum.inl α.1))).iterative_join h η) y'
      (3 * sc.n * Real.log sc.Y) (U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T)
      (C * δ + zmod_equidistribution_main.sieve_decay_power sc 9) := by
    intro Q _ hQ hQl J'
    have prod_monic : ∀ j : σ₀, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr j) : ℕ) : ℝ) * sc.T ^ 10 ≤
        (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) := fun j => (h_growth_conditions (Sum.inr j)).1
    have h_log_ineq_7 : ∀ j : σ₀, 3 * sc.n * Real.log sc.Y ≤ Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ∧
        Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T :=
      fun j => ⟨(h_growth_conditions (Sum.inr j)).2.1, h_analytic_bound⟩
    let J₀ : ∀ j : σ₀, w.field_sieve_data sc ((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j)
        ((grid_function_type.exists_J_prime_halved (g (Sum.inr j))).iterative_join h η) := fun j =>
      (hM3 (Sum.inr j) (2 ^ (side + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some
    have log_q_bounds : ∀ k, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U - 20 * Real.log sc.T :=
      fun k => ⟨(hQl k).1, (hQl k).2.trans hUle⟩
    have hk := iterative_zeta_approximation_assembly.lifting_approximation_sum_type (q := fun _ : σ₁ ⊕ σ₀ => 2 ^ side)
      (p := fun α => (grid_function_type.exists_J_prime_halved (g α)).iterative_join h η) y hyA prod_monic h_log_ineq_7 J₀ hQ log_q_bounds J'
    exact le_monotone_in_delta (hkp _ _ hk) h_bound_2
  let h_approx_struct : ∀ k : σ₁ × Fin N, structure_with_cell_distance_bound w sc (2 ^ side) ((grid_function_type.exists_J_prime_halved (g (Sum.inl k.1))).iterative_join h η) := fun k =>
    (zmod_equidistribution_main.exists_zeta_with_given_properties h_omega_tends_zero (h_log_inverse_eq (Sum.inl k.1)) (J (Sum.inl k.1))).choose
  have h_zeta_in_k : ∀ k, (h_approx_struct k).toapproximation_data_field_sieve_construction = (J (Sum.inl k.1)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction ∧ zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (h_approx_struct k) := fun k =>
    (zmod_equidistribution_main.exists_zeta_with_given_properties h_omega_tends_zero (h_log_inverse_eq (Sum.inl k.1)) (J (Sum.inl k.1))).choose_spec
  have hpi : (approximation_data_field_sieve_construction.iInf_mem_x fun k : σ₁ × Fin N => (h_approx_struct k).toapproximation_data_field_sieve_construction) =
      approximation_data_field_sieve_construction.iInf_mem_x fun k : σ₁ × Fin N => (J (Sum.inl k.1)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
    congr 1
    funext k
    exact (h_zeta_in_k k).1
  refine ⟨⟨⟨h_approx_struct, fun k => (h_zeta_in_k k).2, y', predicate_monotone_upper_predicate_height_bounds monic_root_height_bound main_hypotheses_chain_one (by rw [hβ]; exact product_bound_cubic_analytic_iteration_bounds) h_cubic_analytic_bound, ?_⟩, valuation_subring_condition⟩⟩
  intro X hX
  rw [hpi]
  exact (hnr X hX).trans product_bound_cubic_2

end spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core
