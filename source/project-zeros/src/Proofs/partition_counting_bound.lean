module
public import Proofs.sieve_reindex_partition
public import Proofs.fiber_split_bijection
public import Proofs.tower_function_bounds
public import Proofs.multicomplex_approximation
public import Proofs.box_packing_bound
public import Proofs.modular_decay_bound
public import Proofs.additive_sieve_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.partition_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.product_sum_tower_bounds

theorem main_counting_bound_partition_equidistribution (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, matrix_word_data.good_point_condition_predicate_height_bounds ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
      inner_product_form ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
                          (fun o => zmod_shift_add (B' o) (Z o))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
        ∑ π, inner_product_form ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v =>
              lift_zmod_to_box unit_empty_equiv_fin_two (fun i => (J (index_pair_from_pi e π i)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
              (fun o => zmod_shift_add (fun i => B' o (index_pair_from_pi e π i)) (fun i => Z o (index_pair_from_pi e π i))))
            (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o i => B' o (index_pair_from_pi e π i)) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ' := by
  classical
  obtain ⟨cf, hcf⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.modular_decay_bound hS (c₁ + 2)
  refine ⟨max cf (c₁ + 10), ?_⟩
  intro c hc w sc g parameter_constraints_main hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi h_bound_70 J k ν hν k_at_least_three h_length_bound_2
    diff_helper σ' hσ' h_aux_9 h_card_bound_25 hΛ R hR1 valuation_compat s existence_special_eigenvector hs B' Z h_omega_bound_2
  have h_cf_le_c : cf ≤ c := le_trans (le_max_left _ _) hc
  have h_c1_plus_10_le_c : c₁ + 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  set J' : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α)) := fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with hJ'
  set X : product_finite_type → Box Q := fun o => zmod_shift_add (B' o) (Z o) with h_ratio_quantity_eq
  have hX : uniform_random_variable X := matrix_word_data.composition_preserves_property_predicate_height_bounds box_pair_to_product_map (shifted_pair B' Z) h_omega_bound_2
  set is_bounded_element_bounded_integer_matrix_constructions := fun o => split e Q (X o) with split_def_eq
  have hXs : uniform_random_variable is_bounded_element_bounded_integer_matrix_constructions := split_preserves_property e Q hX
  obtain ⟨h_preservation_pair, h_indep_pi_family_4⟩ := (indep_pi_iff (E := fun x o => is_bounded_element_bounded_integer_matrix_constructions o x)).mp hXs

  set t : ℝ≥0 := σ' with t_def
  have ht : 0 < t := lt_of_lt_of_le one_pos hσ'
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hσ'
  have h_card_le_injective : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card h_pl_type := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hn : Fintype.card (Pl ⊕ h_pl_type) = Fintype.card Pl + Fintype.card h_pl_type := Fintype.card_sum
  have h_le_submodule : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hC.card_le
  have h_sc_lower_bound : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_sigma_bound_2 : (Fintype.card (Pl ⊕ h_pl_type) : ℝ) ≤ Fintype.card σ := by
    rw [hn, h_card_le_injective]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  have norm_eq_self_2 : (Fintype.card (Pl ⊕ h_pl_type) : ℝ) ≤ sc.T := le_trans h_sigma_bound_2 (le_trans h_le_submodule h_sc_lower_bound)
  set R' := R / Fintype.card (Pl ⊕ h_pl_type) with r'_def_2
  have h_matrix_eq : Fintype.card (Pl ⊕ h_pl_type) * R' ≤ R := Nat.mul_div_le R _
  have h_convergence : R' ≤ R := Nat.div_le_self R _
  have opaque_X_property_from_group_data : ∀ v x, matrix_word_data.approximable_by_ball (linear_combination_val_components e J' (ν v) x) (R' / t) (2 * sc.e) := by
    intro v x
    have hn1 : 1 ≤ Fintype.card (Pl ⊕ h_pl_type) := Fintype.card_pos_iff.mpr ⟨x⟩
    exact lift_bound_product_sum_tower_bounds e J (ν v) x ht (ratio_lower_bound hT sc.t_upper_bound height_eq_one_when_in_ring hn1 norm_eq_self_2 hR1)
  have transition_matrix_existence : 0 < k := by omega
  have hpi := matrix_word_data.approximation_bound_composite hν existence_special_eigenvector transition_matrix_existence ht h_matrix_eq (fun v => linear_combination_val_components e J' (ν v)) opaque_X_property_from_group_data is_bounded_element_bounded_integer_matrix_constructions hXs
  set cc : Pl ⊕ h_pl_type → w.A.M.F := fun x =>
    (matrix_word_data.to_multilinear_map hν (s, 1) t R' fun v => linear_combination_val_components e J' (ν v) x).Y fun o => is_bounded_element_bounded_integer_matrix_constructions o x with hcc
  set shifted_val_difference : Pl ⊕ h_pl_type → w.A.M.F := Sum.elim
      (fun π => (matrix_word_data.to_multilinear_map hν (s, 1) t R fun v => linear_combination_val_components e J' (ν v) (Sum.inl π)).Y fun o => is_bounded_element_bounded_integer_matrix_constructions o (Sum.inl π))
      (fun i => (J' (e (Sum.inr i))).Y fun o => is_bounded_element_bounded_integer_matrix_constructions o (Sum.inr i)) with iterated_deriv_eq
  have hcd : ∀ x, dist (cc x) (shifted_val_difference x) ≤
      Sum.elim (fun _ => 4 * (2 * sc.e) + 4 / (t : ℝ)) (fun _ => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := by
    rintro (π | i)
    · exact matrix_word_data.approximation_bound_monotone_predicate_height_bounds hν existence_special_eigenvector transition_matrix_existence ht h_convergence (fun v => linear_combination_val_components e J' (ν v) (Sum.inl π))
        (fun v => opaque_X_property_from_group_data v _) _ (h_preservation_pair (Sum.inl π))
    · exact matrix_word_data.approximation_bound_single hν existence_special_eigenvector transition_matrix_existence ht (J' (e (Sum.inr i))) (opaque_X_property_from_group_data ⟨0, transition_matrix_existence⟩ (Sum.inr i)) _
        (h_preservation_pair (Sum.inr i))
  have tsum_const_eq : ∀ x, stabilizer_of_coloring (fun o => is_bounded_element_bounded_integer_matrix_constructions o x) (cc x) ∧ (cc x).step_mean = 0 := fun x =>
    ⟨(matrix_word_data.to_multilinear_map hν (s, 1) t R' fun v => linear_combination_val_components e J' (ν v) x).fix _ (h_preservation_pair x),
      (matrix_word_data.to_multilinear_map hν (s, 1) t R' fun v => linear_combination_val_components e J' (ν v) x).mean _ (h_preservation_pair x)⟩
  have h_stabilizer_fixed_pt_9 : ∀ x, stabilizer_of_coloring (fun o => is_bounded_element_bounded_integer_matrix_constructions o x) (shifted_val_difference x) ∧ (shifted_val_difference x).step_mean = 0 := by
    rintro (π | i)
    · exact ⟨(matrix_word_data.to_multilinear_map hν (s, 1) t R fun v => linear_combination_val_components e J' (ν v) (Sum.inl π)).fix _ (h_preservation_pair _),
        (matrix_word_data.to_multilinear_map hν (s, 1) t R fun v => linear_combination_val_components e J' (ν v) (Sum.inl π)).mean _ (h_preservation_pair _)⟩
    · exact ⟨(J' (e (Sum.inr i))).fix _ (h_preservation_pair (Sum.inr i)), (J' (e (Sum.inr i))).mean _ (h_preservation_pair (Sum.inr i))⟩
  have height_product_bound_height_invariance_and_dependence := finset_sum_distance_triangle_inequality h_indep_pi_family_4 tsum_const_eq h_stabilizer_fixed_pt_9
  have analyticity_hyp := tower_function_product_decomposition e B' Z h_omega_bound_2 shifted_val_difference h_stabilizer_fixed_pt_9
  have hβ : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx
    have h2 : sc.T ^ c ≤ g.β := parameter_constraints_main.2.2.2.1
    nlinarith
  have h_pow_le_g_3 : (g.β * sc.T) ^ cf ≤ sc.G := le_trans (pow_le_pow_right₀ hβ h_cf_le_c) hG
  have h_prop_6 : ∀ i : h_pl_type, inner_product_form (shifted_val_difference (Sum.inr i)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => split e Q (B' o) (Sum.inr i)) ≤
      (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    have h_lift_preserves_pair : uniform_random_variable (shifted_pair (fun o => B' o (e (Sum.inr i))) (fun o => Z o (e (Sum.inr i)))) := by
      let f : Box Q × Box N →+ ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e (Sum.inr i))).prodMap
          (Pi.evalAddMonoidHom (fun β => ZMod (N β)) (e (Sum.inr i)))
      have hf : uniform_fiber_cardinality f := surjective_add_hom_is_measurable f (by
        rintro ⟨y₁, y₂⟩
        exact ⟨(Function.update 0 (e (Sum.inr i)) y₁, Function.update 0 (e (Sum.inr i)) y₂), by simp [f]⟩)
      exact matrix_word_data.composition_preserves_property_predicate_height_bounds hf _ h_omega_bound_2
    have hN' : (q₀ : ℝ) ^ m * sc.T ^ cf ≤ N (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx h_cf_le_c) (by positivity)) (hC.n_at_least_eight _)
    have hQ' : (N (e (Sum.inr i)) : ℝ) * sc.T ^ 10 ≤ Q (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by omega)) (by positivity)) (hC.q_lower_bound _)
    have nonvanishing_log_representation : Real.log (Q (e (Sum.inr i))) ≤ sc.T / 2 := by linarith [hC.log_q_bound_4 (e (Sum.inr i))]
    have key := hcf w sc g (additive_combinatorics_sieve.main_hypothesis_bundle_main_sieve_estimate.mono h_cf_le_c parameter_constraints_main) h_pow_le_g_3 q₀ hC.prime hC.prime_norm_leq_threshold l L hC.weight_formula_mid_range hC.exp_ceil_log_over_eta_bound
      (st (e (Sum.inr i))) m hC.depth (hC.iterative_join _) (hC.le_one _) (hC.tiles _) (hC.supp _) (N (e (Sum.inr i))) hN'
      (Q (e (Sum.inr i))) hQ' nonvanishing_log_representation (J (e (Sum.inr i))) _ _ h_lift_preserves_pair
    have h_approx_cond_14 : shift_label (fun o => B' o (e (Sum.inr i))) (lift_vec_to_O fun o => Z o (e (Sum.inr i))) = fun o => is_bounded_element_bounded_integer_matrix_constructions o (Sum.inr i) := by
      funext o
      simp [shift_label, lift_vec_to_O, is_bounded_element_bounded_integer_matrix_constructions, X, split, zmod_shift_add]
    rw [h_approx_cond_14] at key
    exact key

  have hB' : uniform_random_variable B' := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_omega_bound_2).1
  have log_lead_exists := tower_function_volume_formula (w := w) B' hB'
  have hLHS := lift_y_compatible_injective e hν (s, 1) t R J' X hX
  have hdist : dist ((matrix_word_data.to_multilinear_map hν (s, 1) t R fun v => approximation_data_field_sieve_construction.iInf_mem_x (linear_combination_val_components e J' (ν v))).Y is_bounded_element_bounded_integer_matrix_constructions) (span_of_finset_pairwise Finset.univ shifted_val_difference) ≤
      (2 * (2 * sc.e) + 22 / (t : ℝ)) * Fintype.card (Pl ⊕ h_pl_type) + ∑ x, dist (cc x) (shifted_val_difference x) :=
    le_trans (dist_triangle _ (span_of_finset_pairwise Finset.univ cc) _) (add_le_add hpi height_product_bound_height_invariance_and_dependence)
  have hsum : ∑ x, dist (cc x) (shifted_val_difference x) ≤ Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
      Fintype.card h_pl_type * (2 * (2 * sc.e) + 22 / (t : ℝ)) := by
    calc ∑ x, dist (cc x) (shifted_val_difference x) ≤ ∑ x, Sum.elim (fun _ : Pl => 4 * (2 * sc.e) + 4 / (t : ℝ))
          (fun _ : h_pl_type => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := Finset.sum_le_sum fun x _ => hcd x
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_inner_product_sum_bound : ∑ i : h_pl_type, inner_product_form (shifted_val_difference (Sum.inr i)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => split e Q (B' o) (Sum.inr i)) ≤
      Fintype.card h_pl_type * (sc.T ^ (c₁ + 2))⁻¹ := by
    calc _ ≤ ∑ _i : h_pl_type, (sc.T ^ (c₁ + 2))⁻¹ := Finset.sum_le_sum fun i _ => h_prop_6 i
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hip := cross_inner_product_approx (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    ((matrix_word_data.to_multilinear_map hν (s, 1) t R fun v => approximation_data_field_sieve_construction.iInf_mem_x (linear_combination_val_components e J' (ν v))).Y is_bounded_element_bounded_integer_matrix_constructions) (span_of_finset_pairwise Finset.univ shifted_val_difference)
  rw [log_lead_exists] at hip
  have hS0 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α)))
  have h_kernel_norm_sq : √(∑ α, Real.log (Q α)) ^ 2 ≤ (Fintype.card σ : ℕ) * sc.T := by
    rw [Real.sq_sqrt hS0]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_q_bound_4 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by nlinarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have h_bound_127 : 2 * sc.e ≤ 2 * (sc.T ^ c)⁻¹ := by linarith [parameter_constraints_main.1.1]
  have he0 : 0 ≤ 2 * sc.e := by linarith [sc.chain_edge_lengths_positive]
  have h_sum_bound_3 := bound_N_times_T_inv (p := Fintype.card Pl) (i := Fintype.card h_pl_type) hT height_eq_one_when_in_ring he0 h_bound_127 h_c1_plus_10_le_c h_card_le_injective h_le_submodule
    (Real.sqrt_nonneg _) h_kernel_norm_sq
  have h_sqrt_pos_3 := Real.sqrt_nonneg (∑ α, Real.log (Q α))
  have h_card_sum_eq : (Fintype.card (Pl ⊕ h_pl_type) : ℝ) = Fintype.card Pl + Fintype.card h_pl_type := by
    rw [hn]; push_cast; ring
  rw [h_card_sum_eq] at hdist
  have ipf_eq : inner_product_form (span_of_finset_pairwise Finset.univ shifted_val_difference) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') =
      ∑ π, inner_product_form ((matrix_word_data.to_multilinear_map hν (s, 1) t R fun v =>
                              lift_zmod_to_box unit_empty_equiv_fin_two (fun i => (J (index_pair_from_pi e π i)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
                              (fun o => zmod_shift_add (fun i => B' o (index_pair_from_pi e π i)) (fun i => Z o (index_pair_from_pi e π i))))
            (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o i => B' o (index_pair_from_pi e π i)) +
        ∑ i : h_pl_type, inner_product_form (shifted_val_difference (Sum.inr i)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => split e Q (B' o) (Sum.inr i)) := by
    rw [analyticity_hyp, Fintype.sum_sum_type]
    rfl
  rw [hLHS, inner_symm_normed_cone_structure]
  rw [inner_symm_normed_cone_structure] at ipf_eq
  have h_const_coeff_one : 0 ≤ dist ((matrix_word_data.to_multilinear_map hν (s, 1) t R fun v => approximation_data_field_sieve_construction.iInf_mem_x (linear_combination_val_components e J' (ν v))).Y is_bounded_element_bounded_integer_matrix_constructions) (span_of_finset_pairwise Finset.univ shifted_val_difference) :=
    dist_nonneg
  have hmul : √(∑ α, Real.log (Q α)) * dist ((matrix_word_data.to_multilinear_map hν (s, 1) t R fun v => approximation_data_field_sieve_construction.iInf_mem_x (linear_combination_val_components e J' (ν v))).Y is_bounded_element_bounded_integer_matrix_constructions)
      (span_of_finset_pairwise Finset.univ shifted_val_difference) ≤ √(∑ α, Real.log (Q α)) * ((2 * (2 * sc.e) + 22 / (t : ℝ)) *
        (Fintype.card Pl + Fintype.card h_pl_type) + (Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
          Fintype.card h_pl_type * (2 * (2 * sc.e) + 22 / (t : ℝ)))) :=
    mul_le_mul_of_nonneg_left (by linarith) h_sqrt_pos_3
  have hab := le_abs_self (inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    ((matrix_word_data.to_multilinear_map hν (s, 1) t R fun v => approximation_data_field_sieve_construction.iInf_mem_x (linear_combination_val_components e J' (ν v))).Y is_bounded_element_bounded_integer_matrix_constructions) -
      inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') (span_of_finset_pairwise Finset.univ shifted_val_difference))
  linarith

end spectral_character_approximation.global_zeta_properties.partition_equidistribution
