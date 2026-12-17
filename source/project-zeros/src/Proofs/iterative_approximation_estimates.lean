module

public import Proofs.lattice_encoding_bounds
public import Proofs.coefficient_lattice_bounds
public import Proofs.weight_profile_sieve
public import Proofs.upper_bound_rat_estimate
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.approximation_transfer
public import Proofs.zmod_equidistribution_projection
public import Proofs.independent_product_pairing
public import Proofs.sieved_vector_bounds
public import Proofs.existence_threshold_nonempty

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.iterative_approximation_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter

private theorem linear_inequality_bound_iterative_approximation_estimates {n box_nat h_lattice_le_t lam_eq log_card_bound c cS : ℝ} (hn : 2 ≤ n) (hT : 0 ≤ h_lattice_le_t) (imag_lower_bound : 0 ≤ cS) (hc : 3 * cS ≤ c)
    (pow_le_house_pow : c * h_lattice_le_t ≤ lam_eq) (h_val_integrality : lam_eq ≤ log_card_bound) (hlo : 3 * n * box_nat ≤ log_card_bound) : (n + 2) * box_nat + cS * h_lattice_le_t ≤ log_card_bound := by
  have h1 : 3 * cS * h_lattice_le_t ≤ c * h_lattice_le_t := mul_le_mul_of_nonneg_right hc hT
  have h2 : 0 ≤ cS * h_lattice_le_t := mul_nonneg imag_lower_bound hT
  rcases le_or_gt 0 box_nat with hY | hY
  · have h3 : (n + 2) * box_nat ≤ 2 * n * box_nat := by nlinarith
    nlinarith
  · have h3 : (n + 2) * box_nat ≤ 0 := by nlinarith
    nlinarith

private theorem base_log_bound_implies_property {η : ℝ} (hη : 0 < η) {m i kl uniform_zero_bound : ℕ} (hm : 1 ≤ m) (h_coeff_integrality : uniform_zero_bound = ⌈Real.log 2 / η⌉₊) :
    (masked_matrix_lattice_encoding_matrix_bounds η m i).valid_encoding_structure_conditional_midpoint_protocol m (-(kl : ℤ)) uniform_zero_bound := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · intro j j' hjj'
    simp only [masked_matrix_lattice_encoding_matrix_bounds]
    split_ifs
    · simp only [sieve_construction_estimates.linear_decay_profile]
      apply Real.toNNReal_le_toNNReal
      have : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have : ((i : ℝ) + j) / m ≤ ((i : ℝ) + j') / m := by gcongr
      linarith
    · exact le_rfl
  · simp only [masked_matrix_lattice_encoding_matrix_bounds]
    split_ifs
    · simp only [sieve_construction_estimates.linear_decay_profile]
      apply Real.toNNReal_le_one.mpr
      have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · simp only [masked_matrix_lattice_encoding_matrix_bounds]
    split_ifs
    · simp only [sieve_construction_estimates.linear_decay_profile]
      apply Real.toNNReal_eq_zero.mpr
      have : (m : ℝ) ≤ (i : ℝ) + j := by
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      have : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by rw [le_div_iff₀ hm0]; linarith
      linarith
    · rfl
  · have hb : sieve_construction_estimates.exp_in_range_condition η k := by
      by_contra hk
      exact kernel_nonzero_2 (by simp [masked_matrix_lattice_encoding_matrix_bounds, hk])
    obtain ⟨h1, h2⟩ := hb
    have transition_matrix_existence : (0 : ℤ) ≤ k := by
      by_contra hk
      have from_membership : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have : Real.exp (k * η) < 1 := by
        have h0 : Real.exp (k * η) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
        rwa [Real.exp_zero] at h0
      linarith
    refine ⟨le_trans (by simp) transition_matrix_existence, ?_⟩
    have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact h2
    have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have reduction_coordinate_height_dichotomy : Real.log 2 / η ≤ (uniform_zero_bound : ℝ) := by rw [h_coeff_integrality]; exact Nat.le_ceil _
    have h7 : (k : ℝ) < (uniform_zero_bound : ℝ) := by linarith
    exact_mod_cast h7


theorem main_inductive_step_iterative_approximation_estimates (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : is_norm_on_R2 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      shift_invariance_bounds y R' D o → valuation_ordering_property y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc W ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η), (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) →
        Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) e₁) →
      lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η) (injective_reindex 1 (fun _ : is_norm_on_R2 κ m => q) y)
        (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + sieve_decay_power sc 2) := by
  obtain ⟨h_sieve_result_5, hS⟩ := large_sieve_decoupling.existence_threshold_nonempty.main_existence_theorem_existence_threshold_nonempty hH
  refine ⟨h_sieve_result_5, fun ce hce => ?_⟩
  obtain ⟨cS, cs_property, hsup⟩ := hS ce hce
  refine ⟨1, max (max cs_property (3 * cS)) 3000, fun C c hC hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hSt W q q₁ _ _ _ h_size_component_2 hqW h_q1_le_q_3 _ y R' D o U δ e₁ Λ e _ _ _ _ _ _ _ _ _ _
    extension_defect threshold_bound_indexing_construction _ _ h_valuation_iff _
  have a_sup_morphism_eq_top := hsup C c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) B x w sc h η ε Θ m κ kl uniform_zero_bound
    N R hSt
  clear hsup hS
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have imag_lower_bound : 3 * cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hSt.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_theta_ge_100
  have house_pow_le_pow_house : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound hc3) hSt.theta_c_le_t
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_defect_lower_bound) house_pow_le_pow_house
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ (1 / 1000 : ℝ) with hs
  have h_unit_valuation : Θ ^ 3 ≤ s := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [hs, show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 valuation_subring_integral.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact house_pow_le_pow_house
  have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ h_defect_lower_bound) h_unit_valuation
  have h_mul_le_26 : s ≤ sc.T / 4 := by
    have hTs : sc.T = s ^ 1000 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
      norm_num
    have h4 : (4 : ℝ) ≤ s :=
      le_trans (le_trans (by linarith : (4 : ℝ) ≤ Θ) (le_self_pow₀ h_defect_lower_bound (by norm_num))) h_unit_valuation
    have : s * 4 ≤ s ^ 1000 := by
      calc s * 4 ≤ s * s ^ 999 := mul_le_mul_of_nonneg_left (le_trans h4 (le_self_pow₀ hs1 (by norm_num)))
            (by linarith)
        _ = s ^ 1000 := by ring
    rw [hTs]
    linarith
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) hSt.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_log_abs_norm : Real.log sc.T ≤ Θ := by
    exact le_trans (Real.log_le_log valuation_subring_integral (le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2)) hSt.log_scale_bound
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have theta_cubed_bound : 620 * Θ ≤ Θ ^ 3 := by
    have h2 : (620 : ℝ) ≤ Θ ^ 2 := by nlinarith
    calc 620 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = Θ ^ 3 := by ring
  have hσ : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ s := by
    have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by
      simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have hκ : (κ : ℝ) ≤ Θ := hSt.kappa_le_theta_2
    have hm : (m : ℝ) + 1 ≤ 2 * Θ := by have := hSt.m_le_theta; linarith
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ hm (by positivity) (by linarith)
    have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 := by
      calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
        _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = Θ ^ 3 := by ring
    linarith
  have hUT : U + 30 * Real.log sc.T ≤ s := by linarith
  have tail_in_u : Real.log N + 30 * Real.log sc.T ≤ U := by
    have := hSt.lattice_norm_exp_bound
    linarith
  have cumulative_implication : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h_rat_between : (q : ℝ) * sc.T ^ 4 ≤ N := by
    have h1 : (q : ℝ) * sc.T ^ 4 ≤ q * sc.T ^ 10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) zero_character_bounded_denominator
    have h2 : (W : ℝ) ≤ W * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne
    linarith
  have h_n_ne_zero : sc.T ^ c ≤ (N : ℝ) := by
    have hε : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hSt.ε_pos]
      have : (1 : ℝ) ≤ C := by exact_mod_cast hC
      have := hSt.epsilon_upper_bound_one_over_hundred
      linarith
    have h_kappa_ge_one : (1 : ℝ) ≤ κ := by
      have : 1 ≤ κ := by
        rw [hSt.kappa_threshold]
        apply Nat.one_le_iff_ne_zero.mpr
        intro h0
        rw [Nat.ceil_eq_zero] at h0
        have : (0 : ℝ) < ε⁻¹ ^ 2 := by have := hSt.ε_pos; positivity
        linarith
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hSt.m_pos
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ hε
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_kappa_ge_one hm1)
    have h3 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le h1 h2
    have h4 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    calc sc.T ^ c = 1 * sc.T ^ c := (one_mul _).symm
      _ ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := mul_le_mul_of_nonneg_right h3 h4
      _ ≤ N := hSt.n_at_least_eight
  have log_bound_26 : (c : ℝ) * Real.log sc.T ≤ Real.log N := by
    have valuation_bound_submodule_2 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h_n_ne_zero
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_n_ne_zero
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.h_dim_ge_two
  refine zmod_equidistribution_main.approximation_reduction_step hSt.main_hypothesis_implies_conclusion_main_hypothesis_bundle hσ hUT (fun _ => h_rat_between) (fun _ => tail_in_u) y ?_ h_valuation_iff
  intro Q _ hQ h_one_le_gr α
  have coeff_eq_one := hQ α
  obtain ⟨hlo, hhi⟩ := h_one_le_gr α
  have h_log_height_nonneg_2 : (0 : ℝ) < Q α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (Q α)))
  have h_val_integrality : (N : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) coeff_eq_one
  have h_log_eq : Real.log N ≤ Real.log (Q α) :=
    Real.log_le_log (lt_of_lt_of_le (by positivity) h_n_ne_zero) h_val_integrality
  have h_inv_in_s : (3 * cS : ℝ) ≤ c := by exact_mod_cast imag_lower_bound
  refine (a_sup_morphism_eq_top (masked_matrix_lattice_encoding_matrix_bounds η m α.2) (base_log_bound_implies_property hSt.hη hSt.m_pos hSt.lattice_param_eq)).1 (Q α) ?_ (by linarith)
  exact linear_inequality_bound_iterative_approximation_estimates hn2 h_log_nonneg_30 (Nat.cast_nonneg _) h_inv_in_s log_bound_26 h_log_eq hlo

end spectral_character_approximation.Base.iterative_approximation_estimates
