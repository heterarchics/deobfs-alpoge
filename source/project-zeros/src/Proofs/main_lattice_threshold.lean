module
public import Proofs.lattice_encoding_bounds
public import Proofs.clipping_lemma
public import Proofs.zmod_equidistribution
public import Proofs.lwe_rounding_error_bound
public import Proofs.free_lattice_independence
public import Proofs.shift_weight_algebra
public import Proofs.partition_projection_invariance
public import Proofs.lattice_encoding_threshold
public import Proofs.root_log_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.lattice_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

theorem main_lattice_theorem (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ algebraic_height_bounds_3 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context)
    (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N], ∀ hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R,
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), bounded_injective_encoding algebraic_height_bounds_3 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (is_norm_on_R2 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc Q ((masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η),
          Le (shift_encoding_mod_q 𝓔 N Q) (approximation_data_field_sieve_construction.smul (m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R)
            (δ * Real.sqrt (Fintype.card (is_norm_on_R2 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * sc.T ^ cs ≤ N →
          ((algebraic_height_bounds_3 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_indicator_sieve_approximation_main_theorems hS.extract_lattice_config kl kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
          Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) e₁) →
      valuation_ordering_property (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) S Λ e → shift_invariance_bounds (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) R' D o →
      zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (scaled_masked_matrix η m α.2).iterative_join h η) (scaled_pushforward_modulus (w := w) 𝓔 N (base_height_threshold h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + zmod_equidistribution_main.sieve_decay_power sc 9) := by
  classical
  refine ⟨0, fun ce _ algebraic_height_bounds_3 cs => ?_⟩
  obtain ⟨pi_form_sum, hE⟩ := masked_matrix_log_threshold.existence_of_threshold_for_nonempty hH ce
  refine ⟨1, max pi_form_sum 20000, ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS 𝓔 h_intro_59 U δ e₁ S Λ e R' D o h_card_bijection extension_defect threshold_bound_indexing_construction hS1 hS2 h_norm_nonzero one_le_lambda hD0 hD1
    hR1 valuation_compat hδ he₁ he ho h_last_component_15 h_main_bound_9 h_arg_4 hypothesis_arg
  set c : ℕ := max pi_form_sum 20000 with h_c_def_4
  have h_ce_upper : pi_form_sum ≤ c := le_max_left _ _
  have hc : 20000 ≤ c := le_max_right _ _
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have house_pow_le_pow_house : Θ ^ c ≤ sc.T := hS.theta_c_le_t
  have hTi : zmod_equidistribution_main.sieve_condition sc := hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have implies_chain_step : (3 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hTi.1)
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) implies_chain_step
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_log_abs_norm : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le valuation_subring_integral]
    have := Real.exp_one_lt_d9
    linarith
  have eigenvector_witness : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => le_trans (pow_le_pow_right₀ h_defect_lower_bound hk) house_pow_le_pow_house
  have h_recursion_snd : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := root_and_log_bounds.root_inequality_from_power (a := Θ ^ 3) (T := sc.T) 1000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact eigenvector_witness _ (by omega))
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have h_z_le_10 : Θ ^ 10 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have := root_and_log_bounds.root_inequality_from_power (a := Θ ^ 10) (T := sc.T) 2000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact eigenvector_witness _ (by omega))
    rwa [show ((2000 : ℕ) : ℝ)⁻¹ = (1 / 2000 : ℝ) by norm_num] at this
  have z_upper_bound_2 : (80000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_theta_ge_100 10)) h_z_le_10
  have hyz : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_cont_diff_log_norm : Real.log sc.T ≤ 2000 * sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Real.log (sc.T ^ (1 / 2000 : ℝ)) = (1 / 2000) * Real.log sc.T := Real.log_rpow valuation_subring_integral _
    have h2 := Real.log_le_sub_one_of_pos (show 0 < sc.T ^ (1 / 2000 : ℝ) by linarith)
    linarith
  have log_height_eq : 40 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hyz, sq]
    have h1 := mul_le_mul_of_nonneg_right z_upper_bound_2 (by linarith : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ))
    linarith
  have hy0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
  have he1 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := Real.rpow_nonneg valuation_subring_integral.le _
  have h_frac_tail_sum : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
    simp only [zmod_equidistribution_main.sieve_decay_power]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_tail_sum_le_2 : 2 * zmod_equidistribution_main.sieve_decay_power sc 6 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    simp only [zmod_equidistribution_main.sieve_decay_power]
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) =
        sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := by
      rw [← Real.rpow_add valuation_subring_integral]
      congr 1
      ring
    have independent_on_Z : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have hp0 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg valuation_subring_integral.le _
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right (le_trans (by linarith : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)) independent_on_Z) hp0
    linarith
  have hε0 : 0 < ε := hS.ε_pos
  have h_kappa_ge_one : 0 < κ := by
    rw [hS.kappa_threshold]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hε0) 2)
  haveI : Nonempty (is_norm_on_R2 κ m) := ⟨(⟨0, h_kappa_ge_one⟩, 0)⟩
  have hσ : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by
      simp only [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    rw [hcard]
    have hk := hS.kappa_le_theta_2
    have hm := hS.m_le_theta
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) h_cast_nonneg_4
    have reduction_coordinate_height_dichotomy : Θ + 1 ≤ Θ * Θ := by linarith [mul_le_mul_of_nonneg_right h_theta_ge_100 h_cast_nonneg_4]
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy h_cast_nonneg_4) (le_of_eq (by ring))
    linarith
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) := by
    rw [Real.one_le_sqrt]
    have : 0 < Fintype.card (is_norm_on_R2 κ m) := Fintype.card_pos
    exact_mod_cast this
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 := hS.n_at_least_eight
    have ha : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) := by
      apply one_le_pow₀
      rw [Nat.cast_one, one_div]
      exact (one_le_inv₀ hε0).2 (by linarith [hS.epsilon_upper_bound_one_over_hundred])
    have hb : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ (1 : ℕ) := by
      rw [pow_one]
      have h3 : (1 : ℝ) ≤ κ := by exact_mod_cast h_kappa_ge_one
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      exact one_le_mul_of_one_le_of_one_le h3 h4
    have norm_inv_two_complex_le_one : (2 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ analytic_approx (by omega))
    have hab : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) :=
      one_le_mul_of_one_le_of_one_le ha hb
    calc (2 : ℝ) ≤ sc.T ^ c := norm_inv_two_complex_le_one
      _ ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) * sc.T ^ c :=
          le_mul_of_one_le_left (pow_nonneg valuation_subring_integral.le c) hab
      _ ≤ N := h1
  have hA1 : (1 : ℝ) ≤ (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 := by
    obtain ⟨e0, he0⟩ := h_intro_59.1
    have hb := h_intro_59.2.2 (⟨e0, he0⟩, fun _ => 1) (⟨0, h_kappa_ge_one⟩, 0)
    have h_n2_applied : 2 ≤ N := by exact_mod_cast hN2
    haveI : Fact (1 < N) := ⟨by omega⟩
    have kernel_nonzero_2 : lifted_eval 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, h_kappa_ge_one⟩, 0) ≠ 0 := by
      show (N : ℤ) * e0 (⟨0, h_kappa_ge_one⟩, 0) + (((1 : ZMod N).val : ℕ) : ℤ) ≠ 0
      rw [ZMod.val_one]
      intro h0
      have hd : (N : ℤ) ∣ 1 := ⟨-(e0 (⟨0, h_kappa_ge_one⟩, 0)), by push_cast at h0; linear_combination h0⟩
      have := Int.eq_one_of_dvd_one (by positivity) hd
      omega
    have h1 : (1 : ℝ) ≤ |((lifted_eval 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, h_kappa_ge_one⟩, 0) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs kernel_nonzero_2
    linarith
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) hS.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_mem_t : sc.T ≤ h * sc.T := le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2
  have h_pow_le_29 : sc.T ^ 4 ≤ (h * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ valuation_subring_integral.le h_mem_t 4) (pow_le_pow_right₀ (by linarith) (by omega))
  have power_nonneg_3 : 0 ≤ (h * sc.T) ^ c := le_trans (by positivity) h_pow_le_29
  have hlo : (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (le_mul_of_one_le_left power_nonneg_3 hA1) h_card_bijection
  have hΓ : Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc1 : (Fintype.card (lifted_state 𝓔 N) : ℝ) = (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (is_norm_on_R2 κ m) := by
      simp [lifted_state, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have h_e_eq_zero : (0 : ℝ) < 𝓔.card := by exact_mod_cast h_intro_59.1.card_pos
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by linarith
    rw [hc1, Real.log_mul h_e_eq_zero.ne' (by positivity), Real.log_pow]
    linarith
  have hU' : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_move_eq_2 : ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.field_sieve_data sc Q ((masked_matrix_lattice_encoding_matrix_bounds η m i).iterative_join h η)) :=
    fun Q _ => hE c h_ce_upper 1 B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS Q
  haveI : Nonempty ↥𝓔 := h_intro_59.1.to_subtype
  obtain ⟨y₀, hy₀⟩ : ∃ y : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod N), y = push (preimage_2 (Equiv.prodComm (is_norm_on_R2 κ m → ZMod N) ↥𝓔)
      (matrix_word_data.equiv_is_valid _) (perturbed_element_construction (5 * m : ℝ≥0) Prod.fst (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R))) := ⟨_, rfl⟩
  have h_threshold_bound_9 : zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η) (approximation_data_field_sieve_construction.smul ((m : ℝ≥0)⁻¹) y₀)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + zmod_equidistribution_main.sieve_decay_power sc 6 + 2 * zmod_equidistribution_main.sieve_decay_power sc 1) := by
    intro Q _ hQq h_one_le_gr J
    obtain ⟨e₀, he₀⟩ : ∃ k : ℕ, k = ⌊U / Real.log 2⌋₊ := ⟨_, rfl⟩
    obtain ⟨Q₀, prod_monic⟩ : ∃ Q' : ℕ, Q' = 2 ^ e₀ := ⟨_, rfl⟩
    haveI : NeZero Q₀ := ⟨by rw [prod_monic]; exact pow_ne_zero _ two_ne_zero⟩
    have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_log_two_2 : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have h_bound_56 : 0 ≤ U := le_trans (by positivity) extension_defect
    have h_log_bound_158 : Real.log (Q₀ : ℝ) = e₀ * Real.log 2 := by
      rw [prod_monic, Nat.cast_pow, Real.log_pow]
      norm_num
    have log_le_u : Real.log (Q₀ : ℝ) ≤ U := by
      rw [h_log_bound_158]
      have h1 : (e₀ : ℝ) ≤ U / Real.log 2 := by
        rw [he₀]
        exact Nat.floor_le (div_nonneg h_bound_56 linear_le_tower.le)
      calc (e₀ : ℝ) * Real.log 2 ≤ U / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right h1 linear_le_tower.le
        _ = U := div_mul_cancel₀ U linear_le_tower.ne'
    have h_log_bound_135 : U - 1 ≤ Real.log (Q₀ : ℝ) := by
      rw [h_log_bound_158]
      have h1 : U / Real.log 2 < e₀ + 1 := by
        rw [he₀]
        exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ linear_le_tower] at h1
      linarith
    have h_nonneg_qr := h_one_le_gr (⟨0, h_kappa_ge_one⟩, 0)
    have log_lower_bound_4 : 3 * sc.n * Real.log sc.Y ≤ Real.log (Q₀ : ℝ) := by linarith [h_nonneg_qr.1, h_nonneg_qr.2]
    have q0_pos : (0 : ℝ) < Q₀ := by
      rw [prod_monic]
      positivity
    have exp_linear_bound : Real.exp (3 * sc.n * Real.log sc.Y) ≤ Q₀ := root_and_log_bounds.exp_le_nat_from_log_bound q0_pos log_lower_bound_4
    have product_le_q0 : (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * (h * sc.T) ^ c ≤ Q₀ := le_trans h_card_bijection exp_linear_bound
    have h_power_le_q : (h * sc.T) ^ c ≤ Q₀ := le_trans hlo exp_linear_bound
    have log_q_le_threshold : Real.log (Q₀ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have J₀ : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc Q₀ ((masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η) :=
      fun α => Classical.choice (h_move_eq_2 Q₀ h_power_le_q log_lower_bound_4 log_q_le_threshold α.2)
    have H1 := h_last_component_15 Q₀ ⟨e₀, prod_monic⟩ product_le_q0 log_lower_bound_4 log_le_u J₀
    have hex₀ : ∀ (Q' : ℕ) [NeZero Q'], Q₀ ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        ∀ α : is_norm_on_R2 κ m, Nonempty (w.field_sieve_data sc Q' ((masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η)) := by
      intro Q' _ hQQ' h_prime_4 α
      have h1 : (Q₀ : ℝ) ≤ Q' := by exact_mod_cast hQQ'
      exact h_move_eq_2 Q' (le_trans h_power_le_q h1) (le_trans log_lower_bound_4 (Real.log_le_log q0_pos h1)) h_prime_4 α.2
    have ht : ∀ (γ : lifted_state 𝓔 N) (α : is_norm_on_R2 κ m), (|((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)|) * sc.T ^ 4 ≤ Q₀ := by
      intro γ α
      have hb := h_intro_59.2.2 (γ.1, 0) α
      have hr : lifted_eval 𝓔 N (γ.1, 0) α = (N : ℤ) * γ.1.1 α := by simp [lifted_eval]
      rw [hr] at hb
      have h1 : |((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)| = |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| := by
        push_cast
        exact abs_neg _
      rw [h1]
      calc |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| * sc.T ^ 4
          ≤ (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ ≤ (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * (h * sc.T) ^ c :=
            mul_le_mul_of_nonneg_left h_pow_le_29 (by linarith)
        _ ≤ Q₀ := product_le_q0
    have H2 := partition_projection_main_lemma.main_lemma_with_existential_judges (p := fun α : is_norm_on_R2 κ m => (masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η) hTi hσ hΓ Q₀
      (by linarith) (by linarith) hex₀ J₀ (fun (γ : lifted_state 𝓔 N) (α : is_norm_on_R2 κ m) => -((N : ℤ) * γ.1.1 α)) ht 5
      (by norm_num)
    have smul_mono_bound := smul_le_mono H2 (m : ℝ≥0)
    have hiff : ∀ a a' : lifted_state 𝓔 N, (fun (γ : lifted_state 𝓔 N) (α : is_norm_on_R2 κ m) => -((N : ℤ) * γ.1.1 α)) a =
        (fun (γ : lifted_state 𝓔 N) (α : is_norm_on_R2 κ m) => -((N : ℤ) * γ.1.1 α)) a' ↔ a.1 = a'.1 := by
      intro a a'
      have valuation_bound_submodule_2 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
      constructor
      · intro hh
        apply Subtype.ext
        funext α
        have h1 := congrFun hh α
        simp only [neg_inj] at h1
        exact mul_left_cancel₀ valuation_bound_submodule_2 h1
      · intro hh
        funext α
        simp only [hh]
    have h_perturbed_eq_2 : perturbed_element_construction (5 * m : ℝ≥0) Prod.fst (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) =
        add (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) (sieve_equidistribution.scaled_transform_bundle (5 * m : ℝ≥0) (Prod.fst : lifted_state 𝓔 N → ↥𝓔)) :=
      shift_weight_algebra.bundle_section_ext rfl
    have perturbed_element_eq : perturbed_element_construction (5 * m : ℝ≥0) Prod.fst (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) =
        add (approximation_data_field_sieve_construction.smul (m : ℝ≥0) (sieve_equidistribution.scaled_transform_bundle (w := w) 5
          (fun (γ : lifted_state 𝓔 N) (α : is_norm_on_R2 κ m) => -((N : ℤ) * γ.1.1 α)))) (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) := by
      apply shift_weight_algebra.bundle_section_ext
      funext X
      show (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R).Y X ⊞₂ (5 * m : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (X o).1) =
        (m : ℝ≥0) • ((5 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
          (fun o => (fun (γ : lifted_state 𝓔 N) (α : is_norm_on_R2 κ m) => -((N : ℤ) * γ.1.1 α)) (X o))) ⊞₂
          (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R).Y X
      rw [normed_smul_metric_space.op_commutativity, smul_smul, mul_comm (m : ℝ≥0) 5]
      congr 2
      exact (root_and_log_bounds.card_congruence_from_kernel_equiv X _ (Prod.fst : lifted_state 𝓔 N → ↥𝓔) hiff).symm
    have h₁ : Le (shift_encoding_mod_q 𝓔 N Q₀) (approximation_data_field_sieve_construction.smul (m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (perturbed_element_construction (5 * m : ℝ≥0) Prod.fst (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R))
        (δ * Real.sqrt (Fintype.card (is_norm_on_R2 κ m))) := by
      rw [h_perturbed_eq_2]
      exact le_monotone_under_add_right H1 _
    have h₂ : Le (fun (B : is_norm_on_R2 κ m → ZMod Q₀) (γ : lifted_state 𝓔 N) α => B α + (((-((N : ℤ) * γ.1.1 α)) : ℤ) : ZMod Q₀))
        (approximation_data_field_sieve_construction.smul (m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (perturbed_element_construction (5 * m : ℝ≥0) Prod.fst (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R)) ((m : ℝ≥0) * zmod_equidistribution_main.sieve_decay_power sc 6) := by
      rw [perturbed_element_eq]
      exact le_monotone_under_add_right smul_mono_bound _
    have h₃ := le_compose h₁ h₂
    have h₄ := le_map_index h₃ (matrix_word_data.equiv_is_valid (Equiv.prodComm (is_norm_on_R2 κ m → ZMod N) ↥𝓔))
    have h₅ : Le zmod_shift_add (approximation_data_field_sieve_construction.smul (m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) y₀
        (δ * Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) + (m : ℝ≥0) * zmod_equidistribution_main.sieve_decay_power sc 6) := by
      rw [hy₀]
      refine le_snd_projection (fun a p => ?_) h₄
      funext α
      simp only [shift_encoding_mod_q, lifted_eval, zmod_shift_add, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      push_cast
      ring
    have h₆ := smul_le_mono h₅ ((m : ℝ≥0)⁻¹)
    have hm0 : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by have := hS.m_pos; omega)
    have aeval_homogeneous_scaling_span_integrality_transcendence : approximation_data_field_sieve_construction.smul ((m : ℝ≥0)⁻¹) (approximation_data_field_sieve_construction.smul (m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) =
        approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
      apply shift_weight_algebra.bundle_section_ext
      funext X
      show (m : ℝ≥0)⁻¹ • (m : ℝ≥0) • _ = _
      rw [smul_smul, inv_mul_cancel₀ hm0, one_smul]
    rw [aeval_homogeneous_scaling_span_integrality_transcendence] at h₆
    have h₇ : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.smul ((m : ℝ≥0)⁻¹) y₀)
        ((δ + zmod_equidistribution_main.sieve_decay_power sc 6) * Real.sqrt (Fintype.card (is_norm_on_R2 κ m))) := by
      refine le_monotone_in_delta h₆ ?_
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      have h_q_ne_zero_2 : (m : ℝ) ≠ 0 := by positivity
      have h_approx_bound_15 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := Real.rpow_nonneg valuation_subring_integral.le _
      have hs0 : 0 ≤ Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) := Real.sqrt_nonneg _
      have hmi : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
      have coeff_sigma_fst_ne_zero : 0 ≤ (m : ℝ)⁻¹ := by positivity
      have hds : 0 ≤ δ * Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) := mul_nonneg hδ hs0
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      calc (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) + m * zmod_equidistribution_main.sieve_decay_power sc 6)
          = (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (is_norm_on_R2 κ m))) + zmod_equidistribution_main.sieve_decay_power sc 6 := by
            rw [mul_add, ← mul_assoc (m : ℝ)⁻¹ (m : ℝ), inv_mul_cancel₀ h_q_ne_zero_2, one_mul]
        _ ≤ δ * Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) + zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) := by
            have h1 := mul_le_of_le_one_left hds hmi
            have h2 := le_mul_of_one_le_right h_approx_bound_15 hM1
            linarith
        _ = (δ + zmod_equidistribution_main.sieve_decay_power sc 6) * Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) := by ring
    have hq4 : ∀ α : is_norm_on_R2 κ m, ((fun _ : is_norm_on_R2 κ m => N) α : ℝ) * sc.T ^ 4 ≤ Q α := by
      intro α
      have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
      exact le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (hQq α)
    have prime_le_pb : ∀ α : is_norm_on_R2 κ m, (Q α : ℝ) * sc.T ^ 4 ≤ ((fun _ : is_norm_on_R2 κ m => Q₀) α : ℝ) := by
      intro α
      have coeff_eq_one : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hpos : (0 : ℝ) < Q α * sc.T ^ 4 := by positivity
      show (Q α : ℝ) * sc.T ^ 4 ≤ Q₀
      rw [← Real.log_le_log_iff hpos q0_pos, Real.log_mul coeff_eq_one.ne' (by positivity), Real.log_pow]
      have := (h_one_le_gr α).2
      push_cast
      linarith
    exact zmod_equidistribution_main.action_transfer_le_property (Q₀ := fun _ : is_norm_on_R2 κ m => Q₀) (Q := Q) hTi hσ (approximation_data_field_sieve_construction.smul ((m : ℝ≥0)⁻¹) y₀)
      (fun _ => log_q_le_threshold) J₀ h₇ hq4 prime_le_pb J
  have hA2 := zmod_equidistribution_main.smul_preserves hTi hσ hU' ((5 : ℝ≥0)⁻¹) (approximation_data_field_sieve_construction.smul ((m : ℝ≥0)⁻¹) y₀)
    (fun Q _ _ h_one_le_gr α => by
      have h_log_height_nonneg_2 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      exact h_move_eq_2 (Q α) (le_trans hlo (root_and_log_bounds.exp_le_nat_from_log_bound h_log_height_nonneg_2 (h_one_le_gr α).1)) (h_one_le_gr α).1
        (le_trans (h_one_le_gr α).2 hU') α.2) h_threshold_bound_9
  have hp : (fun α : is_norm_on_R2 κ m => (5 : ℝ≥0)⁻¹ • (masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η) =
      fun α => (scaled_masked_matrix η m α.2).iterative_join h η := by
    funext α j μ
    simp only [Pi.smul_apply, smul_eq_mul, grid_function_type.iterative_join, scaled_masked_matrix]
    split_ifs <;> simp [div_eq_inv_mul]
  have hy : approximation_data_field_sieve_construction.smul ((5 : ℝ≥0)⁻¹) (approximation_data_field_sieve_construction.smul ((m : ℝ≥0)⁻¹) y₀) = scaled_pushforward_modulus (w := w) 𝓔 N (base_height_threshold h) R := by
    apply shift_weight_algebra.bundle_section_ext
    funext X
    rw [hy₀]
    show (5 : ℝ≥0)⁻¹ • (m : ℝ≥0)⁻¹ • _ = ((5 * m : ℝ≥0))⁻¹ • _
    rw [smul_smul, mul_inv]
  rw [hp, hy] at hA2
  unfold zmod_equidistribution_main.lwe_rounding_error_bound at hA2 ⊢
  intro Q _ hQq h_one_le_gr J
  refine le_monotone_in_delta (hA2 Q hQq h_one_le_gr J) ?_
  have hs0 : 0 ≤ Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) := Real.sqrt_nonneg _
  apply mul_le_mul_of_nonneg_right _ hs0
  simp only [NNReal.coe_inv, NNReal.coe_ofNat, Nat.cast_one, one_mul]
  linarith

end spectral_character_approximation.Base.lattice_sieve_existence
