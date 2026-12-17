module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.scaled_box_rescaling
public import Proofs.sieve_zeta_extension
public import Proofs.geometric_grid_existence
public import Proofs.step_function_evaluation

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2.equidistribution_result

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

theorem main_equidistribution_result_equidistribution_result (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ cost_structure h_cost em : ℝ),
    hypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ cost_structure h_cost em →
    zmod_equidistribution_main.sieve_condition sc ∧ ∀ P : grid_function_type, P.valid_encoding_structure_conditional_midpoint_protocol r k₀ ⌈Real.log 2 / η⌉ →
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
        ∃ ζ : structure_with_cell_distance_bound w sc Q (P.iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.field_sieve_data sc Q (P.iterative_join h η))) := by
  refine ⟨20, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence hH ce
  refine ⟨max (cF + 11) 2500, fun c hc => ?_⟩
  have hcF : cF + 11 ≤ c := le_trans (le_max_left _ _) hc
  have c_lower_bound_5 : 2500 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η β m r σ₀ _ g q q₁ k₀ D R o e U δ δ₁ cost_structure h_cost em hY
  have hS := hY.transcendental_adjoin_dedekind_finite
  have hSt := hY.step
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans hS.t_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < h := by linarith
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have h_cc_nonzero := hSt.coeff_at_shifted_index
  have h_bound_117 := hSt.eta_le_s_neg_three
  have h_eta_le : η ≤ 1 / 50 := h_bound_117.trans (by norm_num)
  have h_theta_ge_100 := hSt.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_third_3 : Θ ^ c ≤ sc.T := hSt.pow_le
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_third_3
  have h_scaled_bound_le_threshold : Θ ≤ sc.T / 4 := by
    have h1 : 4 * Θ ≤ Θ ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have last_arg : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_third_3
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num] at h2 ⊢
    rwa [Real.pow_rpow_inv_natCast (by linarith) (by norm_num)] at h2
  have h_symplectic_invariance : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have hk₀ : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hY.k_nonpositive
  have exp_nilpotent_intertiner := hY.exp_neg_keta_le_three_pow
  have hlk : -((k₀ : ℝ) * η) ≤ Real.log Θ := by
    rw [← Real.log_exp (-((k₀ : ℝ) * η))]
    exact Real.log_le_log (Real.exp_pos _) exp_nilpotent_intertiner
  have hw0 : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) h_cc_nonzero)
  set K : ℕ := (⌈Real.log 2 / η⌉ - k₀).toNat with h_k_def_2
  have main_result_component : (K : ℤ) = ⌈Real.log 2 / η⌉ - k₀ := Int.toNat_of_nonneg (by have := hY.k_nonpositive; omega)
  have k_div_r_nonneg : (K : ℝ) = ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) - k₀ := by
    have h1 : ((K : ℤ) : ℝ) = ((⌈Real.log 2 / η⌉ - k₀ : ℤ) : ℝ) := by rw [main_result_component]
    push_cast at h1
    exact h1
  have hceil : ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have k_eta_bound_2 : (K : ℝ) * η ≤ Real.log 2 + η + Real.log Θ := by
    have h1 : (K : ℝ) * η < (Real.log 2 / η + 1) * η - k₀ * η := by
      rw [k_div_r_nonneg, sub_mul]; linarith [mul_lt_mul_of_pos_right hceil h_cc_nonzero]
    have h2 : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith
  have h_w_eta_bound : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have exp_eta_bound : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    have h2 : Real.exp η ≤ 1 / (1 - η) := by rw [le_div_iff₀ h1]; exact h_w_eta_bound
    have h3 : 1 / (1 - η) ≤ 1.0002 := by rw [div_le_iff₀ h1]; linarith
    exact h2.trans h3
  have h_log_bound_96 : Real.exp ((K : ℝ) * η) ≤ 3 * Θ := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 2 + η + Real.log Θ) := Real.exp_le_exp.mpr k_eta_bound_2
      _ = 2 * Real.exp η * Θ := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by linarith)]
      _ ≤ 3 * Θ := by
          have := mul_le_mul_of_nonneg_right exp_eta_bound (by linarith : (0 : ℝ) ≤ Θ)
          linarith
  have log_bound_15 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_eta : η⁻¹ ≤ Θ := hSt.eta
  have linear_le_tower : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have opaque_proposition_trivial_proof : (K : ℝ) ≤ sc.T := by
    have main_conjunction_third_group_holds : -(k₀ : ℝ) ≤ Real.log Θ * η⁻¹ := by
      rw [le_mul_inv_iff₀ h_cc_nonzero]; linarith
    have h1 : (K : ℝ) < Real.log 2 * η⁻¹ + 1 + Real.log Θ * η⁻¹ := by
      rw [k_div_r_nonneg]; linarith [div_eq_mul_inv (Real.log 2) η]
    have h2 : Real.log 2 * η⁻¹ ≤ 0.7 * Θ := mul_le_mul linear_le_tower h_eta (inv_nonneg.mpr h_cc_nonzero.le) (by norm_num)
    have h3 : Real.log Θ * η⁻¹ ≤ (Θ - 1) * Θ := mul_le_mul log_bound_15 h_eta (inv_nonneg.mpr h_cc_nonzero.le) (by linarith)
    linarith
  have beta_ne_zero : 0 < h * Real.exp ((k₀ : ℝ) * η) := mul_pos height_bound_with_discriminant_height_and_lattice_definitions (Real.exp_pos _)
  let to_onnf_abbrev : Parameters := ⟨h * Real.exp ((k₀ : ℝ) * η), η, K, beta_ne_zero, h_cc_nonzero, h_eta_le⟩
  have quot_bound : to_onnf_abbrev.β ≤ h := by
    have h1 : Real.exp ((k₀ : ℝ) * η) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_le_mul_of_nonneg_right hk₀ h_cc_nonzero.le
      simpa using this)
    show h * Real.exp ((k₀ : ℝ) * η) ≤ h
    exact mul_le_of_le_one_right height_bound_with_discriminant_height_and_lattice_definitions.le h1
  have h_remaining_18 : h ≤ to_onnf_abbrev.β * Θ := by
    have h1 : Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) = 1 := by rw [← Real.exp_add]; simp
    have h2 : h = h * Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) := by rw [mul_assoc, h1, mul_one]
    show h ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ
    calc h = _ := h2
      _ ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ := mul_le_mul_of_nonneg_left exp_nilpotent_intertiner beta_ne_zero.le
  have h_product_ge_one : h ≤ to_onnf_abbrev.β * sc.T := h_remaining_18.trans (mul_le_mul_of_nonneg_left (by linarith) beta_ne_zero.le)
  have h_bound_122 : sc.T ^ cF ≤ to_onnf_abbrev.β := by
    have h1 : sc.T ^ cF * sc.T ≤ sc.T ^ c := by rw [← pow_succ]; exact pow_le_pow_right₀ analytic_approx (by omega)
    have h2 : sc.T ^ cF * sc.T ≤ to_onnf_abbrev.β * sc.T := (h1.trans hS.t_pow_le_h).trans h_product_ge_one
    exact le_of_mul_le_mul_right h2 valuation_subring_integral
  have one_le_beta_times_t : (1 : ℝ) ≤ to_onnf_abbrev.β * sc.T := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ analytic_approx).trans h_bound_122) analytic_approx
  have step_window_le : to_onnf_abbrev.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right quot_bound valuation_subring_integral.le
  have house_pow_le_pow_house : ∀ n : ℕ, n ≤ c → (to_onnf_abbrev.β * sc.T) ^ n ≤ (h * sc.T) ^ c := fun n hn =>
    (pow_le_pow_left₀ (by linarith) step_window_le n).trans (pow_le_pow_right₀ h_mem_t hn)
  have hW : integral_section_main cF sc to_onnf_abbrev sc.T := by
    refine ⟨opaque_proposition_trivial_proof, h_log_bound_96.trans (by linarith), h_bound_122, (house_pow_le_pow_house cF (by omega)).trans hS.lower_endpoint_bound,
      (house_pow_le_pow_house cF (by omega)).trans hS.scale_bound, hS.lo_is_nat_floor, ?_, hS.Y_sandwich_bound⟩
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    refine ⟨h1, h2.trans ?_⟩
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega))
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (to_onnf_abbrev.β * sc.T) ^ cF ≤ sc.G := (house_pow_le_pow_house cF (by omega)).trans hS.threshold_bound_5
  have hτ : to_onnf_abbrev.β⁻¹ ≤ sc.τ := by
    have h1 : h * sc.T⁻¹ ≤ to_onnf_abbrev.β := by rw [← div_eq_mul_inv, div_le_iff₀ valuation_subring_integral]; exact h_product_ge_one
    have h2 := inv_anti₀ (by positivity) h1
    exact (h2.trans (le_of_eq (by rw [mul_inv, inv_inv, mul_comm]))).trans hS.h_bound_le_tau
  have hrn : r ≤ sc.n := by exact_mod_cast hY.r_le
  have h_move_eq_2 : ∀ P : grid_function_type, P.valid_encoding_structure_conditional_midpoint_protocol r k₀ ⌈Real.log 2 / η⌉ → ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 →
      Real.log Q ≤ sc.T → Nonempty (w.field_sieve_data sc Q (P.iterative_join h η)) := by
    intro P hP Q _ hQ h_l_bound
    have shift_encoding_valid : (P.shift (-k₀)).valid_encoding_structure_conditional_midpoint_protocol r 0 (⌈Real.log 2 / η⌉ - k₀) := by
      refine ⟨fun k => hP.1 (k - -k₀), fun j k => hP.2.1 j (k - -k₀), fun j k hj => hP.2.2.1 j (k - -k₀) hj,
        fun j k kernel_nonzero_2 => ?_⟩
      obtain ⟨a, b⟩ := hP.2.2.2 j (k - -k₀) kernel_nonzero_2
      constructor <;> omega
    have hst : (P.shift (-k₀)).iterative_join (h * Real.exp ((k₀ : ℝ) * η)) η = P.iterative_join h η := by
      rw [← grid_function_type.evaluation_shift_commutes P beta_ne_zero h_cc_nonzero (-k₀)]
      congr 1
      rw [mul_assoc, ← Real.exp_add, show (k₀ : ℝ) * η + ((-k₀ : ℤ) : ℝ) * η = 0 by push_cast; ring,
        Real.exp_zero, mul_one]
    have hon : to_onnf_abbrev.consistent_weighting (P.iterative_join h η) := by
      have h1 := grid_function_type.evaluation_bound_under_condition shift_encoding_valid to_onnf_abbrev le_rfl (show ⌈Real.log 2 / η⌉ - k₀ ≤ ((K : ℕ) : ℤ) from main_result_component.ge)
      rwa [show to_onnf_abbrev.β = h * Real.exp ((k₀ : ℝ) * η) from rfl, show to_onnf_abbrev.η = η from rfl, hst] at h1
    have h_valid_encoding : P.valid_encoding_structure_conditional_midpoint_protocol sc.n k₀ ⌈Real.log 2 / η⌉ :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hrn.trans hj), hP.2.2.2⟩
    have padic_val_bound : ∀ j μ, P.iterative_join h η j μ ≤ 1 := by
      intro j μ; unfold grid_function_type.iterative_join; split_ifs
      · exact hP.2.1 _ _
      · exact zero_le_one
    have log_height_nonneg : 0 ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [sc.Y_lower_bound_seven]) _
    have lie_basis_def : sc.Y ^ sc.n * (to_onnf_abbrev.β * sc.T) ^ cF ≤ Q := by
      have h1 : (to_onnf_abbrev.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ c := by
        calc (to_onnf_abbrev.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ cF * (h * sc.T) ^ 11 :=
              mul_le_mul (pow_le_pow_left₀ (by linarith) step_window_le _) (pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2) _)
                (by positivity) (by positivity)
          _ = (h * sc.T) ^ (cF + 11) := by rw [pow_add]
          _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_t hcF
      have h2 : sc.Y ^ sc.n * (to_onnf_abbrev.β * sc.T) ^ cF * sc.T ^ 11 ≤ Q * sc.T ^ 11 := by
        calc _ = sc.Y ^ sc.n * ((to_onnf_abbrev.β * sc.T) ^ cF * sc.T ^ 11) := by ring
          _ ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := mul_le_mul_of_nonneg_left     h1 log_height_nonneg
          _ ≤ q₁ := hY.quad_form_bound
          _ ≤ Q * sc.T ^ 11 := hQ
      exact le_of_mul_le_mul_right h2 (by positivity)
    exact hF w sc to_onnf_abbrev hW hG hS.minimal_poly_degree_equals_height hτ (P.iterative_join h η) Q (grid_function_type.S_is h_valid_encoding h η) hon padic_val_bound lie_basis_def h_l_bound
  have h_omega_tends_zero : zmod_equidistribution_main.sieve_condition sc := by
    refine ⟨?_, hSt.param_b_n_k_product.trans last_arg, ?_⟩
    · have h0 : (10 : ℝ) ^ 2 ≤ Θ := by norm_num; linarith
      calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := (pow_mul (10 : ℝ) 2 2500 :)
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) h0 2500
        _ ≤ Θ ^ c := pow_le_pow_right₀ h_defect_lower_bound c_lower_bound_5
        _ ≤ sc.T := h_third_3
    · rw [hS.minimal_poly_degree_equals_height, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg valuation_subring_integral.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hce)
  refine ⟨h_omega_tends_zero, fun P hP => ⟨fun Q _ hQ h_l_bound => ?_, fun Q _ hQ h_l_bound => h_move_eq_2 P hP Q hQ (h_l_bound.trans h_symplectic_invariance)⟩⟩
  obtain ⟨J⟩ := h_move_eq_2 P hP Q hQ (h_l_bound.trans (h_scaled_bound_le_threshold.trans (by linarith)))
  obtain ⟨ζ, -, hζ⟩ := spectral_character_approximation.zmod_equidistribution_main.exists_zeta_with_given_properties h_omega_tends_zero (h_l_bound.trans last_arg) J
  exact ⟨ζ, hζ⟩

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2.equidistribution_result
