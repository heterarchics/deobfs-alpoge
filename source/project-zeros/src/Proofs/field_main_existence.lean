module
public import Proofs.good_section_reindex_nonzero
public import Proofs.lipschitz_reduction_sieve
public import Proofs.projection_contraction_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ} [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2]

namespace field_main_existence

theorem field_main_existence_field_main_existence_2 (hH : uniform_nonempty_property L) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) (s : sieve_parameter_context) (g : Parameters), w.scaled_approximation_condition_field_sieve_construction cF s g s.T →
      (g.β * s.T) ^ cF ≤ s.G → s.e = (s.T ^ a)⁻¹ → s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ → g.β⁻¹ ≤ s.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], decreasing_truncated_sequence_prop s.n b → g.consistent_weighting b → (∀ m μ, b m μ ≤ 1) →
        s.Y ^ s.n * (g.β * s.T) ^ cF ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ s.T →
        Nonempty (w.field_sieve_data s β q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w β s g hW hG he hτ term_dkpmwk b q _ hb h_main_implication_2 hle height_product_bound_height_invariance_and_dependence hq
  have h_sc_lower_bound : 100 ≤ s.T := s.sc_T_lower_bound
  have analytic_approx : 1 ≤ s.T := by linarith
  have valuation_subring_integral : 0 < s.T := by linarith
  obtain ⟨⟨-, k_eta_bound_2, h_beta_bound_12, hlo, -, -, -, -⟩, h_height_bound_lin, supported_by_k_3⟩ := id hW
  have one_le_exp_beta : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < s.T) (by omega)).trans_le h_beta_bound_12
  have beta_ne_zero : 0 < g.β := by linarith
  have beta_in_t : 1 < g.β * s.T := by nlinarith
  have h_product_pos : 0 < g.β * s.T := by linarith
  have power_membership : (g.β * s.T) ^ cH ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ beta_in_t.le (by omega)
  have prime_ideal : s.T ^ cH ≤ s.T ^ (cH + 40) := pow_le_pow_right₀ analytic_approx (by omega)
  have pow_le_pow_scaled : s.T ^ (cH + 40) ≤ (g.β * s.T) ^ (cH + 40) :=
    pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta.le) _
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.norm_le_total_norm
  have hc1 : 1 ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  have h_moller : (Fintype.card w.D : ℝ) ≤ s.T := hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans supported_by_k_3)
  have zero_character_bounded_denominator : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_log_le_q : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_log_inverse_eq : Real.log q ≤ s.T := le_trans (le_mul_of_one_le_left h_log_le_q moller_column_decomposition) hq
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := s.ω.S) (f := s.ω.w) (by rw [s.ω.gaussian_sum_one_dim_bound]; norm_num)
  have hY : 0 ≤ s.Y := le_trans (by positivity) (s.scaled_component_has P hP).2
  have hW' : w.scaled_approximation_condition_field_sieve_construction cH s g s.T := main_construction_data_additive_combinatorics_sieve.scaled_approximation_condition_field_sieve_construction.property_downward_in_c w hW analytic_approx (by omega)
  have valuation_bound_5 : s.Y ^ s.n * (g.β * s.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left power_membership (pow_nonneg hY _)).trans height_product_bound_height_invariance_and_dependence
  have hq' : (q : ℝ) ≤ Real.exp s.T := (Real.log_le_iff_le_exp zero_character_bounded_denominator).1 h_log_inverse_eq
  obtain ⟨J⟩ := hS w β s g hW' b q hb h_main_implication_2 hle valuation_bound_5 hq'
  have hR : s.T ^ cH ≤ s.G := prime_ideal.trans (pow_le_pow_scaled.trans hG)
  have hB : g.β * s.T ^ cH ≤ s.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ one_le_exp_beta.le (by omega)) prime_ideal (by positivity) (by positivity)
  have coroot_commutes_with_other_e : (s.T ^ a)⁻¹ ≤ s.e := he.ge
  obtain ⟨J', -⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w J hR hB coroot_commutes_with_other_e hτ coroot_commutes_with_other_e
  have h_witness_8 : w.tendsto_to_zero_transverse_tendsto s.ω := main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.omega_is_valid w h_height_bound_lin
  have hsupp : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < s.lo := by
    intro m μ hμ
    obtain ⟨i, hi, h_is_integral_8⟩ : ∃ i < g.K, μ ∈ g.pairing_map i := by
      by_contra kernel_nonzero_2
      push Not at kernel_nonzero_2
      exact hμ (h_main_implication_2.2 m μ kernel_nonzero_2)
    obtain ⟨h_mu_property, mu_existence⟩ := h_is_integral_8
    have hη := g.h_eta_pos_4
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := mu_existence
      _ ≤ g.β * s.T := by gcongr; exact e2.trans k_eta_bound_2
      _ < (g.β * s.T) ^ (cH + 40) := lt_self_pow₀ beta_in_t (by omega)
      _ ≤ s.lo := hlo
  have apply_extension : 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n ≤ s.τ * q := by
    have h2 : (g.β * s.T) ^ 2 ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ beta_in_t.le (by omega)
    have h_beta_times_t_ge_ten : 10 ≤ g.β * s.T := by nlinarith
    have eval_sum_result : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * s.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * s.T * g.β :=
            mul_le_mul_of_nonneg_right (by linarith) beta_ne_zero.le
        _ = 10 * (g.β * s.T) := by ring
        _ ≤ (g.β * s.T) * (g.β * s.T) := mul_le_mul_of_nonneg_right h_beta_times_t_ge_ten h_product_pos.le
        _ = (g.β * s.T) ^ 2 := by ring
    calc 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * s.Y ^ s.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * s.T) ^ (cH + 40) * s.Y ^ s.n := by gcongr
      _ = g.β⁻¹ * (s.Y ^ s.n * (g.β * s.T) ^ (cH + 40)) := by ring
      _ ≤ s.τ * q := mul_le_mul term_dkpmwk height_product_bound_height_invariance_and_dependence (by positivity) s.tau_positive_2.le
  exact ⟨{ toapproximation_structure_field_sieve_construction := J', omega_is_valid := h_witness_8, iterative_join := hb, le_one := hle, supp := hsupp, «hat» := apply_extension,
            log_q_le_t := hq }⟩

end field_main_existence

namespace field_section_construction

open Classical in
theorem lift_junction_with (hH : uniform_nonempty_property L) (a : ℕ) :
    ∃ vec_to_int : ℕ, ∀ {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ}
      [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2] (D : large_construction_data w c c₁ k κ bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2), vec_to_int ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s s₁ : sieve_parameter_context, is_good_section_field_section_construction D a s → is_trivial_section s s₁ →
    ∃ (approx_condition : ∀ α, w.field_sieve_data s₁ 1 (bounding_function_computation_height_and_lattice_definitions α) (D.g.interval_indicator_sum (D.iA α) (D.exponential_map_definition α)))
      (JB : ∀ α, w.field_sieve_data s D.σ rho_image_in_ball_2 ((D.amf_construction α).truncated_indicator_sum (D.iA α)))
      (h_approx_cond_4 : ∀ α, w.field_sieve_data s D.σ (bounding_function_computation_height_and_lattice_definitions α) ((D.amf_construction α).truncated_indicator_sum (D.iA α)))
      (_ : ∀ α, w.valuation_lifting s (D.M α) (fun τ' => (combine_valuations D.σ (D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)) ((D.amf_construction α).truncated_function_extension (D.iA α)) τ').iterative_join)),
      (∀ α, (approx_condition α).Y = (D.approx_condition α).Y) ∧ ∀ α, (JB α).Y = (D.JB α).Y := by
  obtain ⟨cF, hF⟩ := field_main_existence.field_main_existence_field_main_existence_2 hH a
  refine ⟨cF + 4 * a + 4, ?_⟩
  intro w c c₁ k κ _ _ bounding_function_computation_height_and_lattice_definitions _ rho_image_in_ball_2 _ D h_extra_6 hk hc s s₁ geom_structure h_identity_fixes_period
  obtain ⟨hω, hn, hlo, hY, hT, hτ, hG, he, -⟩ := geom_structure
  obtain ⟨hn₁, hω₁, hT₁, he₁, hτ₁, hG₁, h_inv_n_pos, pos_def_preserved⟩ := h_identity_fixes_period
  obtain ⟨witness_from_mem, term_cnqtmq, ilo, iY, t_injective, term_vqobgf, anticommutation_bound, h_decomp_7, i_e_anticommutation, h_decomp_result_4, anticommutation_result, anticommutation_prop, h_anticommute⟩ := D.scaled_config_compat
  have hc1 : 1 ≤ c := le_trans (Nat.le_add_left 1 _) hc
  have hcF : cF ≤ c₁ := by omega
  have ha4 : 4 * a + 4 ≤ c₁ := by omega
  have intertwining_structured_decomposition_partition_2 : a ≤ c₁ := by omega
  have transition_matrix_existence : k ≠ 0 := by omega
  have quadratic_form_real_part_nonnegativity : D.sc.n ≠ 0 := by have := D.sc.n_at_least_one; omega
  have h_sc_lower_bound : (100 : ℝ) ≤ D.sc.T := D.sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < D.sc.T := by linarith
  obtain ⟨⟨-, -, -, h_beta_bound_12, h_lo_nonneg_2, -, -, -, -⟩, -, -, spec_map_comp_eq⟩ := D.beta_T_bounds
  have one_le_exp_beta : 1 < D.g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < D.sc.T) (by omega)).trans_le h_beta_bound_12
  have beta_ne_zero : 0 < D.g.β := by linarith
  have h_beta : D.g.β ≠ 0 := beta_ne_zero.ne'
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.norm_le_total_norm
  have h_moller : (Fintype.card w.D : ℝ) ≤ D.sc.T :=
    hdc.trans ((le_self_pow₀ (moller_column_decomposition.trans hdc) (by norm_num)).trans spec_map_comp_eq)
  have beta_in_t : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have h_product_pos : 0 < D.g.β * D.sc.T := by linarith
  have h_beta_times_t_ge_ten : 10 ≤ D.g.β * D.sc.T := by nlinarith
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := D.sc.ω.S) (f := D.sc.ω.w)
    (by rw [D.sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have h_r_bound_le_qy : 1 ≤ D.sc.Y :=
    ((one_le_pow₀ beta_in_t).trans h_lo_nonneg_2).trans ((D.sc.scaled_component_has P hP).1.trans (D.sc.scaled_component_has P hP).2)
  have h_pos_10 : 0 ≤ D.sc.Y ^ D.sc.n := pow_nonneg (by linarith) _
  have h_t_ge_one : 1 ≤ D.scale_params_2.T := by linarith [D.scale_params_2.sc_T_lower_bound]
  have h_pos_dim : 0 < D.scale_params_2.T := by linarith
  have sc_t_le_t : D.sc.T ≤ D.scale_params_2.T := by rw [t_injective]; exact le_self_pow₀ (by linarith) transition_matrix_existence
  have h_one_le_product_3 : 1 ≤ D.g.β * D.scale_params_2.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta.le h_t_ge_one
  have sieve_remaining : D.sc.e ≤ (D.scale_params_2.T ^ a)⁻¹ := by
    have h1 : 1 ≤ D.scale_params_2.T ^ c₁ := one_le_pow₀ h_t_ge_one
    calc D.sc.e ≤ D.scale_params_2.T ^ c₁ * D.sc.e := le_mul_of_one_le_left D.sc.chain_edge_lengths_positive.le h1
      _ ≤ D.scale_params_2.e := h_decomp_result_4
      _ = (D.scale_params_2.T ^ c₁)⁻¹ := i_e_anticommutation
      _ ≤ (D.scale_params_2.T ^ a)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ h_t_ge_one intertwining_structured_decomposition_partition_2)
  have h_eval_poly_equiv : D.sc.G ≤ D.scale_params_2.G := by
    have h1 : 1 ≤ D.scale_params_2.T ^ c₁ := one_le_pow₀ h_t_ge_one
    have h_min_spec : 0 ≤ D.sc.G := by linarith [D.sc.t_upper_bound]
    exact (le_mul_of_one_le_left h_min_spec h1).trans anticommutation_result
  have nezero_conditions : ∀ α, D.N₀ ≤ D.M α ∧ D.M α ≤ bounding_function_computation_height_and_lattice_definitions α ∧ bounding_function_computation_height_and_lattice_definitions α ≤ rho_image_in_ball_2 := by
    intro α
    have h_coeff_bounded := NeZero.ne (bounding_function_computation_height_and_lattice_definitions α)
    have h_choose_property := NeZero.ne rho_image_in_ball_2
    have hu : 0 < D.u α := Nat.pos_of_ne_zero fun h => h_coeff_bounded (by rw [D.bounding_formula α, h]; simp)
    have hm0 : 0 < w.m0 := Nat.pos_of_ne_zero fun h => h_coeff_bounded (by rw [D.bounding_formula α, h]; simp)
    have hv₁ : 0 < D.v₁ := Nat.pos_of_ne_zero fun h => h_coeff_bounded (by rw [D.bounding_formula α, h]; simp)
    have hv' : 0 < D.v' α := Nat.pos_of_ne_zero fun h => h_choose_property (by rw [D.rho_image_in_ball α, h]; simp)
    refine ⟨Nat.le_mul_of_pos_right _ hu, ?_, ?_⟩
    · calc D.M α ≤ w.m0 * D.M α := Nat.le_mul_of_pos_left _ hm0
        _ ≤ w.m0 * D.M α * D.v₁ := Nat.le_mul_of_pos_right _ hv₁
        _ = bounding_function_computation_height_and_lattice_definitions α := by rw [D.bounding_formula α]; simp only [large_construction_data.M, large_construction_data.N₀]; ring
    · rw [D.rho_image_in_ball α]; exact Nat.le_mul_of_pos_right _ hv'
  have log_b_nonneg_2 : (Fintype.card w.D : ℝ) * Real.log rho_image_in_ball_2 ≤ D.scale_params_2.T := D.card_log_bound_5.trans (D.kappa_z_bound.trans sc_t_le_t)
  have exp_nilpotent_intertiner : k * cF ≤ c * (D.sc.n + 2) :=
    (Nat.mul_le_mul_left k hcF).trans
      ((le_trans (Nat.le_succ _) hc).trans (Nat.le_mul_of_pos_right c (by omega)))
  have h_exp_bound_9 : 2 ≤ c * (D.sc.n + 2) :=
    le_trans (by omega : 2 ≤ 1 * (D.sc.n + 2)) (Nat.mul_le_mul_right _ hc1)
  have h_height_ineq : D.g.β * D.scale_params_2.T ≤ (D.g.β * D.sc.T) ^ k := by
    rw [t_injective, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta.le transition_matrix_existence) (pow_nonneg valuation_subring_integral.le _)
  have h_pow_le_pow_43 : (D.g.β * D.scale_params_2.T) ^ cF ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc (D.g.β * D.scale_params_2.T) ^ cF ≤ ((D.g.β * D.sc.T) ^ k) ^ cF :=
          pow_le_pow_left₀ (by linarith) h_height_ineq _
      _ = (D.g.β * D.sc.T) ^ (k * cF) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ beta_in_t exp_nilpotent_intertiner
  have eval_sum_result : 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ 10 * D.sc.T * D.g.β :=
          mul_le_mul_of_nonneg_right (by linarith) beta_ne_zero.le
      _ = 10 * (D.g.β * D.sc.T) := by ring
      _ ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) := mul_le_mul_of_nonneg_right h_beta_times_t_ge_ten h_product_pos.le
      _ = (D.g.β * D.sc.T) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ beta_in_t h_exp_bound_9
  have hN₀ : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (D.N₀ : ℝ) := D.h_approx_bound_27
  have h_det_norm_lower_bound : ∀ q : ℕ, D.N₀ ≤ q → q ≤ rho_image_in_ball_2 →
      D.sc.Y ^ D.sc.n * (D.g.β * D.scale_params_2.T) ^ cF ≤ q ∧
      10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n ≤ D.scale_params_2.τ * q ∧
      (Fintype.card w.D : ℝ) * Real.log q ≤ D.scale_params_2.T := by
    intro q h1 h2
    have integral_valued_implies_bounded_denominator : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (q : ℝ) :=
      hN₀.trans (by exact_mod_cast h1)
    have hpos : (1 : ℝ) ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_r_bound_le_qy) (one_le_pow₀ beta_in_t)
    have zero_character_bounded_denominator : (0 : ℝ) < q := by linarith
    refine ⟨(mul_le_mul_of_nonneg_left h_pow_le_pow_43 h_pos_10).trans integral_valued_implies_bounded_denominator, ?_, ?_⟩
    · calc 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * D.g.β) * D.sc.Y ^ D.sc.n := by field_simp
        _ ≤ D.g.β⁻¹ * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) * D.sc.Y ^ D.sc.n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eval_sum_result (inv_nonneg.2 beta_ne_zero.le)) h_pos_10
        _ = D.g.β⁻¹ * (D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2))) := by ring
        _ ≤ D.scale_params_2.τ * q := mul_le_mul anticommutation_bound integral_valued_implies_bounded_denominator (by linarith) D.scale_params_2.tau_positive_2.le
    · have h_choose_property : (q : ℝ) ≤ rho_image_in_ball_2 := by exact_mod_cast h2
      exact (mul_le_mul_of_nonneg_left        (Real.log_le_log zero_character_bounded_denominator h_choose_property) (by linarith)).trans log_b_nonneg_2
  have h_bound_61 := fun α : κ => h_det_norm_lower_bound (bounding_function_computation_height_and_lattice_definitions α) ((nezero_conditions α).1.trans (nezero_conditions α).2.1) (nezero_conditions α).2.2
  have dominated_by_2 := fun α : κ => h_det_norm_lower_bound (D.M α) (nezero_conditions α).1 ((nezero_conditions α).2.1.trans (nezero_conditions α).2.2)
  have rho_in_ball := fun α : κ => h_det_norm_lower_bound rho_image_in_ball_2 ((nezero_conditions α).1.trans ((nezero_conditions α).2.1.trans (nezero_conditions α).2.2)) le_rfl
  have comap_eq_p : ∀ α, ∃ J' : w.field_sieve_data s₁ 1 (bounding_function_computation_height_and_lattice_definitions α) (D.g.interval_indicator_sum (D.iA α) (D.exponential_map_definition α)), J'.Y = (D.approx_condition α).Y := by
    intro α
    refine main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (D.approx_condition α) (by rw [hω₁, hω, witness_from_mem, D.ω₁]) (by rw [hn₁, D.n₁])
      (by rw [h_inv_n_pos, hlo, ilo, D.lo₁]) (by rw [pos_def_preserved, hY, iY, D.Y₁]) (by rw [D.T₁, hT₁, hT]; exact sc_t_le_t)
      (by rw [D.e₁, he₁, he]; exact sieve_remaining) (by rw [D.G₁, hG₁, hG]; exact h_eval_poly_equiv)
      (by rw [hτ₁, hτ, D.τ₁]; exact term_vqobgf) ?_
    rw [pos_def_preserved, hY, iY, hn₁, hτ₁, hτ, pow_one]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ h_r_bound_le_qy quadratic_form_real_part_nonnegativity) (by positivity)).trans (h_bound_61 α).2.1
  have hJB : ∀ α, ∃ J' : w.field_sieve_data s D.σ rho_image_in_ball_2 ((D.amf_construction α).truncated_indicator_sum (D.iA α)), J'.Y = (D.JB α).Y := by
    intro α
    refine main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (D.JB α) (by rw [hω, witness_from_mem]) (by rw [hn, term_cnqtmq]) (by rw [hlo, ilo])
      (by rw [hY, iY]) (by rw [hT]; exact sc_t_le_t) (by rw [he]; exact sieve_remaining) (by rw [hG]; exact h_eval_poly_equiv)
      (by rw [hτ]; exact term_vqobgf) ?_
    rw [hY, iY, hn, term_cnqtmq, hτ]
    exact (rho_in_ball α).2.1
  choose approx_condition comap_eq_p using comap_eq_p
  choose JB hJB using hJB
  have hWs : w.scaled_approximation_condition_field_sieve_construction cF s D.g s.T := by
    obtain ⟨-, witness_3⟩ := h_anticommute
    have h := main_construction_data_additive_combinatorics_sieve.scaled_approximation_condition_field_sieve_construction.property_downward_in_c w witness_3 h_t_ge_one hcF
    simpa only [main_construction_data_additive_combinatorics_sieve.scaled_approximation_condition_field_sieve_construction, integral_section_main, hω, hlo, hY, hT] using h
  have h_q_2 : (D.g.β * s.T) ^ cF ≤ s.G := by
    rw [hT, hG]; exact (pow_le_pow_right₀ h_one_le_product_3 hcF).trans anticommutation_prop
  have transcendence_linear_dependence_from_unique_derivation : s.e = (s.T ^ a)⁻¹ := by rw [hT]; exact he
  have h_tendsto_5 : s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ := by
    rw [hτ, hT]; exact h_decomp_7.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h_t_ge_one ha4))
  have h_beta_inv_le_tau : D.g.β⁻¹ ≤ s.τ := by rw [hτ]; exact anticommutation_bound
  have h_dim_extension : ∀ α, D.iA α ≤ D.g.K := fun α => (D.tiles α).2.1.trans (D.tiles α).2.2
  have hb_component : ∀ α, Nonempty (w.field_sieve_data s D.σ (bounding_function_computation_height_and_lattice_definitions α) ((D.amf_construction α).truncated_indicator_sum (D.iA α))) := by
    intro α
    refine hF w D.σ s D.g hWs h_q_2 transcendence_linear_dependence_from_unique_derivation h_tendsto_5 h_beta_inv_le_tau _ (bounding_function_computation_height_and_lattice_definitions α) (by rw [hn, term_cnqtmq]; exact (D.JB α).iterative_join) ?_
      (D.JB α).le_one (by rw [hY, iY, hn, term_cnqtmq, hT]; exact (h_bound_61 α).1) (by rw [hT]; exact (h_bound_61 α).2.2)
    rw [← additive_combinatorics_sieve.flat_sequence.t_eq_t (D.amf_construction α) (h_dim_extension α)]
    exact additive_combinatorics_sieve.CoefficientData.evaluation_bound_under_condition _
  have filtered_submodule_zero : ∀ α τ', Nonempty (w.field_sieve_data s τ' (D.M α)
      ((combine_valuations D.σ (D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)) ((D.amf_construction α).truncated_function_extension (D.iA α)) τ').iterative_join)) := by
    intro α τ'
    have h_bundle_exists : ∀ i, (D.amf_construction α).min_remainder i ≤ D.sc.n := fun i =>
      (Nat.sub_le _ _).trans (((D.amf_construction α).anti (Nat.zero_le i)).trans (D.construction_degree_le α))
    have hf : ∀ i, (combine_valuations D.σ (D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)) ((D.amf_construction α).truncated_function_extension (D.iA α)) τ').f i ≤
        s.n := by
      intro i
      rw [hn, term_cnqtmq]
      have := h_bundle_exists i
      simp only [combine_valuations, Parameters.interval_indicator_function, flat_sequence.truncated_function_extension]
      split_ifs <;> omega
    refine hF w τ' s D.g hWs h_q_2 transcendence_linear_dependence_from_unique_derivation h_tendsto_5 h_beta_inv_le_tau _ (D.M α) (additive_combinatorics_sieve.CoefficientData.S_is _ hf)
      (additive_combinatorics_sieve.CoefficientData.evaluation_bound_under_condition _) (additive_combinatorics_sieve.CoefficientData.S_bounded_by_one _)
      (by rw [hY, iY, hn, term_cnqtmq, hT]; exact (dominated_by_2 α).1) (by rw [hT]; exact (dominated_by_2 α).2.2)
  exact ⟨approx_condition, JB, fun α => (hb_component α).some, fun α τ' => (filtered_submodule_zero α τ').some, comap_eq_p, hJB⟩

end field_section_construction
end additive_combinatorics_sieve.Field.field_galois_approximation
