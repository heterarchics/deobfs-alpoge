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
public import Proofs.zeta_approximation_smoothness
public import Proofs.ceiling_shift_cone
public import Proofs.power_bound_estimates


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.iterative_approximation_estimates.asymptotic_covering_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter

theorem asymptotic_bound_existence_asymptotic_covering_bound (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ),
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R →
    ∀ (W : ℕ) [NeZero W], (16 / ε) ^ m * sc.T ^ c ≤ W → W ≤ N →
    ∃ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc W ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η), ∀ α, approximation_structure_zmod_equidistribution_main (ζ α) := by
  obtain ⟨mod_Mprime_lift, hC⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.main_theorem_zeta_smoothness hH
  refine ⟨mod_Mprime_lift, fun ce hce => ⟨max mod_Mprime_lift 2, fun C c hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS W _ hW h_size_component_2
  have h_witness_62 : mod_Mprime_lift ≤ c := le_trans (le_max_left _ _) hc
  have norm_inv_two_complex_le_one : 2 ≤ c := le_trans (le_max_right _ _) hc
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have theta_sq_le : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound norm_inv_two_complex_le_one).trans hS.theta_c_le_t
  have h_scaled_bound_le_threshold : Θ ≤ sc.T / 4 := by nlinarith
  have cumulative_implication : (4 : ℝ) ≤ sc.T := by nlinarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hε0 : 0 < ε := hS.ε_pos
  obtain ⟨-, -, h_bound_122, -⟩ := hS.wide
  have one_le_exp_beta : (1 : ℝ) ≤ (make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have beta_in_t : (1 : ℝ) ≤ (make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β * sc.T :=
    one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have he : sc.e ≤ (sc.T ^ mod_Mprime_lift)⁻¹ := by
    rw [hS.transcendental_adjoin_dedekind_finite.minimal_poly_degree_equals_height]
    exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx hce)
  have hG : ((make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound).β * sc.T) ^ mod_Mprime_lift ≤ sc.G :=
    (pow_le_pow_right₀ beta_in_t h_witness_62).trans hS.h_decay_bound_8
  have h_ratio_bound_7 : (1 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε0]; linarith [hS.epsilon_upper_bound_one_over_hundred]
  have quadratic_form_real_part_nonnegativity : ⌊4 / ε⌋₊ ≠ 0 := (Nat.floor_pos.2 h_ratio_bound_7).ne'
  obtain ⟨q₀, hq₀, prime_lt_two_mul, prime_lt_two_mul_2⟩ := Nat.exists_prime_lt_and_le_two_mul _ quadratic_form_real_part_nonnegativity
  have h_q0_lower_bound : 4 / ε ≤ q₀ := by
    have h1 := Nat.lt_floor_add_one (4 / ε)
    have h2 : ((⌊4 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast prime_lt_two_mul
    linarith
  have q0_le_bound : (q₀ : ℝ) ≤ 8 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * (⌊4 / ε⌋₊ : ℝ) := by exact_mod_cast prime_lt_two_mul_2
    have h2 : (⌊4 / ε⌋₊ : ℝ) ≤ 4 / ε := Nat.floor_le (by linarith)
    have h3 : 8 / ε = 2 * (4 / ε) := by ring
    linarith
  have z_sub_x_ne_zero : 8 / ε ≤ 8 * Θ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.h_inv_eps_le_theta (by norm_num)
  have theta_le_sc : Θ ≤ sc.T / 100 := by nlinarith
  have mem_iunion_witness : (q₀ : ℝ) ≤ sc.T := by linarith
  have pow_k_eq_16 : (q₀ : ℝ) ≤ 16 / ε :=
    q0_le_bound.trans ((div_le_div_iff_of_pos_right hε0).2 (by norm_num))
  have exp_nilpotent_intertiner : Real.exp (((kl + uniform_zero_bound : ℕ) : ℝ) * η) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) := by
    have h1 := ceiling_shift_cone_bounds.exp_of_ceiling_sum_bound hS.hη hS.eta_bound hε0 hS.epsilon_upper_bound_one_over_hundred hS.lattice_param_eq hS.perm_commutes_with_indexing
    have h2 : (3 : ℝ) / 4 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) cumulative_implication
      linarith
    have h3 : 3 / ε = 4 / ε * (3 / 4) := by ring
    have h4 : 4 / ε * (3 / 4) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
      mul_le_mul h_q0_lower_bound h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hqW : (q₀ : ℝ) ^ m * sc.T ^ mod_Mprime_lift ≤ W := by
    have h1 : (q₀ : ℝ) ^ m ≤ (16 / ε) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) pow_k_eq_16 m
    have h2 : sc.T ^ mod_Mprime_lift ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx h_witness_62
    calc (q₀ : ℝ) ^ m * sc.T ^ mod_Mprime_lift ≤ (16 / ε) ^ m * sc.T ^ c :=
          mul_le_mul h1 h2 (pow_pos valuation_subring_integral _).le (pow_pos (div_pos (by norm_num) hε0) _).le
      _ ≤ W := hW
  have h_2l_le_w : Real.log W ≤ sc.T / 4 := by
    have implies_sum_bounds : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne W)
    have h1 : Real.log W ≤ Real.log N := Real.log_le_log (by linarith) (by exact_mod_cast h_size_component_2)
    linarith [hS.lattice_norm_exp_bound]
  have key : ∀ α : is_norm_on_R2 κ m, ∃ ζ : structure_with_cell_distance_bound w sc W ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η), approximation_structure_zmod_equidistribution_main ζ := by
    intro α
    obtain ⟨hon, hst, hle, -⟩ :=
      ceiling_shift_cone_bounds.cone_element_properties_ceiling_shift_cone_bounds hS.hh hS.hη hS.eta_bound hε0 hS.epsilon_upper_bound_one_over_hundred hS.m_pos hS.lattice_param_eq hS.perm_commutes_with_indexing (α.2 : ℕ)
    refine hC w sc (make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound) ⟨⟨he, hS.h_decay_bound_5⟩, additive_combinatorics_sieve.power_and_inverse_bounds.downward_closing hS.wide h_witness_62⟩ hG
      q₀ hq₀ mem_iunion_witness 0 (kl + uniform_zero_bound) (zero_add _).le exp_nilpotent_intertiner _ m hS.m_leq_D_n hst hle hon ?_ W hqW h_2l_le_w
    intro j μ kernel_nonzero_2
    by_contra hno
    apply kernel_nonzero_2
    refine hon.2 j μ fun i hi hμ => hno ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, ?_⟩, hμ⟩
    rw [zero_add]; exact hi
  choose ζ hζ using key
  exact ⟨ζ, hζ⟩

end spectral_character_approximation.Base.iterative_approximation_estimates.asymptotic_covering_bound
