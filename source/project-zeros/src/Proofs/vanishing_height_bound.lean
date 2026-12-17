module

public import Proofs.component_vector_construction
public import Proofs.approximation_error_bound
public import Proofs.exponential_interval_sieve_2
public import Proofs.log_growth_threshold
public import Proofs.large_param_existence_2
public import Proofs.independence_sieve_construction
public import Proofs.combined_jacobian_construction
public import Proofs.covering_contraction
public import Proofs.power_inequality_bounds
public import Proofs.exceptional_set_cone
public import Proofs.unit_lift_group_equivariance

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open rational_approximation_existence_2.power_and_error_term_bounds

namespace rational_approximation_existence_2.vanishing_and_height_bound_2


set_option maxHeartbeats 800000 in
theorem vanishing_and_height_bound (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
    ∀ bi : Fin tendsto_to_zero_transverse_tendsto.I × Fin R.chain_module_at_index,
      (haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2; R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi))) tendsto_to_zero_transverse_tendsto.q (X (.inr bi))).step_mean = 0 ∧
      tendsto_to_zero_transverse_tendsto.w.approximation_sequence (haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2; R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi))) tendsto_to_zero_transverse_tendsto.q (X (.inr bi)))
        (tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH + 1))) (tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 70))) (tendsto_to_zero_transverse_tendsto.x ^ (-(2 * a + 20))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  obtain ⟨cG, hG⟩ := exponential_interval_and_sieve_properties.existence_of_bounded_element_exponential_interval_and_sieve_properties (L := L) β₀ A a K₀ Q cH
  obtain ⟨vec_to_int, left_kernel_of_one_minus_eps⟩ := log_bound_and_embedding_existence.galois_field_nonempty_embedding hH β₀ A a K₀ Q cH
  refine ⟨max cF (max cG vec_to_int), fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨j_invariant_formula_sigma_embedding_derivations, local_system_index_fintype⟩ := hF threshold_n (le_trans (le_max_left _ _) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨g_elem, ideal_restriction⟩ := hG threshold_n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨h_mem_11, h_l_times_q_pow⟩ := left_kernel_of_one_minus_eps threshold_n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max j_invariant_formula_sigma_embedding_derivations g_elem) (max h_mem_11 (100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun tendsto_to_zero_transverse_tendsto R hx X full_theorem_hypotheses_bundle h_encard_le bi => ?_⟩
  have := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have hxF : j_invariant_formula_sigma_embedding_derivations ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_g_def : g_elem ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxJ : h_mem_11 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxd : 100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ tendsto_to_zero_transverse_tendsto.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  rw [← hd] at hxd
  obtain ⟨-, -, -, h_main_2, h_sieve_bound_4, -⟩ := local_system_index_fintype tendsto_to_zero_transverse_tendsto R hxF
  obtain ⟨g, -, -, -, -, h_main_implication_2⟩ := ideal_restriction tendsto_to_zero_transverse_tendsto R h_g_def bi
  have J := fun τ => (h_l_times_q_pow tendsto_to_zero_transverse_tendsto R hxJ bi τ).some
  have h_det_unit : uniform_random_variable (X (.inr bi)) := R.X_k_satisfies_independence_sieve_construction h_encard_le (.inr bi)
  have term_tbjopz : 1 ≤ d := by rw [hd]; exact Fintype.card_pos
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast term_tbjopz
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hdx : 8 * (d : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have ha : 0 ≤ a := R.a_nonneg
  have hD1 : (1 : ℝ) ≤ Fintype.card tendsto_to_zero_transverse_tendsto.w.D := by exact_mod_cast tendsto_to_zero_transverse_tendsto.w.card_D_at_least_one
  have card_d_le_bound : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only := tendsto_to_zero_transverse_tendsto.w.card_D_le_bound
  have h_supported_by_k_2 : 1 ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only := hD1.trans card_d_le_bound
  have h_height_bound_23 : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have log_support_bound : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ≤ tendsto_to_zero_transverse_tendsto.x := by
    have h1 : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ^ 10 := le_self_pow₀ h_supported_by_k_2 (by norm_num)
    have h2 := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.bound_le_S
    linarith
  have rep_zero_witness : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := card_d_le_bound.trans log_support_bound
  have z_lower_bound_2 : 100 ≤ R.Z := R.lower_bound_z
  have jac_det_field : 1 ≤ R.Z := by linarith
  have hh : R.Z ^ 100 ≤ tendsto_to_zero_transverse_tendsto.h := (pow_le_pow_right₀ jac_det_field (by omega)).trans R.sieve_height_bound
  have norm_le_one_2 : 1 ≤ tendsto_to_zero_transverse_tendsto.h := (one_le_pow₀ jac_det_field).trans hh
  have hc1 : 1 ≤ c := R.c_h_lower_bound.trans R.ch_le_c
  have h_sc_lower_bound : 100 ≤ tendsto_to_zero_transverse_tendsto.sc.T := tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound
  have one_le_ht : 1 ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 (by linarith)
  have h_valuation_bound_19 : tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T ≤ tendsto_to_zero_transverse_tendsto.sc.G := (le_self_pow₀ one_le_ht (by omega)).trans tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.threshold_bound_5
  have h_log_le_sub_one : tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T ≤ tendsto_to_zero_transverse_tendsto.sc.lo := (le_self_pow₀ one_le_ht (by omega)).trans tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.lower_endpoint_bound
  have one_le_lambda : 1 ≤ tendsto_to_zero_transverse_tendsto.sc.ω.Λ := (one_le_pow₀ one_le_ht).trans tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.scale_bound
  have h_q0_ge_one : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
  have hxp : 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have x_pow_le_r : tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_q0_ge_one
    calc tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (by linarith) h1
      _ ≤ R.Z := R.z_upper_bound
  have h_is_integral_14 : tendsto_to_zero_transverse_tendsto.x ≤ R.Z := by
    have : tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by
      conv_lhs => rw [← Real.rpow_one tendsto_to_zero_transverse_tendsto.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  have nonneg_eight_m0 : 0 ≤ 4 * (a + 30) := by linarith
  have h_theta : tendsto_to_zero_transverse_tendsto.x ^ (10 * a + 70) ≤ R.Z ^ 3 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (power_mul_le_pow_mul hx1 nonneg_eight_m0 x_pow_le_r 3)
  have lam_pow_bound : tendsto_to_zero_transverse_tendsto.x ^ (20 * (a + 12)) ≤ R.Z ^ 5 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (power_mul_le_pow_mul hx1 nonneg_eight_m0 x_pow_le_r 5)
  have hP2 : tendsto_to_zero_transverse_tendsto.x ^ (8 * a + 240) ≤ R.Z ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (power_mul_le_pow_mul hx1 nonneg_eight_m0 x_pow_le_r 2)
  have closure_bound_2 : tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH) ≤ R.q₀ :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans R.analytic_closure_bound
  have h_q0_le_z_2 : (R.q₀ : ℝ) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      le_self_pow₀ h_q0_ge_one (by have := Fintype.card_pos (α := L ≃ₐ[ℚ] L); omega)
    calc (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := h1
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) hxp
      _ ≤ R.Z := R.z_upper_bound
  have h_r0_le_z : tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH) ≤ R.Z := closure_bound_2.trans h_q0_le_z_2
  have h_r0_lower_bound : 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH) :=
    Real.one_le_rpow hx1 (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have valuation_bound_9 : 100 ≤ R.sc'.T := R.sc'.sc_T_lower_bound
  have h_prod_measure : 0 < R.sc'.T := by linarith
  have h_case : 1 ≤ scalar_multiple_of_set_sequence := by
    rcases Nat.eq_zero_or_pos scalar_multiple_of_set_sequence with h0 | h0
    · have key : ∀ k : ℕ, k = 0 → R.Z ^ k = 1 := fun k hk => by rw [hk, pow_zero]
      have h := R.sc'.sc_T_lower_bound
      have h2 : R.sc'.T = 1 := R.t_eq_z_pow.trans (key scalar_multiple_of_set_sequence h0)
      linarith
    · exact h0
  have z_le_sct : R.Z ≤ R.sc'.T := by rw [R.t_eq_z_pow]; exact le_self_pow₀ jac_det_field (by omega)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = R.sc'.T⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have h_mul_le_26 : s * R.sc'.T = 1 := by rw [hs]; exact inv_mul_cancel₀ h_prod_measure.ne'
  have hs1 : s ≤ 1 / 100 := by rw [hs, one_div]; exact inv_anti₀ (by norm_num) valuation_bound_9
  have h_degree_bound_19 : R.sc'.e ≤ s := by rw [hs, ← one_div]; exact R.sc'.linear_log_cubic_bound
  have h_tendsto_5 : R.sc'.τ ≤ s ^ 8 := by
    have h1 : R.sc'.e / R.sc'.T ≤ s ^ 2 := by
      rw [div_eq_mul_inv, ← hs, sq]; exact mul_le_mul_of_nonneg_right h_degree_bound_19 hs0.le
    have h2 : 0 ≤ R.sc'.e / R.sc'.T := div_nonneg R.sc'.chain_edge_lengths_positive.le h_prod_measure.le
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.tau_le_bound_2
      _ ≤ (s ^ 2) ^ 4 := pow_le_pow_left₀ h2 h1 4
      _ = s ^ 8 := by rw [← pow_mul]
  have third_component_4 : additive_combinatorics_sieve.entropy_growth_bound (2 * R.sc'.τ) R.sc'.T ≤ 4 * s ^ 2 :=
    error_term_bound_under_constraints R.sc'.tau_positive_2.le hs0 hs1 h_mul_le_26 h_tendsto_5
  have h_idempotent_approx : R.sc'.e ≤ s ^ 4 := by
    rw [R.e'_eq, hs, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) R.nat_matrix_to_real_2)
  have h_ramification_tower : R.sc'.e * R.sc'.T ^ 2 ≤ s ^ 2 := by
    have h : s ^ 4 * R.sc'.T ^ 2 = s ^ 2 := by
      calc s ^ 4 * R.sc'.T ^ 2 = s ^ 2 * (s * R.sc'.T) ^ 2 := by ring
        _ = s ^ 2 := by rw [h_mul_le_26]; ring
    rw [← h]; exact mul_le_mul_of_nonneg_right h_idempotent_approx (by positivity)
  have pfaffian_as_determinant_of_submatrix : s ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ (-(8 * a + 240)) := by
    rw [Real.rpow_neg hx0.le, hs, inv_pow]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) (hP2.trans (pow_le_pow_left₀ (by linarith) z_le_sct 2))
  have hn : tendsto_to_zero_transverse_tendsto.sc.n ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by
    have h_log_nonneg_26 : 1 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by
      rw [Real.le_log_iff_exp_le hx0]
      have := Real.exp_one_lt_d9
      linarith
    have h1 : tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := le_mul_of_one_le_right hx0.le (one_le_pow₀ h_log_nonneg_26)
    rw [tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.n_eq]
    exact Nat.ceil_mono h1
  have h_lo_le_tau : R.sc'.lo⁻¹ ≤ R.sc'.τ := by
    have beta_ne_zero : 0 < R.params_x.β := by
      refine lt_of_lt_of_le ?_ R.beta_bound_2
      have : 0 < (R.q₀ : ℝ) := by linarith
      positivity
    have hxq : tendsto_to_zero_transverse_tendsto.x ≤ (R.q₀ : ℝ) ^ 2 := by
      have h1 : tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH + 10 * (a + 8)) := by
        conv_lhs => rw [← Real.rpow_one tendsto_to_zero_transverse_tendsto.x]
        exact Real.rpow_le_rpow_of_exponent_le hx1
          (by have := mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (Nat.cast_nonneg (α := ℝ) cH); linarith)
      exact h1.trans (R.analytic_closure_bound.trans (le_self_pow₀ h_q0_ge_one (by norm_num)))
    have term_rcuemq : R.params_x.β ≤ R.sc'.lo := by
      rw [R.h_lo_eq]
      have norm_inv_two_rat_le_one : 0 < (R.q₀ : ℝ) ^ 2 := by positivity
      have h1 : tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x / (R.q₀ : ℝ) ^ 2 ≤ tendsto_to_zero_transverse_tendsto.h := by
        rw [div_le_iff₀ norm_inv_two_rat_le_one]; nlinarith
      have h2 : tendsto_to_zero_transverse_tendsto.h ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
      linarith [R.beta_upper_bound]
    exact (inv_anti₀ beta_ne_zero term_rcuemq).trans R.full_approx_field_sieve.1.1.2
  have apply_extension : ∀ P ∈ R.sc'.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : product_finite_type → ZMod ((P : ℕ) ^ tendsto_to_zero_transverse_tendsto.sc.n),
      tendsto_to_zero_transverse_tendsto.w.good_reduction_condition_field_sieve_construction P tendsto_to_zero_transverse_tendsto.sc.n R.sc'.τ E (tendsto_to_zero_transverse_tendsto.w.twisted_module_map τ (X (.inr bi))) := by
    intro P hP τ
    have : NeZero ((P : ℕ) ^ tendsto_to_zero_transverse_tendsto.sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_weighted_homog_sum : P ∈ tendsto_to_zero_transverse_tendsto.w.multiplicative_submultiplicative := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.field_sieve_condition.2.1 (by rw [← R.omega_eq_2]; exact hP)
    have h_diag : (P : ℝ) ≤ R.sc'.Y := (R.sc'.scaled_component_has P hP).2
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have h_r_bound_le_qy : 1 ≤ R.sc'.Y := hP1.trans h_diag
    have h_lo_le_one : 1 ≤ R.sc'.lo := by rw [R.h_lo_eq]; linarith
    have h_find_spec : ((P : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n) * R.sc'.lo ≤ tendsto_to_zero_transverse_tendsto.q :=
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith) h_diag _).trans (pow_le_pow_right₀ h_r_bound_le_qy hn))
        (by linarith)).trans h_sieve_bound_4.1
    have commuting_prod_ne_zero : 0 ≤ (P : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n := by positivity
    have hm : (P : ℕ) ^ tendsto_to_zero_transverse_tendsto.sc.n ≤ tendsto_to_zero_transverse_tendsto.q := by
      have h : ((P : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n) ≤ tendsto_to_zero_transverse_tendsto.q := (le_mul_of_one_le_right commuting_prod_ne_zero h_lo_le_one).trans h_find_spec
      exact_mod_cast h
    obtain ⟨E, trunc_error_bound, h_coord_pair⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.independent_mod_reduction tendsto_to_zero_transverse_tendsto.w (β := τ) (σ := Unit) (q := fun _ => tendsto_to_zero_transverse_tendsto.q)
      (X := fun _ => X (.inr bi)) (additive_combinatorics_sieve.Field.field_galois_approximation.local_map_group_equivariance.unit_domain_lift h_det_unit) h_weighted_homog_sum (n := tendsto_to_zero_transverse_tendsto.sc.n) (fun _ => hm)
    refine ⟨E (), (indep_pi_iff.mp trunc_error_bound).1 (), (h_coord_pair ()).trans ?_⟩
    have zero_character_bounded_denominator : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne tendsto_to_zero_transverse_tendsto.q)
    show (((P : ℕ) ^ tendsto_to_zero_transverse_tendsto.sc.n : ℕ) : ℝ) / (tendsto_to_zero_transverse_tendsto.q : ℝ) ≤ R.sc'.τ
    rw [div_le_iff₀ zero_character_bounded_denominator]
    push_cast
    have h_lo_nonneg_2 : 0 < R.sc'.lo := by linarith
    calc (P : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n = (P : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * R.sc'.lo * R.sc'.lo⁻¹ := by field_simp
      _ ≤ tendsto_to_zero_transverse_tendsto.q * R.sc'.lo⁻¹ := mul_le_mul_of_nonneg_right h_find_spec (inv_nonneg.2 h_lo_nonneg_2.le)
      _ ≤ tendsto_to_zero_transverse_tendsto.q * R.sc'.τ := mul_le_mul_of_nonneg_left h_lo_le_tau zero_character_bounded_denominator.le
      _ = R.sc'.τ * tendsto_to_zero_transverse_tendsto.q := mul_comm _ _
  have h_e0_pos : 0 < tendsto_to_zero_transverse_tendsto.x ^ (-(20 * (a + 12))) := Real.rpow_pos_of_pos hx0 _
  have h_one_le_half_div : tendsto_to_zero_transverse_tendsto.x ^ (-(20 * (a + 12))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hx2 : tendsto_to_zero_transverse_tendsto.x ^ (-2 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 2)⁻¹ := by rw [Real.rpow_neg hx0.le, Real.rpow_two]
  have hε : tendsto_to_zero_transverse_tendsto.x ^ (-(20 * (a + 12))) ≤ 1 / (20 * Fintype.card tendsto_to_zero_transverse_tendsto.w.D) := by
    have h1 : tendsto_to_zero_transverse_tendsto.x ^ (-(20 * (a + 12))) ≤ tendsto_to_zero_transverse_tendsto.x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [hx2] at h1
    rw [le_div_iff₀ (by positivity)]
    have h2 : 20 * (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (20 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x by linarith) hx0.le
      rw [sq]; linarith
    calc tendsto_to_zero_transverse_tendsto.x ^ (-(20 * (a + 12))) * (20 * Fintype.card tendsto_to_zero_transverse_tendsto.w.D) ≤ (tendsto_to_zero_transverse_tendsto.x ^ 2)⁻¹ * tendsto_to_zero_transverse_tendsto.x ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h_submodule_pow_le : tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * ((cH : ℝ) + 1)) ≤ tendsto_to_zero_transverse_tendsto.sc.T := by
    have h := R.power_bound_16
    rw [← Real.rpow_mul_natCast hx0.le] at h
    push_cast at h
    exact h
  have h_size_bound_5 : tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH) ≤ max R.sc'.G tendsto_to_zero_transverse_tendsto.sc.G :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [ha])).trans (h_submodule_pow_le.trans (tendsto_to_zero_transverse_tendsto.sc.t_upper_bound.trans (le_max_right _ _)))
  have h_extra_bound_3 : tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 79)) ≤ max R.sc'.G tendsto_to_zero_transverse_tendsto.sc.G := by
    have h1 : tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 79)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h2 : tendsto_to_zero_transverse_tendsto.h ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
    have h3 : tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 79)) ≤ tendsto_to_zero_transverse_tendsto.h := mul_le_of_le_one_right (by linarith) h1
    exact h3.trans (h2.trans (h_valuation_bound_19.trans (le_max_right _ _)))
  have h_lambda_nonneg_2 : (max R.sc'.G tendsto_to_zero_transverse_tendsto.sc.G / R.sc'.e) ^ 20 ≤ R.sc'.ω.Λ := by
    rcases le_total R.sc'.G tendsto_to_zero_transverse_tendsto.sc.G with h | h
    · rw [max_eq_right h, R.omega_eq_2]
      have hee : tendsto_to_zero_transverse_tendsto.sc.e ≤ R.sc'.e :=
        R.linear_log_cubic_bound.trans (div_le_self R.sc'.chain_edge_lengths_positive.le (one_le_pow₀ (by linarith)))
      have h_min_spec : 0 ≤ tendsto_to_zero_transverse_tendsto.sc.G := by linarith [tendsto_to_zero_transverse_tendsto.sc.t_upper_bound]
      calc (tendsto_to_zero_transverse_tendsto.sc.G / R.sc'.e) ^ 20 ≤ (tendsto_to_zero_transverse_tendsto.sc.G / tendsto_to_zero_transverse_tendsto.sc.e) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg h_min_spec R.sc'.chain_edge_lengths_positive.le) (div_le_div_of_nonneg_left h_min_spec tendsto_to_zero_transverse_tendsto.sc.chain_edge_lengths_positive hee) 20
        _ ≤ tendsto_to_zero_transverse_tendsto.sc.ω.Λ := tendsto_to_zero_transverse_tendsto.sc.scale_bound
    · rw [max_eq_left h]; exact R.sc'.scale_bound
  have hdist := approximation_error_bound_2.approximation_error_bound_approximation_error_bound_3 R.ℛ (by have := R.nat_matrix_to_real_2; omega) (h_main_2 (.inr bi)) h_sieve_bound_4 hn J
    (fun τ => (h_main_implication_2 τ).1) h_one_le_half_div (le_max_left R.sc'.G tendsto_to_zero_transverse_tendsto.sc.G) h_lambda_nonneg_2 h_size_bound_5 h_extra_bound_3 hε h_det_unit apply_extension
  have h_bound_expr_2 : ∀ K : ℝ, K / (max 1 K) ^ 3 ≤ tendsto_to_zero_transverse_tendsto.sc.ω.Λ := fun K => by
    have h1 : (1 : ℝ) ≤ max 1 K := le_max_left _ _
    have h2 : K ≤ (max 1 K) ^ 3 := (le_max_right _ _).trans (le_self_pow₀ h1 (by norm_num))
    exact (div_le_one_of_le₀ h2 (by positivity)).trans one_le_lambda
  obtain ⟨hsum, -⟩ := tendsto_to_zero_transverse_tendsto.w.approximate_linear_combination_bound (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := d)
    (by rw [hd, Finset.card_univ]) term_tbjopz (fun τ => (J τ).Y (X (.inr bi))) (fun _ => (1 : ℝ≥0)) tendsto_to_zero_transverse_tendsto.sc.ω
    tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.field_sieve_condition.2.1 (R₀ := tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH)) (B₀ := tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x ^ (-(10 * a + 79)))
    (e₀ := tendsto_to_zero_transverse_tendsto.x ^ (-(20 * (a + 12)))) (S := d * (tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH) + 2))
    (fun τ _ => is_nonpositive_on_special_set.step_mean ((J τ).apply_satisfies _ h_det_unit)) (fun τ _ => (J τ).approx _ h_det_unit) (fun _ _ => le_rfl)
    h_r0_lower_bound (mul_nonneg (by linarith) (Real.rpow_nonneg hx0.le _)) h_e0_pos h_one_le_half_div
    (lt_of_lt_of_le one_pos (le_max_left _ _)) rfl (h_bound_expr_2 _)
  simp only [one_smul] at hsum
  have happ := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_sequence.perturbation tendsto_to_zero_transverse_tendsto.w hsum hdist
  refine ⟨is_nonpositive_on_special_set.step_mean (R.ℛ.apply_satisfies (X (.inr bi)) (h_main_2 (.inr bi)) h_sieve_bound_4 h_det_unit),
    additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono tendsto_to_zero_transverse_tendsto.w happ ?_ ?_ ?_⟩
  · exact sqrt_power_bound hx1 ha (Nat.cast_nonneg _) (by linarith) hdx
  · exact log_product_le_pow hx1 ha moller_column_decomposition hdx z_lower_bound_2 hh h_is_integral_14 (by linarith) (log_support_bound.trans h_is_integral_14) h_r0_lower_bound h_r0_le_z h_theta lam_pow_bound
  · exact composite_power_inequality (by linarith) ha (by linarith) (by linarith) rep_zero_witness (Real.sqrt_nonneg _) third_component_4 h_ramification_tower pfaffian_as_determinant_of_submatrix

end rational_approximation_existence_2.vanishing_and_height_bound_2

end spectral_character_approximation
