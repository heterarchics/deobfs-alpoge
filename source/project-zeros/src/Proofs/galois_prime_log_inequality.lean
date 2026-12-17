module
public import Proofs.galois_sieve_log_bound
public import Proofs.galois_prime_enumeration
public import Proofs.galois_field_nonempty
public import Proofs.sieve_upper_bound
public import Proofs.prime_sum_sieve_bounds
public import Proofs.sieve_parameter_bounds_5
public import Proofs.prime_sum_log_bound_2

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant additive_combinatorics_sieve.Field additive_combinatorics_sieve.filtration_index_bounds additive_combinatorics_sieve.Field.field_galois_approximation.sieve_parameter_bounds

set_option maxHeartbeats 800000 in
theorem prime_sum_log_inequality_field_galois_approximation (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : uniform_nonempty_property L)
    (h_span_ideal : galois_field_decomposition_property L) (hC : main_approximation_property_field_galois_approximation L) (hR : local_uniqueness_property L) (h_aux_construction_prop : auxiliary_construction_property_field_galois_approximation L) :
    ∃ c c' pi_form_sum cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (m : ℕ) (q₀ : Nat.Primes)
      (P : field_construction_data_field_galois_approximation_2 w c c' pi_form_sum cH m q₀) (σ : L ≃ₐ[ℚ] L),
      ∑ p ∈ Finset.Iic ⌊((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, arith_frob_density L σ p * Real.log p *
          (integrated_cutoff_function ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            integrated_cutoff_function (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * Real.log q₀ + C * P.ℓ ^ (2 * c + 8) / m := by
  obtain ⟨c, c', hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := h_span_ideal
  obtain ⟨pi_form_sum, hineq⟩ := main_inequality_with_sieve_weights L hH hC hR h_aux_construction_prop
  obtain ⟨cH, h_move_eq_2⟩ := existence_of_bound_c_for L hH
  refine ⟨c, c', pi_form_sum, cH, hc, 10 ^ 7 * ((c : ℝ) + pi_form_sum + 1) ^ 2, fun w m q₀ P σ => ?_⟩
  obtain ⟨k, r, amf_construction, iA, exponential_map_definition, F, infinite_place_coefficient_data, transition_matrix_existence, hkle, h_kappa_mul_lo, h_kappa_le_2, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h_analytic_on_nhd, h1, h0, h_compat, h_measurable_5, h_norm_bound_9, hFa, h_monotone_f,
    chi_in_weighted_set, hsum, hn, h_mul_le_mul_17⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat w m P.ℓ P.sc P.sc₁ P.g P.Lp P.c_le_m P.ell_ge_two P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.Y_sandwich_bound P.full_approximation_property P.bound_le_S P.h_log_bound_2 P.ell_le_m P.ell_pow_le_m P.eta_bound_7 P.exp_bound_2 P.exp_growth_bound
    P.m_pow_le_t
  clear nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have exponential_inverse_for_level_two : (2 : ℝ) ≤ m := P.ell_ge_two.trans P.ell_le_m
  have hm0 : (0 : ℝ) < m := by linarith only [exponential_inverse_for_level_two]
  have hβ := P.g.beta_pos_x
  have hη := P.g.h_eta_pos_4
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have unitary_inverse_product : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have finrank_pos_2 : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  have moller_column_decomposition : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast finrank_pos_2
  obtain ⟨jac_det_field, h_four_z_le_t, hZT, h_log_bound_166, q_le_exp_z, -, -, h_exp_bound_29, opaque_proposition_trivial_proof, -, h_applied_8, h_quasi_compact, h_module_conversion, card_log_rho_bound, h_norm_sq_pos, -, h_mem_cast, h_mem_adjoin,
    k_eta_bound_2, obtain_decomp, hlq, spec_map_comp_eq, hY⟩ := field_sieve_parameter_bounds P hc
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with h_degree_bound_27
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with coord_i_le_k_sq
  have vr_ge_two : 2 ≤ vr := P.exp_lower_bound_2
  set j₀ := β * vr with sieve_bound
  set wd := j₀ * (m : ℝ) ^ c with h_wd_eq
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with one_point_weighted_sum_probabilistic_independence_bounds
  have h_nonneg_val : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  have valuation_subring_integral : 100 ≤ T := P.sc.sc_T_lower_bound
  have h_card_pow_le : (4 * Z) ^ Fintype.card w.D ≤ T := P.cardinality_bound_2
  have h_step_top : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.exp_growth_bound
  have cubic_bound_6 : 32 * (c : ℝ) * m ≤ Z := P.galois_approx_bound
  have : NeZero P.rho_image_in_ball_2 := ⟨by omega⟩
  have log_rho_nonneg : 0 ≤ Real.log (P.rho_image_in_ball_2 : ℝ) := Real.log_nonneg (by exact_mod_cast h_module_conversion)
  obtain ⟨int_vec_to_rat, hgq⟩ : ∃ int_vec_to_rat : ℕ → ℕ, ∀ n, int_vec_to_rat n + 1 = P.bounding_function_computation_height_and_lattice_definitions n :=
    ⟨fun n => P.bounding_function_computation_height_and_lattice_definitions n - 1, fun n => Nat.sub_add_cancel (P.height_pos_2 n)⟩
  have h_g_le_n_3 : ∀ n, (↑(int_vec_to_rat n) + 1 : ℝ) = (P.bounding_function_computation_height_and_lattice_definitions n : ℝ) := fun n => by rw [← hgq]; push_cast; ring
  obtain ⟨h_nonvanishing_5, hermitian_matrix_eq, supported_by_k_3⟩ := sieve_level_relations_and_log_bounds P hc
  have height_log_bound : ∀ n ≤ 2 * m, (Fintype.card w.D : ℝ) * Real.log ((int_vec_to_rat n + 1 : ℕ) : ℝ) ≤ T := by
    intro n hn
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)) card_log_rho_bound
    rw [hgq]; exact_mod_cast h_quasi_compact n hn
  have field_setup_instance : w.scaled_approximation_condition_field_sieve_construction cH P.sc₁ P.g P.T' := by
    have h := P.field_setup; unfold main_construction_data_additive_combinatorics_sieve.scaled_approximation_condition_field_sieve_construction integral_section_main at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have comap_eq_p : ∀ α, Nonempty (w.field_sieve_data P.sc₁ 1 (int_vec_to_rat (amf_construction α).n + 1) (P.g.interval_indicator_sum (iA α) (exponential_map_definition α))) := by
    intro α
    have hb := homogeneous_poly_eval_bound_galois_valuation_analytic_structure α
    rw [← P.g.eq_additive_combinatorics_sieve_3 hb.2.2.2.2.2]
    refine h_move_eq_2 w 1 P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.t_le_t_prime) (by rw [P.e₁]; exact P.inverse_t_bound) field_setup_instance
      (by rw [P.G₁]; exact P.beta_t_pow_bound) (by rw [P.τ₁]; exact P.tau_bound) (by rw [P.τ₁]; exact P.beta_inv_bound) _ _
      (CoefficientData.S_is _ (fun i => ?_)) (CoefficientData.evaluation_bound_under_condition _) (CoefficientData.S_bounded_by_one _) ?_ ?_
    · rw [P.n₁]; unfold Parameters.interval_indicator_function; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; exact P.sieve_upper_bound_3 _ hb.2.2.1
    · rw [P.T₁]; exact height_log_bound _ hb.2.2.1
  have hJB : ∀ α, Nonempty (w.field_sieve_data P.sc σ P.rho_image_in_ball_2 ((amf_construction α).truncated_indicator_sum (iA α))) := by
    intro α
    have hb := homogeneous_poly_eval_bound_galois_valuation_analytic_structure α
    rw [← (amf_construction α).t_eq_t (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine h_move_eq_2 w σ P.sc P.g P.T' P.t_le_t_prime P.inverse_t_bound P.field_setup P.beta_t_pow_bound P.tau_bound P.beta_inv_bound _ _
      (CoefficientData.S_is _ (fun i => ?_)) (CoefficientData.evaluation_bound_under_condition _) (CoefficientData.S_bounded_by_one _) ?_ card_log_rho_bound
    · rw [P.n_eq]; unfold flat_sequence.truncated_function_extension flat_sequence.min_remainder; dsimp only
      have := (amf_construction α).anti (Nat.zero_le i); have := hb.2.2.1; unfold flat_sequence.n at *; split_ifs <;> omega
    · rw [P.n_eq]; exact P.parameter_upper_bound
  have approx_condition := fun α => (comap_eq_p α).some
  have JB := fun α => (hJB α).some
  obtain ⟨shift_span_pair_third, theta_in_nonunits⟩ := h_mul_le_mul_17 1 σ P.rho_image_in_ball_2 int_vec_to_rat P.bound_le_q_pow_k P.log_bound_19
    (fun α => by
      have hb := homogeneous_poly_eval_bound_galois_valuation_analytic_structure α
      obtain ⟨hA1, hA2⟩ := P.h_sieve_bound_8 (amf_construction α).n hb.2.2.1
      refine ⟨by rw [h_g_le_n_3]; exact hA1, ?_, by rw [h_g_le_n_3]; exact hA2⟩
      rw [hgq]; exact h_quasi_compact _ hb.2.2.1) approx_condition JB
  have htA : ∀ α, exponential_map_definition α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (exponential_map_definition α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := h_analytic_on_nhd α
    linarith only [h2, h3, h4, h_step_top, ha0]
  have four_j_le_a : 4 * j₀ ≤ a := by
    have h4_neg_u : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [exponential_inverse_for_level_two]
    have hmm : (4 : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ c := by nlinarith only [h4_neg_u, unitary_inverse_product]
    have hj : 0 < j₀ := by positivity
    calc 4 * j₀ ≤ ((m : ℝ) ^ 2 * (m : ℝ) ^ c) * j₀ := mul_le_mul_of_nonneg_right hmm hj.le
      _ = a := by rw [ha, h_wd_eq]; ring
  have hD : ∀ α, depth_hypotheses_structure (r α) ((amf_construction α).n) (F α) (amf_construction α).flat_sequence_weight m c M j₀ vr a (vr * j₀) := fun α =>
    { r_lower_bound_2 := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).1
      r_le := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1
      depth_nonneg := fun μ h => (h_norm_bound_9 α μ h).1
      function_class_monotone := fun μ h => (h_norm_bound_9 α μ h).2.trans (min_le_left _ _)
      mu_bound_f := fun μ h => by
        have hμ : 0 < μ := lt_of_lt_of_le (by positivity) h
        have := (h_norm_bound_9 α μ h).2.trans (min_le_right _ _)
        rw [le_div_iff₀ hμ] at this; linarith only [this]
      depth_increment_bound := hFa α
      mono_on_mul := fun μ hμ μ' hμ' h => h_monotone_f α μ μ' hμ h
      measurable_f := h_measurable_5 α
      antitone_t := filtration_index_antitone _
      t_nonneg_3 := fun μ => (filtration_index_bounded _ μ).1
      neighborhood_ordering_transitivity := fun μ => (filtration_index_bounded _ μ).2
      h_top_vanishes := fun μ h => filtration_index_zero_below_threshold _ (htA α) (h0 α) (by
        have e1 : β * Real.exp (P.g.K * P.g.η) ≤ β * (vr * vr) := mul_le_mul_of_nonneg_left h_exp_bound_29 hβ.le
        have e2 : β * (vr * vr) = vr * j₀ := by rw [sieve_bound]; ring
        linarith only [e1, e2, h])
      f_le_t := fun μ h => chi_in_weighted_set α μ h.1 h.2
      h_j0_pos := by positivity
      j0_le_ra := by
        have e1 := mul_le_mul_of_nonneg_right (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).1 ha0.le
        have e2 : 0 < j₀ := by positivity
        linarith only [e1, e2, four_j_le_a]
      exp_bound_2 := by linarith only [vr_ge_two]
      top_le := le_rfl }
  have q_pos_3 : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  set S := (Finset.Icc ⌈8 * (4 * (c : ℝ)) * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime with hS
  have s_in_sublattice : ∀ Q ∈ S, 32 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ Z := by
    intro Q hQ
    rw [hS, Finset.mem_subtype, Finset.mem_Icc] at hQ
    have e : 8 * (4 * (c : ℝ)) * m = 32 * c * m := by ring
    exact ⟨e ▸ (Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
      (Nat.cast_le.2 hQ.2).trans (Nat.floor_le (by positivity))⟩
  obtain ⟨s, h_sigma_over_sqrt_m⟩ : ∃ s : Fin k → Nat.Primes → ℝ, ∀ α Q, s α Q =
      if β / T ≤ depth (F α) (amf_construction α).flat_sequence_weight j₀ vr (r α * a / ((Q : ℕ) : ℝ)) then
        depth (F α) (amf_construction α).flat_sequence_weight j₀ vr (r α * a / ((Q : ℕ) : ℝ)) else 0 := ⟨_, fun _ _ => rfl⟩
  have not_indep_x : ∀ α (Q : Nat.Primes), 0 ≤ depth (F α) (amf_construction α).flat_sequence_weight j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ∧
      depth (F α) (amf_construction α).flat_sequence_weight j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ≤
        min (m * (r α * a / ((Q : ℕ) : ℝ))) (c * M) := fun α Q =>
    depth_nonneg_and_bounded (hD α) (div_pos (mul_pos (by linarith [(homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).1]) ha0) (q_pos_3 Q))
  have depth_le_bound : (c : ℝ) * M ≤ β * T := P.depth_le
  have hs1 : ∀ α Q, s α Q = 0 ∨ β / T ≤ s α Q ∧ s α Q ≤ β * T := by
    intro α Q; rw [h_sigma_over_sqrt_m]; split_ifs with h
    · exact Or.inr ⟨h, ((not_indep_x α Q).2.trans (min_le_right _ _)).trans depth_le_bound⟩
    · exact Or.inl rfl
  have hs0 : ∀ α Q, 0 ≤ s α Q := by
    intro α Q; rw [h_sigma_over_sqrt_m]; split_ifs
    exacts [(not_indep_x α Q).1, le_rfl]
  have b_mem_m : ∀ α Q, s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ) := by
    intro α Q; rw [h_sigma_over_sqrt_m]; split_ifs
    · have h := (not_indep_x α Q).2.trans (min_le_left _ _)
      have hr : (m : ℝ) * (r α * a / ((Q : ℕ) : ℝ)) = (m * r α * a) / ((Q : ℕ) : ℝ) := by ring
      rw [hr] at h
      have e1 := mul_le_mul_of_nonneg_left (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1 (mul_pos hm0 ha0).le
      exact h.trans (div_le_div_of_nonneg_right (by linarith only [e1]) (q_pos_3 Q).le)
    · exact div_nonneg (by have e1 := mul_pos hm0 ha0; linarith only [e1]) (q_pos_3 Q).le
  have h_det_norm_lower_bound : ∀ (Q : ℝ), 32 * (c : ℝ) * m ≤ Q → ∀ α, 16 * (β * Real.exp (exponential_map_definition α * P.g.η)) ≤
      Q * (β * Real.exp (iA α * P.g.η)) := fun Q hQ α =>
    linear_bound_16top hc1 hm0 hmM ha0 (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1 (h_compat α).1 (h_analytic_on_nhd α) hQ
  obtain ⟨p₀, hp₀⟩ := prime_decomposition_exists (L := L) P.frob_density_one
  have hQs : ∀ Q ∈ P.Qs, good_function_structure_probabilistic_independence_bounds L Q ∧ Q ≠ q₀ ∧ ((Q : ℕ) : ℝ) ≤ T ∧ ∀ α,
      3 * (β * Real.exp (exponential_map_definition α * P.g.η)) ≤ ((Q : ℕ) : ℝ) * (β * Real.exp (iA α * P.g.η)) := by
    intro Q hQ
    obtain ⟨hlo, hhi⟩ := P.q_bounds Q hQ
    refine ⟨P.prob_independence Q hQ, fun h => ?_, by linarith only [hhi, h_four_z_le_t], fun α => ?_⟩
    · rw [h] at hlo; linarith only [hlo, q_le_exp_z]
    · have pow_k_eq_16 := h_det_norm_lower_bound _ (cubic_bound_6.trans hlo.le) α
      have : 0 ≤ β * Real.exp (exponential_map_definition α * P.g.η) := by positivity
      linarith only [pow_k_eq_16, this]
  have hPs : ∀ p ∈ frobenius_twist_primes_finset σ S, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧
      w.supported_by_K_only < (p.1.P : ℕ) ∧ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ T ∧
      (∀ α, 16 * (β * Real.exp (exponential_map_definition α * P.g.η)) ≤ (p.1.P : ℕ) * (β * Real.exp (iA α * P.g.η))) ∧
      p.1.P ∉ P.Qs := by
    intro p hp
    obtain ⟨hpS, hfr⟩ := (mem_frobenius_twist_primes_finset_iff σ S p).1 hp
    obtain ⟨h32, prime_int_p⟩ := s_in_sublattice _ hpS
    refine ⟨hfr, ?_, (pow_le_pow_left₀ (by positivity) (by linarith only [prime_int_p, jac_det_field]) _).trans h_card_pow_le,
      h_det_norm_lower_bound _ h32, fun hmem => ?_⟩
    · have e1 : (m : ℝ) < 32 * c * m := by nlinarith only [hc1, hm0]
      have e2 : w.supported_by_K_only ≤ ℓ := P.bound_le_S
      have eval_rename_sum_inr_eq_aeval_map : ℓ ≤ m := P.ell_le_m
      linarith only [e2, eval_rename_sum_inr_eq_aeval_map, e1, h32]
    · have := (P.q_bounds _ hmem).1; linarith only [this, prime_int_p]
  have h_int_vec_eq : ∀ α, int_vec_to_rat (amf_construction α).n + 1 = w.m0 * (∏ Q ∈ P.Qs, (Q : ℕ)) * 2 ^ P.e (amf_construction α).n * P.v₁ :=
    fun α => by rw [hgq, P.bounding_formula, P.n_zero_product]
  have h_rho_image : ∀ α, P.rho_image_in_ball_2 = (int_vec_to_rat (amf_construction α).n + 1) * 2 ^ (P.e (2 * m) - P.e (amf_construction α).n) := fun α => by
    rw [hgq]; exact h_nonvanishing_5 _ (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.1
  have hu : ∀ α, T ^ pi_form_sum * ((q₀ : ℕ) : ℝ) ^ ((((amf_construction α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤
      ((2 ^ P.e (amf_construction α).n : ℕ) : ℝ) := fun α => by push_cast; exact P.tendsto_bound _ (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.1
  have hv₁ : T ^ pi_form_sum ≤ (P.v₁ : ℝ) := by rw [P.v_one_def]; exact Nat.le_ceil _
  have hN₀ : P.sc.Y ^ P.sc.n * (β * T) ^ (pi_form_sum * (P.sc.n + 2)) ≤ ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    rw [P.n_eq, ← P.n_zero_product]; exact P.h_approx_bound_27
  have coordinate_satisfies_H : (Fintype.card w.D : ℝ) * Real.log (P.rho_image_in_ball_2 : ℝ) ≤ (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left P.log_bound_19 (by positivity)
  have h_transform_set : ((m : ℝ) ^ c') ^ pi_form_sum ≤ β := by rw [← pow_mul]; exact P.symbol_upper_bound
  have h_extra_prop : 2 * (m : ℝ) ^ c' * a * Real.log (P.rho_image_in_ball_2 : ℝ) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.main_height_sum_bound
  have h_log_bound_67 : ∀ α, Real.log (↑(int_vec_to_rat (amf_construction α).n) + 1) ≤ Real.log (P.rho_image_in_ball_2 : ℝ) := fun α => by
    rw [h_g_le_n_3]; exact (supported_by_k_3 _ (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.1).2
  have log_nonneg_19 : ∀ α, 0 ≤ Real.log (↑(int_vec_to_rat (amf_construction α).n) + 1 : ℝ) := fun α => by
    rw [h_g_le_n_3]; exact (supported_by_k_3 _ (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.1).1
  have nonneg_l : (0 : ℝ) ≤ ℓ := by linarith [P.ell_ge_two]
  have h_continuous : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg nonneg_l c
  have hX2 : 0 ≤ 2 * a * Real.log (P.rho_image_in_ball_2 : ℝ) := mul_nonneg (by positivity) log_rho_nonneg
  have sum_swap : ∑ α, r α * a * Real.log (↑(int_vec_to_rat (amf_construction α).n) + 1) ≤ k * (2 * a * Real.log (P.rho_image_in_ball_2 : ℝ)) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * Real.log (P.rho_image_in_ball_2 : ℝ) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1 ha0.le) (h_log_bound_67 α) (log_nonneg_19 α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDA : ∑ α, r α * a * Real.log (↑(int_vec_to_rat (amf_construction α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle (mul_nonneg ha0.le h_continuous : (0 : ℝ) ≤ a * ℓ ^ c)
    have eval_rename_sum_inr_eq_aeval_map : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := mul_nonneg (by positivity) h_continuous
    linarith only [e1, e2, eval_rename_sum_inr_eq_aeval_map, sum_swap, h_extra_prop]
  have h_intro_var2 : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (mul_nonneg (by positivity) h_continuous : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * Real.log (P.rho_image_in_ball_2 : ℝ) := mul_nonneg (by positivity) log_rho_nonneg
    have eval_rename_sum_inr_eq_aeval_map : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := mul_nonneg (by positivity) h_continuous
    linarith only [e1, e2, eval_rename_sum_inr_eq_aeval_map, h_extra_prop]
  have h_beta_eq : β ≤ j₀ := by rw [sieve_bound]; nlinarith only [vr_ge_two, hβ]
  have inductive_bound : β ≤ a := by linarith only [h_beta_eq, four_j_le_a, hβ]
  have beta_over_t_bound : β / T ≤ 2 * a := by
    have : β / T ≤ β := div_le_self hβ.le (by linarith only [valuation_subring_integral])
    linarith only [this, inductive_bound, ha0]
  have two_a_le_beta_t : 2 * a ≤ β * T := by
    have := mul_le_mul_of_nonneg_left opaque_proposition_trivial_proof hβ.le
    linarith only [this, h_step_top, ha0]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.param_estimates P.eta_lower_bound_2 σ q₀ p₀ hp₀
    P.frob_density_one P.q_le_two_x (Fin k) (by rw [Fintype.card_fin]; exact hkle.trans P.m_pow_le_t) P.Lp amf_construction iA exponential_map_definition
    P.lower_monotone_in_level P.exp_upper_bound_4 (fun α => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.2) h1 h0 (fun α => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.1.trans_eq P.n_eq.symm) P.Qs hQs
    (fun α => 2 ^ P.e (amf_construction α).n) (fun α => 2 ^ (P.e (2 * m) - P.e (amf_construction α).n)) P.v₁ (fun α => int_vec_to_rat (amf_construction α).n + 1)
    P.rho_image_in_ball_2 ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) h_int_vec_eq h_rho_image hu hv₁ hN₀ coordinate_satisfies_H P.card_mul_bound approx_condition JB ((m : ℝ) ^ c') _ _
    ((m : ℝ) ^ 2)⁻¹ shift_span_pair_third theta_in_nonunits (one_le_pow₀ (by linarith)) h_transform_set hDA h_intro_var2 (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [exponential_inverse_for_level_two]))) (frobenius_twist_primes_finset σ S) hPs
    (fun α p => s α p.1.P) (fun p => 2 * m * a / ((p.1.P : ℕ) : ℝ)) (fun α p => hs1 α p.1.P)
    (fun α p => b_mem_m α p.1.P) (fun p => div_nonneg (by positivity) (q_pos_3 _).le) (2 * a) beta_over_t_bound two_a_le_beta_t
    (fun α => le_of_eq_of_le (h_analytic_on_nhd α).symm (mul_le_mul_of_nonneg_right (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1 ha0.le))
  have h_exp_formula : ∀ α, r α * a = P.g.β * Real.exp ((exponential_map_definition α : ℝ) * P.g.η) := h_analytic_on_nhd
  simp only [← h_exp_formula, Fintype.card_fin] at hI
  let exists_renaming_subgroup : Nat.Primes → ℝ := fun Q => ∑ α, ((P.g.interval_indicator_function (iA α) (exponential_map_definition α)).defect_term (r α * a) (s α Q) (Q : ℕ) +
    ((amf_construction α).truncated_function_extension (iA α)).defect_term (P.g.β * Real.exp (iA α * P.g.η)) (s α Q) (Q : ℕ) -
    s α Q * Real.log (Q : ℕ))
  let HH : Nat.Primes → ℝ := fun Q => ∑ α, (3 * P.g.β / T + 10 ^ 4 * w.supported_by_K_only ^ 2 * ((m : ℝ) ^ 2)⁻¹ *
    (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
    pi_form_sum * P.sc.n * Real.log (P.g.β * T) * (P.g.β * Real.exp (iA α * P.g.η)) / (Q : ℕ))
  have hI' : ∑ Q ∈ S, arith_frob_density L σ (Q : ℕ) * Real.log (Q : ℕ) * exists_renaming_subgroup Q ≤
      (∑ α, r α * a * Real.log (↑(int_vec_to_rat (amf_construction α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
        (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
        ∑ Q ∈ S, arith_frob_density L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q +
        k * (10 ^ 4 * w.supported_by_K_only ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
          Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := by
    have e1 := weight_sum_reindex w σ S exists_renaming_subgroup
    have e2 := weight_sum_reindex w σ S HH
    calc _ = ∑ p ∈ frobenius_twist_primes_finset σ S, w.normalized_log_norm_field_ext_galois_submodule p * exists_renaming_subgroup p.1.P := e1.symm
      _ ≤ (∑ α, r α * a * Real.log (↑(int_vec_to_rat (amf_construction α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
          (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) *
            ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
          ∑ p ∈ frobenius_twist_primes_finset σ S, w.normalized_log_norm_field_ext_galois_submodule p * HH p.1.P +
          k * (10 ^ 4 * w.supported_by_K_only ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) *
            Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
            Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := hI
      _ = _ := by rw [e2] <;> rfl
  rw [← P.n_zero_product] at hI'
  let exponential_growth_bound_height_bound_thue_siegel : Nat.Primes → ℝ := fun Q => integrated_cutoff_function ((m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (m : ℝ) ^ 2 -
    integrated_cutoff_function (vr * (m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (vr * (m : ℝ) ^ 2)
  let embed_real_to_lattice : Nat.Primes → ℝ := fun Q => ∑ α, (4 * ((amf_construction α).n : ℝ) * (P.g.β * Real.exp (iA α * P.g.η)) /
    ((Q : ℕ) : ℝ) + P.g.β / T * Real.log (r α * a / P.g.β) + 4 * P.g.η * s α Q * (P.g.K * P.g.η)) +
    (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)
  have h_nonneg_expression : 0 ≤ infinite_place_coefficient_data := le_trans (div_nonneg hm0.le h_continuous) h_kappa_mul_lo
  have coeff_eq_x : infinite_place_coefficient_data * j₀ / wd ≤ 1 := fraction_at_most_one hc exponential_inverse_for_level_two (by positivity) h_kappa_le_2
  have hg1 : ∀ Q ∈ S, (∑ α, r α) * infinite_place_coefficient_data * a * (Real.log (Q : ℕ) * exponential_growth_bound_height_bound_thue_siegel Q) - Real.log (Q : ℕ) * embed_real_to_lattice Q ≤
      Real.log (Q : ℕ) * exists_renaming_subgroup Q := by
    intro Q hQ
    have h_iterate_lower_bound : 8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) := by
      have := (s_in_sublattice Q hQ).1; nlinarith only [this, hc1, hm0]
    have h := main_inequality_with_primes amf_construction iA exponential_map_definition P.lower_monotone_in_level (fun α => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.2) h1 h0 (r := r) (F := F)
      (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (infinite_place_coefficient_data := infinite_place_coefficient_data)
      (B := ℓ ^ c) (top := vr * j₀) (ϑ := β / T) hD rfl rfl h_analytic_on_nhd h_nonneg_val hm0 rfl h_nonneg_expression coeff_eq_x h_continuous
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
      (by rw [Fintype.card_fin]; linarith only [hn])
      {Q} (fun Q' hQ' α => by
        rw [Finset.mem_singleton.1 hQ']
        calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
              div_le_div₀ (by linarith only [ha0])
                (by have e1 := mul_le_mul_of_nonneg_right (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1 ha0.le; linarith only [e1])
                (by positivity) h_iterate_lower_bound
          _ = M / c := by rw [← hmM]; field_simp
          _ ≤ _ := (h_compat α).1)
      (div_nonneg hβ.le (by linarith only [valuation_subring_integral])) s
      (fun α Q' _ => by
        rw [h_sigma_over_sqrt_m]; split_ifs with h
        exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
    erw [Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at h
    rw [Fintype.card_fin] at h
    exact h
  have h_approx_cond_14 : ∀ Q : Nat.Primes, 0 ≤ arith_frob_density L σ (Q : ℕ) ∧ arith_frob_density L σ (Q : ℕ) ≤ 1 :=
    fun Q => weight_bounded_zero_one σ _
  have w_omega_bound : (∑ α, r α) * infinite_place_coefficient_data * a * ∑ Q ∈ S, arith_frob_density L σ (Q : ℕ) * Real.log (Q : ℕ) * exponential_growth_bound_height_bound_thue_siegel Q -
      ∑ Q ∈ S, arith_frob_density L σ (Q : ℕ) * Real.log (Q : ℕ) * embed_real_to_lattice Q ≤
      ∑ Q ∈ S, arith_frob_density L σ (Q : ℕ) * Real.log (Q : ℕ) * exists_renaming_subgroup Q := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have h := mul_le_mul_of_nonneg_left (hg1 Q hQ) (h_approx_cond_14 Q).1
    calc _ = arith_frob_density L σ (Q : ℕ) * ((∑ α, r α) * infinite_place_coefficient_data * a * (Real.log (Q : ℕ) * exponential_growth_bound_height_bound_thue_siegel Q) -
          Real.log (Q : ℕ) * embed_real_to_lattice Q) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have h_algebra_map_eq : ∑ Q ∈ S, arith_frob_density L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q ≤
      ∑ Q ∈ S, arith_frob_density L σ (Q : ℕ) * Real.log (Q : ℕ) * ∑ α, (3 * P.g.β / T +
        10 ^ 4 * w.supported_by_K_only ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) *
          Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
        pi_form_sum * (2 * m) * ℓ * (P.g.β * Real.exp (iA α * P.g.η)) / ((Q : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_)
      (mul_nonneg (h_approx_cond_14 Q).1 (Real.log_natCast_nonneg _))
    have hn2 : ((P.sc.n : ℕ) : ℝ) = 2 * m := by rw [P.n_eq]; push_cast; ring
    rw [hn2]
    have hl : Real.log (P.g.β * T) ≤ ℓ := P.h_log_bound_60
    gcongr
  have hX := prime_sum_inequality_sieve_parameter_bounds (c := 4 * (c : ℝ)) (m := (m : ℝ)) (vr := vr) (Z := Z)
    (sh := arith_frob_density L σ) (by positivity) (by linarith only [exponential_inverse_for_level_two]) (by positivity) (fun p => weight_bounded_zero_one σ p)
  obtain ⟨h_eq_3, h_kernel_nonzero_3⟩ := prime_log_sum_bound_filtration_index_bounds ⌈8 * (4 * (c : ℝ)) * m⌉₊ jac_det_field
  have hS0 : ∑ Q ∈ S, arith_frob_density L σ (Q : ℕ) * Real.log (Q : ℕ) ≤ 2 * T := by
    refine le_trans (Finset.sum_le_sum fun Q _ => mul_le_of_le_one_left (Real.log_natCast_nonneg _)
      (h_approx_cond_14 Q).2) ?_
    linarith only [h_eq_3, hZT]
  have hS1 : ∑ Q ∈ S, arith_frob_density L σ (Q : ℕ) * Real.log (Q : ℕ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2 := by
    refine le_trans (Finset.sum_le_sum fun Q _ => div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (Real.log_natCast_nonneg _) (h_approx_cond_14 Q).2) (q_pos_3 Q).le) ?_
    linarith only [h_kernel_nonzero_3, h_log_bound_166]
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast h_norm_sq_pos
  have h_lambda_nonneg : 0 ≤ Real.log (P.N₀ : ℝ) := Real.log_nonneg hN1
  have h_log_sum_bound : ∑ α, r α * a * Real.log (↑(int_vec_to_rat (amf_construction α).n) + 1) + k * a * ℓ ^ c ≤
      ∑ α, r α * a * (Real.log (P.N₀ : ℝ) + (((amf_construction α).n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) /
        (Fintype.card w.D : ℝ) + (2 * (pi_form_sum : ℝ) + 3) * ℓ) + k * a * ℓ ^ c := by
    refine add_le_add (Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by linarith only [(homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).1]) ha0.le)) le_rfl
    rw [h_g_le_n_3]; exact hermitian_matrix_eq _ (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.1
  have h_log_pos_6 : 0 ≤ Real.log ((q₀ : ℕ) : ℝ) := Real.log_nonneg integral_valued_implies_bounded_denominator
  refine (sieve_upper_bound.sieve_upper_bound_2 (Ps := S) (sh := fun Q => arith_frob_density L σ (Q : ℕ)) (r := r)
    (n := fun α => ((amf_construction α).n : ℝ)) (E := fun α => P.g.β * Real.exp (iA α * P.g.η))
    (hi := fun α => P.g.β * Real.exp (iA α * P.g.η)) (s := s) (f := exponential_growth_bound_height_bound_thue_siegel) (infinite_place_coefficient_data := infinite_place_coefficient_data) (a := a) (m := m)
    (ℓ := ℓ) (β := P.g.β) (T := T) (η := P.g.η) (K := P.g.K) (z := (Fintype.card w.D : ℝ) * (m * ℓ ^ 2))
    (lq := Real.log ((q₀ : ℕ) : ℝ)) (d := Fintype.card w.D) (ce := pi_form_sum) (supported_by_K_only := w.supported_by_K_only)
    (lam_eq := Real.log (P.N₀ : ℝ)) hc transition_matrix_existence P.ell_ge_two P.ell_le_m h_kappa_mul_lo ha0 hβ inductive_bound h_applied_8
    (fun α => ⟨(homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).1, (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1⟩) (fun α => ⟨by positivity, by exact_mod_cast (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.1⟩) hn
    (fun α => ⟨by positivity, ((h_compat α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α => ⟨by positivity, ((h_compat α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, b_mem_m α Q⟩) h_approx_cond_14 hη.le h_mem_adjoin (by positivity) k_eta_bound_2 (by positivity) obtain_decomp moller_column_decomposition h_log_pos_6 hlq
    (by positivity) spec_map_comp_eq P.bound_le_S h_lambda_nonneg h_mem_cast hS0 hS1 h_log_sum_bound (show (k : ℝ) * m * M * ℓ ^ c ≤ k * a * ℓ ^ c from le_of_eq (by rw [← hmM] <;> ring)) ?_ hX hY).trans
    (le_of_eq (by ring))
  exact w_omega_bound.trans (hI'.trans (add_le_add (add_le_add le_rfl h_algebra_map_eq) le_rfl))

end additive_combinatorics_sieve.Field.field_galois_approximation
