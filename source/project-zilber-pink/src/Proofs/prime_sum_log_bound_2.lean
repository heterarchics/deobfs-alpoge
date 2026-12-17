module
public import Proofs.logarithmic_prime_bound
public import Proofs.sieve_weighted_sum_bound
public import Proofs.measurable_admissible_witness
public import Proofs.prime_weighted_sum_bound
public import Proofs.filtration_index_bounds
public import Proofs.filtration_index_inequality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant filtration_index_bounds

set_option maxHeartbeats 800000 in
theorem prime_sum_log_bound_additive_combinatorics_sieve (hW : Nonempty main_construction_data_additive_combinatorics_sieve) (hH : uniform_nonempty_property) (h_span_ideal : galois_field_decomposition_property) (hC : main_approximation_property_field_galois_approximation)
    (hR : local_uniqueness_property) :
    ∃ c c' c_i_in_E cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ m (P : large_parameter_structure_additive_combinatorics_sieve c c' c_i_in_E cH m),
      ∑ p ∈ Finset.Iic ⌊(Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, Real.log p *
          (integrated_cutoff_function ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            integrated_cutoff_function (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 * (P.L * P.g.η) + C * P.ℓ ^ (2 * c + 4) / m := by
  obtain ⟨w⟩ := hW
  obtain ⟨c, c', hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ := h_span_ideal
  obtain ⟨c_i_in_E, hineq⟩ := main_inequality_with_sieve_weights hH hC hR
  obtain ⟨cH, h_move_eq_2⟩ := existence_of_bound_c_for hH
  refine ⟨c, c', c_i_in_E, cH, hc, 5000 + 100 * c, fun m P => ?_⟩
  obtain ⟨k, r, amf_construction, iA, commuting_subalgebra_def, F, infinite_place_coefficient_data, transition_matrix_existence, hkle, h_kappa_mul_lo, h_kappa_le, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h_analytic_on_nhd, h1, h0, h_compat, h_measurable_3, h_norm_bound_4, hFa, h_monotone_f,
    chi_in_weighted_set, hsum, hn, h_mul_le_mul_17⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation w m P.ℓ P.sc P.sc₁ P.g P.L P.c_le_m P.ell_ge_two P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.Y_sandwich_bound P.full_approximation_property P.h_log_bound P.ell_le_m P.ell_pow_le_m P.eta_bound_5 P.exp_bound_2 P.exp_growth_bound P.m_pow_le_t
  clear nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
  have exponential_inverse_for_level_two : (2 : ℝ) ≤ m := P.ell_ge_two.trans P.ell_le_m
  have hm0 : (0 : ℝ) < m := by linarith only [exponential_inverse_for_level_two]
  have hβ := P.g.beta_pos_x
  have hη := P.g.h_eta_pos_3
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have unitary_inverse_product : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have norm_inv_two_rat_le_one : 2 ≤ (P.q₀ : ℕ) := P.q₀.2.two_le
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ ((P.q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P.q₀ : ℕ))
  have pow_le_base : ∀ n₁ n₂ : ℕ, n₁ ≤ n₂ → ((P.q₀ : ℕ) : ℝ) ^ n₁ ≤ ((P.q₀ : ℕ) : ℝ) ^ n₂ :=
    fun _ _ h => pow_le_pow_right₀ integral_valued_implies_bounded_denominator h
  have q_in_weight_submodule : ((P.q₀ : ℕ) : ℝ) ^ P.k ≤ Real.exp P.sc.T := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((P.q₀ : ℕ) : ℝ) ^ P.k), Real.log_pow]
    exact Real.exp_le_exp.2 P.h_log_bound_57
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with h_degree_bound_31
  set T := P.sc.T with hT
  set vr := Real.exp (P.L * P.g.η) with coord_i_le_k_sq
  have vr_ge_two : 2 ≤ vr := P.exp_lower_bound
  set j₀ := β * vr with sieve_bound_2
  set wd := j₀ * (m : ℝ) ^ c with h_wd_eq
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  have h_nonneg_val_2 : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  obtain ⟨int_vec_to_rat, hgq⟩ : ∃ int_vec_to_rat : ℕ → ℕ, ∀ n, int_vec_to_rat n + 1 = (P.q₀ : ℕ) ^ (n + P.large_param + P.b) :=
    ⟨fun n => (P.q₀ : ℕ) ^ (n + P.large_param + P.b) - 1, fun n => Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))⟩
  have h_choose_property : NeZero ((P.q₀ : ℕ) ^ P.k) := ⟨pow_ne_zero _ P.q₀.2.ne_zero⟩
  have field_setup_instance : field_setup cH P.sc₁ P.g P.T' := by
    have h := P.field_setup_2; unfold field_setup at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have comap_eq_p : ∀ α, Nonempty (w.field_sieve_data P.sc₁ (int_vec_to_rat (amf_construction α).n + 1) (P.g.interval_indicator_sum (iA α) (commuting_subalgebra_def α))) := by
    intro α
    have hb := homogeneous_poly_eval_bound_galois_valuation_analytic_structure α
    rw [← P.g.eq_additive_combinatorics_sieve_3 hb.2.2.2.2.2]
    refine h_move_eq_2 w P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.t_le_t_prime) (by rw [P.e₁]; exact P.inverse_t_bound) field_setup_instance
      (by rw [P.G₁]; exact P.beta_t_pow_bound) (by rw [P.τ₁]; exact P.tau_bound) (by rw [P.τ₁]; exact P.beta_inv_bound) _ _
      (CoefficientData.S_is _ (fun i => ?_)) (CoefficientData.S_satisfies_additive_combinatorics_sieve _) (CoefficientData.S_bounded_by_one _) ?_ ?_
    · rw [P.n₁]; unfold Parameters.interval_indicator_function; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; push_cast
      exact P.sieve_upper_bound_3.trans (pow_le_base _ _ (by omega))
    · rw [hgq, P.T₁]; push_cast
      exact (pow_le_base _ _ (by have := P.cur_k_pow_60_le_T; omega)).trans q_in_weight_submodule
  have hJB : ∀ α, Nonempty (w.field_sieve_data P.sc ((P.q₀ : ℕ) ^ P.k) ((amf_construction α).truncated_indicator_sum (iA α))) := by
    intro α
    have hb := homogeneous_poly_eval_bound_galois_valuation_analytic_structure α
    rw [← (amf_construction α).t_eq_t (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine h_move_eq_2 w P.sc P.g P.T' P.t_le_t_prime P.inverse_t_bound P.field_setup_2 P.beta_t_pow_bound P.tau_bound P.beta_inv_bound _ _
      (CoefficientData.S_is _ (fun i => ?_)) (CoefficientData.S_satisfies_additive_combinatorics_sieve _) (CoefficientData.S_bounded_by_one _) ?_ ?_
    · rw [P.n_eq]; unfold flat_sequence.truncated_function_extension flat_sequence.min_remainder; dsimp only
      have := (amf_construction α).anti (Nat.zero_le i); have := hb.2.2.1; unfold flat_sequence.n at *; split_ifs <;> omega
    · rw [P.n_eq]; push_cast; exact P.parameter_upper_bound
    · push_cast; exact q_in_weight_submodule
  have approx_condition := fun α => (comap_eq_p α).some
  have JB := fun α => (hJB α).some
  have h_g_le_n_2 : ∀ α, (↑(int_vec_to_rat (amf_construction α).n) + 1 : ℝ) = ((P.q₀ : ℕ) : ℝ) ^ ((amf_construction α).n + P.large_param + P.b) := fun α => by
    exact_mod_cast hgq _
  obtain ⟨shift_span_pair_third, theta_in_nonunits⟩ := h_mul_le_mul_17 ((P.q₀ : ℕ) ^ P.k) int_vec_to_rat (by push_cast; exact P.bound_le_q_pow_k)
    (by push_cast; rw [Real.log_pow]; exact P.log_bound_6)
    (fun α => by
      have hb := homogeneous_poly_eval_bound_galois_valuation_analytic_structure α
      obtain ⟨hA1, hA2⟩ := P.h_sieve_bound_6 (amf_construction α).n hb.2.2.1
      refine ⟨by rw [h_g_le_n_2]; exact hA1, ?_, by rw [h_g_le_n_2]; exact hA2⟩
      rw [hgq]; exact Nat.pow_le_pow_right (by omega) (by have := P.cur_k_pow_60_le_T; omega)) approx_condition JB
  have htop : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.exp_growth_bound
  have htA : ∀ α, commuting_subalgebra_def α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (commuting_subalgebra_def α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := h_analytic_on_nhd α
    linarith only [h2, h3, h4, htop, ha0]
  have h_exp_bound_14 : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [coord_i_le_k_sq, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.lower_monotone_in_level
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
  have four_j_le_a : 4 * j₀ ≤ a := by
    have h4_neg_u : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [exponential_inverse_for_level_two]
    have hmm : (4 : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ c := by nlinarith only [h4_neg_u, unitary_inverse_product]
    have hj : 0 < j₀ := by positivity
    calc 4 * j₀ ≤ ((m : ℝ) ^ 2 * (m : ℝ) ^ c) * j₀ := mul_le_mul_of_nonneg_right hmm hj.le
      _ = a := by rw [ha, h_wd_eq]; ring
  have hD : ∀ α, depth_hypotheses_structure (r α) ((amf_construction α).n) (F α) (amf_construction α).flat_sequence_weight m c M j₀ vr a (vr * j₀) := fun α =>
    { r_lower_bound := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).1
      r_le := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1
      depth_nonneg_2 := fun μ h => (h_norm_bound_4 α μ h).1
      function_class_monotone := fun μ h => (h_norm_bound_4 α μ h).2.trans (min_le_left _ _)
      mu_bound_f := fun μ h => by
        have hμ : 0 < μ := lt_of_lt_of_le (by positivity) h
        have := (h_norm_bound_4 α μ h).2.trans (min_le_right _ _)
        rw [le_div_iff₀ hμ] at this; linarith only [this]
      depth_increment_bound := hFa α
      mono_on_mul := fun μ hμ μ' hμ' h => h_monotone_f α μ μ' hμ h
      measurable_f := h_measurable_3 α
      antitone_t := filtration_index_antitone _
      t_nonneg_3 := fun μ => (filtration_index_bounded _ μ).1
      neighborhood_ordering_transitivity := fun μ => (filtration_index_bounded _ μ).2
      h_top_vanishes := fun μ h => filtration_index_zero_below_threshold _ (htA α) (h0 α) (by
        have e1 : β * Real.exp (P.g.K * P.g.η) ≤ β * (vr * vr) := mul_le_mul_of_nonneg_left h_exp_bound_14 hβ.le
        have e2 : β * (vr * vr) = vr * j₀ := by rw [sieve_bound_2]; ring
        linarith only [e1, e2, h])
      f_le_t := fun μ h => chi_in_weighted_set α μ h.1 h.2
      h_j0_pos := by positivity
      j0_le_ra := by
        have e1 := mul_le_mul_of_nonneg_right (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).1 ha0.le
        have e2 : 0 < j₀ := by positivity
        linarith only [e1, e2, four_j_le_a]
      exp_bound_2 := by linarith only [vr_ge_two]
      top_le := le_rfl }
  have valuation_subring_integral : 100 ≤ T := P.sc.sc_T_lower_bound
  have jac_det_field : 1 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [vr_ge_two, exponential_inverse_for_level_two]
    exact one_le_pow₀ this
  have hZT : (vr * (m : ℝ) ^ 2) ^ 2 ≤ T := P.Z_O_i_le_S
  have q_pos_2 : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have h_prime_range : ∀ Q ∈ (Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime,
      8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    intro Q hQ
    rw [Finset.mem_subtype, Finset.mem_Icc] at hQ
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
      (Nat.cast_le.2 hQ.2).trans (Nat.floor_le (by positivity))⟩
  obtain ⟨s, h_sigma_over_sqrt_m⟩ : ∃ s : Fin k → Nat.Primes → ℝ, ∀ α Q, s α Q =
      if β / T ≤ depth (F α) (amf_construction α).flat_sequence_weight j₀ vr (r α * a / ((Q : ℕ) : ℝ)) then
        depth (F α) (amf_construction α).flat_sequence_weight j₀ vr (r α * a / ((Q : ℕ) : ℝ)) else 0 := ⟨_, fun _ _ => rfl⟩
  have not_indep_x : ∀ α (Q : Nat.Primes), 0 ≤ depth (F α) (amf_construction α).flat_sequence_weight j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ∧
      depth (F α) (amf_construction α).flat_sequence_weight j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ≤
        min (m * (r α * a / ((Q : ℕ) : ℝ))) (c * M) := fun α Q =>
    depth_nonneg_and_bounded (hD α) (div_pos (mul_pos (by linarith [(homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).1]) ha0) (q_pos_2 Q))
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
      exact h.trans (div_le_div_of_nonneg_right (by linarith only [e1]) (q_pos_2 Q).le)
    · exact div_nonneg (by have e1 := mul_pos hm0 ha0; linarith only [e1]) (q_pos_2 Q).le
  have h_log_pos_5 : 0 ≤ Real.log ((P.q₀ : ℕ) : ℝ) := Real.log_nonneg integral_valued_implies_bounded_denominator
  have hlg : ∀ α, Real.log (↑(int_vec_to_rat (amf_construction α).n) + 1) =
      (((amf_construction α).n + P.large_param + P.b : ℕ) : ℝ) * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [← Real.log_pow, h_g_le_n_2]
  have h_log_cubed_eq_4 : ∀ α, Real.log (↑(int_vec_to_rat (amf_construction α).n) + 1) ≤ P.k * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [hlg]; apply mul_le_mul_of_nonneg_right _ h_log_pos_5
    exact_mod_cast (by have := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.1; have := P.cur_k_pow_60_le_T; omega)
  have h_rank_nonneg : ∀ α, 0 ≤ Real.log (↑(int_vec_to_rat (amf_construction α).n) + 1) := fun α => by
    rw [hlg]; positivity
  have sum_swap : ∑ α, r α * a * Real.log (↑(int_vec_to_rat (amf_construction α).n) + 1) ≤
      k * (2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ))) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1 ha0.le) (h_log_cubed_eq_4 α) (h_rank_nonneg α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_extra_prop_2 : 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.main_height_sum_bound
  have nonneg_l : 0 < ℓ := by linarith [P.ell_ge_two]
  have omega1_relation : 0 < M := by positivity
  have hX1 : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := by positivity
  have hX2 : 0 ≤ 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
  have h_x_cubed_le : 0 ≤ a * ℓ ^ c := by positivity
  have hDA : ∑ α, r α * a * Real.log (↑(int_vec_to_rat (amf_construction α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle h_x_cubed_le
    linarith only [e1, e2, sum_swap, h_extra_prop_2, hX1]
  have h_intro_var2 : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (by positivity : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
    have g_inverse_lipschitz : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := by positivity
    linarith only [e1, e2, g_inverse_lipschitz, h_extra_prop_2]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.param_estimates P.q₀ P.q_le_two_x (Fin k)
    (by rw [Fintype.card_fin]; exact hkle.trans P.m_pow_le_t) P.L amf_construction iA commuting_subalgebra_def P.lower_monotone_in_level P.exp_upper_bound_4
    (fun α => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.2) h1 h0 (fun α => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.1.trans_eq P.n_eq.symm)
    (fun α => (amf_construction α).n + P.large_param) P.b P.k (P.k * Real.log ((P.q₀ : ℕ) : ℝ))
    (fun α => Nat.le_add_right _ _) (fun α => by have := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.1; have := P.cur_k_pow_60_le_T; omega) P.b_lower_bound
    (fun α => P.sieve_upper_bound_4.trans (pow_le_base _ _ (Nat.le_add_left _ _))) le_rfl P.h_log_bound_57
    (fun α => int_vec_to_rat (amf_construction α).n + 1) ((P.q₀ : ℕ) ^ P.k) (fun α => hgq _) rfl
    (by rw [P.n_eq]; push_cast; exact P.power_bound_2)
    approx_condition JB ((m : ℝ) ^ c') _ _ ((m : ℝ) ^ 2)⁻¹ shift_span_pair_third theta_in_nonunits (one_le_pow₀ (by linarith))
    (by rw [← pow_mul]; exact P.symbol_upper_bound) hDA h_intro_var2 (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [exponential_inverse_for_level_two])))
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ => (h_prime_range Q hQ).2.trans hZT) s (fun Q => 2 * m * a / ((Q : ℕ) : ℝ)) hs1 b_mem_m
    (fun Q => div_nonneg (by nlinarith [mul_pos hm0 ha0]) (q_pos_2 Q).le)
  have h_nonneg_expression : 0 ≤ infinite_place_coefficient_data := le_trans (by positivity) h_kappa_mul_lo
  have coeff_eq_x : infinite_place_coefficient_data * j₀ / wd ≤ 1 := by
    rw [div_le_one h_nonneg_val_2, h_wd_eq]
    have e1 : (m : ℝ) ≤ (m : ℝ) ^ c := le_self_pow₀ (by linarith only [exponential_inverse_for_level_two]) (by omega)
    have e2 : 0 < j₀ := by positivity
    have g_inverse_lipschitz := mul_le_mul_of_nonneg_right (h_kappa_le.trans e1) e2.le
    linarith only [g_inverse_lipschitz]
  have hS := main_inequality_with_primes amf_construction iA commuting_subalgebra_def P.lower_monotone_in_level (fun α => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.2) h1 h0 (r := r) (F := F)
    (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (infinite_place_coefficient_data := infinite_place_coefficient_data) (B := ℓ ^ c)
    (top := vr * j₀) (ϑ := β / T) hD rfl rfl h_analytic_on_nhd h_nonneg_val_2 hm0 rfl h_nonneg_expression coeff_eq_x (by positivity)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
    (by rw [Fintype.card_fin]; linarith only [hn])
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ α => by
      have h_iterate_lower_bound := (h_prime_range Q hQ).1
      have preservation : 0 < (c : ℝ) * m := by positivity
      calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
            div_le_div₀ (by linarith only [ha0]) (by have e1 := mul_le_mul_of_nonneg_right (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1 ha0.le; linarith only [e1]) (by positivity) h_iterate_lower_bound
        _ = M / c := by rw [← hmM]; field_simp
        _ ≤ _ := (h_compat α).1)
    (div_nonneg hβ.le (by linarith only [valuation_subring_integral])) s
    (fun α Q _ => by
      rw [h_sigma_over_sqrt_m]; split_ifs with h
      exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
  have h_exp_formula : ∀ α, r α * a = P.g.β * Real.exp ((commuting_subalgebra_def α : ℝ) * P.g.η) := h_analytic_on_nhd
  simp only [← h_exp_formula] at hI
  have key := hS.trans hI
  simp only [Fintype.card_fin] at key
  have hvm : (m : ℝ) ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [vr_ge_two, exponential_inverse_for_level_two]
  have h_v_in_z : vr * (m : ℝ) ^ 2 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by nlinarith only [hvm, exponential_inverse_for_level_two]
  have h_applied_12 : (m : ℝ) ≤ T := hvm.trans (h_v_in_z.trans hZT)
  have h_vr_le_t : vr ≤ T := by
    have : vr ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith only [vr_ge_two]) (by nlinarith only [exponential_inverse_for_level_two])
    linarith only [this, h_v_in_z, hZT]
  have h_log_abs_norm : Real.log T ≤ ℓ := P.log_T_bound
  have hypothesis_ref : (P.L : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.L : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) h_vr_le_t).trans h_log_abs_norm
  have h_log_bound_56 : Real.log ((vr * (m : ℝ) ^ 2) ^ 2) ≤ ℓ :=
    (Real.log_le_log (by positivity) hZT).trans h_log_abs_norm
  obtain ⟨hS0, hS1⟩ := prime_log_sum_bound_filtration_index_bounds ⌈8 * (c : ℝ) * m⌉₊ jac_det_field
  have hlq : Real.log ((P.q₀ : ℕ) : ℝ) ≤ P.L * P.g.η + 3 / m := P.log_q_bound_2
  have three_over_m_le : 3 / (m : ℝ) ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) exponential_inverse_for_level_two
  have hDA := auxiliary_summation_bound_filtration_index_bounds (r := r) (nn := fun α => ((amf_construction α).n : ℝ)) (a := a) (infinite_place_coefficient_data := infinite_place_coefficient_data) (ℓ := ℓ)
    (lq := Real.log ((P.q₀ : ℕ) : ℝ)) (h_eta_6 := P.L * P.g.η) (m := m) (nb := ((P.large_param + P.b : ℕ) : ℝ)) ha0.le
    (fun α => ⟨by linarith only [(homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).1], (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1⟩) P.ell_ge_two h_log_pos_5 hlq
    (by linarith only [hlq, hypothesis_ref, three_over_m_le, P.ell_ge_two]) P.log_upper_bound hn h_nonneg_expression
  have h_det_eq_one_2 : ∑ α, r α * a * Real.log (↑(int_vec_to_rat (amf_construction α).n) + 1) + k * a * ℓ ^ c ≤
      4 * ((∑ α, r α) * infinite_place_coefficient_data * a) * (P.L * P.g.η + 3 / m) + k * a * (4 * ℓ ^ (c + 2)) := by
    refine le_of_eq_of_le ?_ hDA
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hlg]; push_cast; ring
  have h_mem_adjoin_2 : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.eta_upper_bound hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have k_eta_bound : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.lower_monotone_in_level
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, hypothesis_ref]
  have exp_inv_level_two : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have h : (m : ℝ) ^ 4 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
      have : (m : ℝ) ^ 2 ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith only [vr_ge_two])
      nlinarith only [this, exponential_inverse_for_level_two]
    have := (Real.log_le_log (by positivity) h).trans h_log_bound_56
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hY : 16 * (c : ℝ) * (4 + 2 * Real.log m) / m ≤ 48 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [exp_inv_level_two, P.ell_ge_two]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 16 * c)
    linarith only [this]
  have h_beta_eq : β ≤ j₀ := by rw [sieve_bound_2]; nlinarith only [vr_ge_two, hβ]
  exact main_inequality_bound_filtration_index_bounds hc transition_matrix_existence P.ell_ge_two P.ell_le_m h_kappa_mul_lo ha0 hβ (by linarith only [h_beta_eq, four_j_le_a, hβ]) h_applied_12
    (fun α => ⟨(homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).1, (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.1⟩)
    (fun α => ⟨by positivity, by exact_mod_cast (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α).2.2.1⟩)
    (fun α => ⟨by positivity, ((h_compat α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, b_mem_m α Q⟩) hη.le h_mem_adjoin_2 (by positivity) k_eta_bound P.log_bound_6
    (hS0.trans (by linarith only [hZT])) (hS1.trans (by linarith only [h_log_bound_56])) h_det_eq_one_2
    (le_of_eq (by rw [← hmM]; ring)) key
    (weighted_prime_sum_inequality (by positivity) (by linarith only [exponential_inverse_for_level_two]) (by positivity)) hY

end additive_combinatorics_sieve
