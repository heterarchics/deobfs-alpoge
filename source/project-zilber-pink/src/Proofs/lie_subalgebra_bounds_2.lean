import Proofs.lie_algebra_coefficient_bound
import Proofs.lie_algebra_entry_bound
import Proofs.rational_projection_bound
import Proofs.bilinear_form_implication
import Proofs.matrix_bilinear_form_trace
import Proofs.gaussian_sum_frame_bounds

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.gaussian_sum_period_domain
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem abstract_structural_existence (main_hypotheses_implication_lie_lattice_entry_bounds : derivation_commutator_bounds) (esymm_small_valuation_identity_gaussian_sum_period_domain : degree_bound_and_log_growth) : approximation_growth_bounds.final_estimate := by
  intro g M R₀ hR hκ hM h_integral modular_form_norm_estimates lt ht
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness (99 * r) R₀ ∧ ∀ (τ : triplet_structure g) k, monotone_predicate_le M k τ → Module.finrank ℚ (minimal_sub_object τ) < r →
      ∃ N, bound_predicate τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, idempotent_commutes_with_a⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := log_bound_to_power_bound a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, approximation_growth_bounds.tower_step_bound hR (by
        rw [idempotent_commutes_with_a]; have := approximation_growth_bounds.iterate_extensive (99 * r) R₀; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound), fun τ k hk hr => ?_⟩
      clear β
      have e := (main_hypotheses_implication_lie_lattice_entry_bounds g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, p_is_nonunit, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := modular_form_norm_estimates τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow_of_le_pow (by positivity)
          (sum_bounded_by_pow p2 (sum_bounded_by_pow p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((main_hypotheses_implication_lie_lattice_entry_bounds g τ hk.1).2.2.2.2 𝔫 p_is_nonunit nm nn) nm n0 nd
        obtain ⟨N₁, c1, bound_iterated⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast bound_iterated).trans
          (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((pow_le_pow_of_le_pow (by positivity)
          (sum_bounded_by_pow p2 (sum_bounded_by_pow p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (matrix_over g ℚ) + 1)
  replace β := β.trans (approximation_growth_bounds.tower_le_exp_two (approximation_growth_bounds.le_one_of_le_enum hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)))
  have β' : (8 * M ^ 2 + 2) ^ b ≤ approximation_growth_bounds.E 3 R₀ := approximation_growth_bounds.approximate_function (k := 2) hR (by have := approximation_growth_bounds.le_R_implies_le_E 2 h_integral; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)
  intro d τ hτ hd
  obtain ⟨d0, k, hk, seminorm_vanishes_on_j⟩ := esymm_small_valuation_identity_gaussian_sum_period_domain.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (minimal_sub_object τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (main_hypotheses_implication_lie_lattice_entry_bounds g τ hτ).2.1 𝔥 a, D,
    hN.trans (le_trans ?_ (Nat.mul_le_mul β' (Nat.pow_le_pow_right d0 (approximation_growth_bounds.up β))))⟩
  clear β β'
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem bounded_exponent_existence_15 (choice_q_H_pi_bound : symplectic_action_axiom) (le_H_plus_one_times_pi : gram_matrix_determinant) (field_descent_valuation_3 : field_descent_valuation) (period_domain_gaussian_sum_triple_product : standard_and_rational_evaluation) (d2 : poly_g) (d0 : bilinear_form_shift_operator.zero_pos_def) (d3 : bilinear_form_shift_operator.ring_hom_valuation_descend) (bounded_height_and_index_main_implication : bilinear_form_shift_operator.lie_subalgebra_diophantine_bound_bilinear_form_shift_operator_2)
    (a_le_t_minus_invR_times_J_with_Q : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (c2 : bilinear_form_shift_operator.connected_component_subgroup) (g2 : scaled_convexity_bound) (eta2_over_eta3_cubed : ad_cubed_eq_ad) (analytic_zeta_polynomial_dependence_result : form_preservation_diophantine) (integer_null_vector_existence_result : approximation_growth_bounds.coefficient_bound_approximation_growth_bounds) (main_hypotheses_implication_lie_lattice_entry_bounds : derivation_commutator_bounds) (secondary_hypotheses_implication : dual_lattice_point_bound_property) {g M R₀ : ℕ}
    (G : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M R₀) : ∃ e, e ≤ approximation_growth_bounds.E 15 R₀ ∧ approximation_growth_bounds.bounded_truncation_existence g M e := by
  obtain ⟨hR, hκ⟩ := approximation_growth_bounds.graph_properties G
  obtain ⟨c, -, -, e_map_i_idempotent, c0, hcR, B, red, -⟩ := approximation_growth_bounds.graph_spectral_bound G
  have hM := G.compatible_structure_canonical_family.1
  have g1 := conjugate_root_of_unity_exists a_le_t_minus_invR_times_J_with_Q period_domain_gaussian_sum_triple_product c2 hM G.compatible_structure_canonical_family.2.1 B G.p_adic_main_theorem
  generalize all_valid_partitions_finset g M = 𝒯 at B
  replace integer_null_vector_existence_result := integer_null_vector_existence_result g M R₀ G
  rw [← e_map_i_idempotent] at integer_null_vector_existence_result
  obtain ⟨m, rfl⟩ := G.compatible_structure_canonical_family.2.1
  obtain ⟨C, inverse_twelve_k_sq⟩ : ∃ C : ℝ, C = approximation_growth_bounds.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, h_beta_le_iterate, hn⟩ : ∃ n : ℕ, n ≤ approximation_growth_bounds.E 5 R₀ ∧ |C| + (g + Fintype.card (fin_g_coproduct g)) < 2 ^ n := ⟨_, le_rfl,
    approximation_growth_bounds.nat_lt_two_pow_approximation_growth_bounds (approximation_growth_bounds.ninety_nine_le_E_succ (k := 4) hR (by rw [inverse_twelve_k_sq]; have := le_refl (approximation_growth_bounds.E 4 R₀); have := approximation_growth_bounds.up (k := 4) (approximation_growth_bounds.card_sigma_le_bound hR hκ); have := approximation_growth_bounds.le_R_implies_le_E 4 hκ; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))⟩
  rw [← inverse_twelve_k_sq] at integer_null_vector_existence_result
  obtain ⟨κ, beta_plus_one_le_iter, secondary_hypotheses_implication⟩ := secondary_hypotheses_implication g c c0 R₀ hR hκ hcR
  obtain ⟨a, eval_rename_sum_exists, bounded_height_and_index_main_implication⟩ := bounded_height_and_index_main_implication (fin_g_coproduct g) _ (hR.E 1) (approximation_growth_bounds.card_sigma_le_bound hR hκ)
  rw [approximation_growth_bounds.E_add_cancel] at eval_rename_sum_exists
  suffices h : ∀ (τ : triplet_structure g) k η, hermite_reduction_conditions c τ → monotone_predicate_le (4 * m) k τ → bounded_growth_embeddings (4 * m) k τ η → ∃ N, bound_predicate τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, approximation_growth_bounds.approximate_function (k := 14) hR (by have := approximation_growth_bounds.up (k := 14) h_beta_le_iterate; have := approximation_growth_bounds.up (k := 14) eval_rename_sum_exists; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound),
      fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (analytic_zeta_polynomial_dependence_result g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, action_inv_right choice_q_H_pi_bound γ hk.1 ▸ (analytic_zeta_polynomial_dependence_result g γ⁻¹ _).1 N cN, hN⟩
  clear h_beta_le_iterate beta_plus_one_le_iter eval_rename_sum_exists inverse_twelve_k_sq e_map_i_idempotent hcR hκ hR G
  intro τ k η hr hk hh
  have left_kernel_of_one_minus_eps := integer_null_vector_existence_result τ k η hr hk hh
  obtain ⟨eta_pos, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (main_hypotheses_implication_lie_lattice_entry_bounds g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (le_H_plus_one_times_pi g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (period_domain_gaussian_sum_triple_product g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := exp_power_rule m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-cast_to_complex τ) _ s s0).2.1 g (d2 g τ hk.1)) hI eta_pos (fun c => by
    have : (s • theta_series_sum_theta_series_lie_algebra τ) (bilinear_form_shift_operator.unit_factor_two c) = s * rational_theta_series (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [rational_theta_series, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [bilinear_form_shift_operator.unit_factor_two]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have h_finrank_nonneg_2 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := bounded_height_and_index_main_implication _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (period_domain_gaussian_sum_triple_product g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (left_kernel_of_one_minus_eps i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((field_descent_valuation_3 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | cast_to_complex τ ∈ real_span_lie 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-cast_to_complex τ) _ _ t0).2.2 _ _ ((d0 _ _ (-cast_to_complex τ) _ s s0).2.2 _ _ fun σ hσ N triangular_action_conditions => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have dvd_map : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (eta2_over_eta3_cubed g σ τ u N mk triangular_action_conditions).1, fun ψ h i j => dvd_map.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((eta2_over_eta3_cubed g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => dvd_map.trans (h.2 i j)⟩))
  obtain ⟨N', cN, hN'⟩ := secondary_hypotheses_implication 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have perm_cond_apply : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have one_point_to_k : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd perm_cond_apply one_point_to_k ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have sum_of_coefficients : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have g_at_base : (0 : ℝ) ≤ g + Fintype.card (fin_g_coproduct g) := by positivity
  refine pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 (sum_bounded_by_pow p2
    (sum_bounded_by_pow p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact sum_bounded_by_pow p2 perm_cond_apply (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) one_point_to_k x0 (by positivity)

theorem bounded_exponent_existence_16 (choice_q_H_pi_bound : symplectic_action_axiom) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (lie_algebra_decomp : axiom_dimension_formula) (action_preserves_subspace_and_rank : axiom_equivariance) (phi_one_is_lift : approximation_growth_bounds.analytic_bound_hypothesis) (period_domain_gaussian_sum_triple_product : standard_and_rational_evaluation) (a_le_t_minus_invR_times_J_with_Q : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds)
    (c2 : bilinear_form_shift_operator.connected_component_subgroup) (total_scale : bilinear_form_shift_operator.submodule_operations_bound) (analytic_zeta_polynomial_dependence_result : form_preservation_diophantine) (existence_bound_lie_auxiliary : lie_algebra_growth_bound_property) (t1 : analytic_diophantine_approximation) (t2 : iterated_tower_bounds) (sum_bounded_by_next_growth : finite_set_containing_special_elements_property) (opaque_implication_3 : module_rank_bound_property) (implies_four_properties : polynomial_pairing) {g M R₀ : ℕ}
    (G : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M R₀) : ∃ e, e ≤ approximation_growth_bounds.E 16 R₀ ∧ approximation_growth_bounds.descent_with_bound g M e := by
  obtain ⟨hR, hκ⟩ := approximation_growth_bounds.graph_properties G
  obtain ⟨c, -, -, e_map_i_idempotent, c0, hcR, B, red, -⟩ := approximation_growth_bounds.graph_spectral_bound G
  have hM := G.compatible_structure_canonical_family.1
  have g1 := conjugate_root_of_unity_exists a_le_t_minus_invR_times_J_with_Q period_domain_gaussian_sum_triple_product c2 hM G.compatible_structure_canonical_family.2.1 B G.p_adic_main_theorem
  generalize all_valid_partitions_finset g M = 𝒯 at B
  obtain ⟨C, A, h_beta_le_iterate, hA, phi_one_is_lift⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ approximation_growth_bounds.E 12 R₀ ∧ C ≤ A ∧ approximation_growth_bounds.lie_lattice_approximation_property g c C :=
    ⟨_, _, le_rfl, le_rfl, phi_one_is_lift g c R₀ hR hκ c0 hcR⟩
  obtain ⟨κ, beta_plus_one_le_iter, sum_bounded_by_next_growth⟩ := sum_bounded_by_next_growth g c c0 R₀ hR hκ hcR
  obtain ⟨C₄, eval_rename_sum_exists, opaque_implication_3⟩ := opaque_implication_3 g M c 𝒯 B hM R₀ hR G.le.1 G.le.2
  obtain ⟨κ', h_a_le_t, implies_conjunction_of_properties⟩ := T.lie_alg_bound_with_roots choice_q_H_pi_bound choice_cp_log_q_bound galois_gl_finite_fiber_3 lie_algebra_decomp action_preserves_subspace_and_rank total_scale analytic_zeta_polynomial_dependence_result existence_bound_lie_auxiliary c0 red hR hκ hcR
  refine ⟨C₄ + (Fintype.card (fin_g_coproduct g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', approximation_growth_bounds.approximate_function (k := 15) hR (by have := approximation_growth_bounds.up (k := 15) h_beta_le_iterate; have := approximation_growth_bounds.up (k := 15) eval_rename_sum_exists; have := approximation_growth_bounds.up (k := 15) h_a_le_t; have := approximation_growth_bounds.up (k := 15) (approximation_growth_bounds.card_sigma_le_bound hR hκ); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound),
    fun τ₀ k h_bound_37 X hk₀ h_pos_inv_lam_pow h_subfield_le b0_minus_c_mul_b1_ne_zero h_remaining_17 => ?_⟩
  clear h_beta_le_iterate beta_plus_one_le_iter eval_rename_sum_exists h_a_le_t e_map_i_idempotent hcR hκ hR G
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((analytic_zeta_polynomial_dependence_result g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, g_inverse_lipschitz⟩ := action_preserves_subspace_and_rank g _ ((choice_q_H_pi_bound g).2.1 γ).1
  obtain ⟨𝔫, matrix_conjugate⟩ := e1 h_bound_37
  have cm := (e2 τ₀ hk₀.1).1
  have sc_inv_lam_pow_c := ((g_inverse_lipschitz _ _ matrix_conjugate).2.2 τ₀ hk₀.1).2.1 h_pos_inv_lam_pow
  have de := (g_inverse_lipschitz _ _ matrix_conjugate).2.1 γ rfl X h_remaining_17
  have theta_specialization := (g_inverse_lipschitz _ _ cm).1
  have fn := (g_inverse_lipschitz _ _ matrix_conjugate).1
  rw [← (choice_q_H_pi_bound g).1] at cm sc_inv_lam_pow_c theta_specialization
  have back := fun N h => action_inv_right choice_q_H_pi_bound γ hk₀.1 ▸ (analytic_zeta_polynomial_dependence_result g γ⁻¹ (multiplicative_action_instance γ.1 τ₀)).1 N h
  have inv_apply_2 : omega_is_good γ.1 * omega_is_good γ⁻¹.1 = 1 := mul_eq_one_comm.1 (norm_inv_unit γ)
  have le : 𝔫 ≤ minimal_sub_object (multiplicative_action_instance γ.1 τ₀) := fun Y hY => by
    have e : omega_is_good γ.1 * (omega_is_good γ⁻¹.1 * Y * omega_is_good γ.1) * (omega_is_good γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv inv_apply_2, ← mul_assoc, ← mul_assoc, inv_apply_2, one_mul, mul_assoc, inv_apply_2, mul_one]
    exact e ▸ (cm _).1 (h_subfield_le ((matrix_conjugate _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine b0_minus_c_mul_b1_ne_zero (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (matrix_over g ℚ)
  generalize multiplicative_action_instance γ.1 τ₀ = τ at *
  obtain ⟨v, boolean_component_weight, predicate_from_base_condition⟩ := phi_one_is_lift 𝔫 τ X hr sc_inv_lam_pow_c.1 de
  obtain ⟨τ₁, w, linear_form_in_ideal⟩ := t1 g 𝔫 τ X _ sc_inv_lam_pow_c.1 de.1 (predicate_from_base_condition _).1 (predicate_from_base_condition _).2
  obtain ⟨S, cS, hS⟩ := sum_bounded_by_next_growth τ X (Fintype.card (fin_g_coproduct g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := trace_bound_by_card_pow v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (boolean_component_weight p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := opaque_implication_3 τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨exponential_size_witness, t', τ', u', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk sc_inv_lam_pow_c de w linear_form_in_ideal
    obtain ⟨δ, hδ⟩ := red τ' a_le_t_minus_invR_times_J_with_Q.tgt
    exact ⟨τ', u', δ, a_le_t_minus_invR_times_J_with_Q, hS exponential_size_witness t' τ' δ a1 a2 a3 ackermann_bound_by_A (by rw [iterate_ack_four_le_ack_six]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((nat_exp_growth_bound cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), theta_specialization ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (minimal_sub_object τ₁).toSubmodule) (t := (minimal_sub_object τ).toSubmodule) (implies_four_properties g 𝔫 _ τ τ₁ sc_inv_lam_pow_c le ne w linear_form_in_ideal), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := implies_conjunction_of_properties 𝔫 τ τ₁ X N₁ sc_inv_lam_pow_c.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem symplectic_matrix_entry_coefficient_bound : approximation_growth_bounds.coefficient_bound_approximation_growth_bounds := coefficient_bound_from_hypothesis_f2 (recursive_finset.zmod_two_2 recursive_finset.spectrum_map_comp_3)

theorem submodule_operations_diophantine_bound_gaussian_sum_period_domain : bilinear_form_shift_operator.submodule_operations_bound := bilinear_form_shift_operator.Z.submodule_operations_diophantine_bound_matrix_diophantine_approximation recursive_finset.hR1

theorem frame_implies (f : Frame) : approximation_growth_bounds.final_estimate := abstract_structural_existence (recursive_finset.h_derivation_bounds f.complexification_tensor_lift_2 f.pade_approx_main f.analytic_coord_subalg f.gram_det f.galois_gl_finite_fiber_4 f.field_descent_valuation_4 f.lie_decomp) recursive_finset.filtered_filtration

theorem frame_with_hypothesis_implies (f : Frame) (lam_eq : approximation_growth_bounds.lie_algebra_divisibility_approximation_growth_bounds_2) : approximation_growth_bounds.combined_conditions_hold_approximation_growth_bounds := fun g M R₀ G => by
  have h := recursive_finset
  have c2 := h.edge_to_component h.hA1
  have d := h.standard_rational_eval f.complexification_tensor_lift_2 f.base_exists_all_c (h.hD1 f.complexification_tensor_lift_2)
  have phi_one_is_lift := analytic_bound_hypothesis_convergence f.complexification_tensor_lift_2 f.gram_det
  have analytic_zeta_polynomial_dependence_result := h.h_implication_3 f.hL2 f.axiom_equivariance_3
  have existence_bound_lie_auxiliary := lie_algebra_growth_bound_from_invariant_and_analytic f.gram_det phi_one_is_lift
  have main_hypotheses_implication_lie_lattice_entry_bounds := h.h_derivation_bounds f.complexification_tensor_lift_2 f.pade_approx_main f.analytic_coord_subalg f.gram_det f.galois_gl_finite_fiber_4 f.field_descent_valuation_4 f.lie_decomp
  have P := bilinear_form_shift_operator.main_implication_chain_result_bilinear_form_shift_operator h.hA1 (h.implication_chain_4 h.hA1 (h.coeff_map_3 h.hA2) (h.chain_link h.hB1 h.etale_lifting_3 h.p_adic_instances h.integrality_adjoint_kernel) h.spectrum_map_comp_3 c2
    (h.monotone_growth_cond h.valuation_compat_2 c2) h.lattice_domain_bound) (h.nonarch_absval_prop h.hA1 (h.ideal_to_etale h.homogeneous_ideal_mem)) (h.denom_clearing h.hA1)
  obtain ⟨a, a1, a2⟩ := bounded_exponent_existence_15 f.hL2 f.gram_det f.field_descent_valuation_4 d h.local_cont_diff_congruence (h.hD0 h.hA1) h.valuation_descend
    (bilinear_form_shift_operator.lie_subalgebra_diophantine_bound_bilinear_form_shift_operator_3 h.valuation_compat_2 bilinear_form_shift_operator.Z.submodule_diophantine_bound_matrix_diophantine_approximation submodule_operations_diophantine_bound_gaussian_sum_period_domain lam_eq (h.implies_euclidean_plane h.symmetric_von_mangoldt h.hR1) (bilinear_form_shift_operator.trace_integrality_from_structure_preservation P h.symmetric_von_mangoldt) (bilinear_form_shift_operator.self_adjoint_projection_bound_bilinear_form_shift_operator_3 h.symmetric_von_mangoldt h.hR1)) f.aut_trans_group_action c2
    (h.term_vzvylp f.complexification_tensor_lift_2 f.symplectic_inverse h.hF0) (h.field_descent_to_valuation f.field_descent_valuation_4 f.lie_lattice_transfer d) analytic_zeta_polynomial_dependence_result symplectic_matrix_entry_coefficient_bound main_hypotheses_implication_lie_lattice_entry_bounds (T.conclusion_lie_lattice_entry_bounds_2 f.analytic_coord_subalg f.lie_decomp d submodule_operations_diophantine_bound_gaussian_sum_period_domain existence_bound_lie_auxiliary main_hypotheses_implication_lie_lattice_entry_bounds) G
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := bounded_exponent_existence_16 f.hL2 f.analytic_coord_subalg f.galois_gl_finite_fiber_4 f.lie_decomp f.axiom_equivariance_3 phi_one_is_lift d f.aut_trans_group_action c2 submodule_operations_diophantine_bound_gaussian_sum_period_domain analytic_zeta_polynomial_dependence_result existence_bound_lie_auxiliary
    (h.analytic_approx_3 f.complexification_tensor_lift_2 f.pade_approx_main f.gram_det f.block_decomp_2 f.intertwining_data f.saturation_subalgebra_3 f.galois_gl_finite_fiber_4)
    (h.iterated_tower_bounds_3 f.hL2 f.pade_approx_main f.gram_det f.field_descent_valuation_4 f.axiom_equivariance_3 f.symplectic_inverse f.lie_lattice_transfer (h.hK0 h.hR1) h.hK1)
    (T.finite_set_containing_special_elements_main f.complexification_tensor_lift_2 f.hL2 f.pade_approx_main f.analytic_coord_subalg f.gram_det f.galois_gl_finite_fiber_4 f.field_descent_valuation_4 f.axiom_equivariance_3 phi_one_is_lift d submodule_operations_diophantine_bound_gaussian_sum_period_domain existence_bound_lie_auxiliary (T.conjugated_matrix_entry_bound_main f.complexification_tensor_lift_2 f.hL2 f.gram_det f.det_diophantine)
      (h.implication_chain_10 f.complexification_tensor_lift_2 f.pade_approx_main f.analytic_coord_subalg f.galois_gl_finite_fiber_4 f.lie_decomp)) (T.conclusion_lie_lattice_entry_bounds_3 f.hL2 d (h.spectrum_map_composition h.spectrum_map_comp_3)) (h.field_descent_to_polynomial f.complexification_tensor_lift_2 f.analytic_coord_subalg f.field_descent_valuation_4) G
  replace a1 := approximation_growth_bounds.up (k := 30) a1
  replace bound_iterated := approximation_growth_bounds.up (k := 30) bound_iterated
  generalize approximation_growth_bounds.E 30 R₀ = e at a1 bound_iterated ⊢
  refine ⟨fun τ k η h1 h2 => (a2 τ k η h1 h2).imp fun N hN => ⟨hN.1, hN.2.trans (pow_le_pow_right₀
    (by linarith [h2.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]) a1)⟩,
    fun τ k 𝔫 X h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨τ₁, k₁, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose⟩ := k_leq_R_bound τ k 𝔫 X h1 h2 h3 h4 h5
    exact ⟨τ₁, k₁, i_two_ge_one, inv_gamma_mul_eq_one.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) bound_iterated)), iterate_three_eq_compose, fun N₁ h =>
      (iterate_four_eq_compose N₁ h).imp fun N hN => ⟨hN.1, hN.2.trans (Nat.pow_le_pow_right (by omega) bound_iterated)⟩⟩

theorem lie_subalgebra_lattice_point_polynomial_bound (f : Frame) (gamma_existence_2 : N.reduction_main_conjunction) : lie_subalgebra_lattice_point_bound_property := fun g R₀ hR hκ => by
  have := N.positivity_siegel_theta_bound_2 g
  obtain ⟨κ, β, H⟩ := T.lie_alg_bound_with_roots f.hL2 f.analytic_coord_subalg f.galois_gl_finite_fiber_4 f.lie_decomp f.axiom_equivariance_3 submodule_operations_diophantine_bound_gaussian_sum_period_domain (recursive_finset.h_implication_3 f.hL2 f.axiom_equivariance_3)
    (lie_algebra_growth_bound_from_invariant_and_analytic f.gram_det (analytic_bound_hypothesis_convergence f.complexification_tensor_lift_2 f.gram_det)) (c := 1 / N.truncated_composition_in_kernel g) (by positivity)
    (fun τ h => ((gamma_existence_2 g).1 τ h).imp fun _ => (gamma_existence_2 g).2 _) (hR.E 1) (approximation_growth_bounds.le_R_implies_le_E 1 hκ) (by
      rw [one_div, inv_inv, N.truncated_composition_in_kernel]; exact Nat.cast_le.2 (approximation_growth_bounds.le_one_of_le_enum hR (by repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)))
  rw [approximation_growth_bounds.E_add_cancel] at β
  exact ⟨κ, approximation_growth_bounds.up β, H⟩

end matrix_quadratic_form_bounds.gaussian_sum_period_domain
