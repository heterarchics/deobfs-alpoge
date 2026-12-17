module

public import Proofs.cell_distance_bound
public import Proofs.weighted_integral_cone
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.zmod_sieve_equidistribution
public import Proofs.smooth_number_construction
public import Proofs.distance_log_bound
public import Proofs.parameter_stability
public import Proofs.smooth_number_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem main_theorem_zeta_approximation (hS : uniform_nonempty_property) :
    ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → decreasing_truncated_sequence_prop m a → (∀ j μ, a j μ ≤ 1) → g.consistent_weighting a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.pairing_map i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : spectral_character_approximation.structure_with_cell_distance_bound w sc q a, ∀ X : product_finite_type → ZMod q, uniform_random_variable X →
        |norm_from_origin (ζ.Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n a a| ≤ 1 / sc.T ∧
          |inner_product_form (ζ.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) - single_weight_integral_sum sc.n a| ≤ 1 / sc.T ∧
          w.approximation_sequence (ζ.Y X) sc.G sc.G (1 / sc.T) := by
  obtain ⟨cS, hSt⟩ := smooth_number_approximation.dist_bound_by_inverse_T hS
  obtain ⟨tower_height_base, hb_ne_zero⟩ := smooth_number_approximation.stability_under_parameter_change hS
  obtain ⟨cN, mem_adjoin_inverse_eval⟩ := smooth_number_approximation.main_existence_theorem_smooth_number_approximation hS
  obtain ⟨nat_seq_to_real_seq, hIn⟩ := smooth_number_approximation.existence_of_refined_parameters hS (tower_height_base + cN)
  refine ⟨cS + tower_height_base + nat_seq_to_real_seq, ?_⟩
  intro w sc g hR hG q₀ hq₀ mem_iunion_witness l L h_lift_mem_span hL a m hm hst hle hon h_ball_bound_2 q _ hq h_log_inverse_eq
  have h_set_eq_singleton : smooth_number_approximation.diophantine_approximation_triple (cS + tower_height_base + nat_seq_to_real_seq) sc g q₀ l L m a q :=
    ⟨hR, hG, hq₀, mem_iunion_witness, h_lift_mem_span, hL, hm, hst, hle, hon, h_ball_bound_2, hq, h_log_inverse_eq⟩
  obtain ⟨h_quadratic_form_lattice_bounds, h_component_weight_3, hypothesis_3, h_g_le_iterate, Q₀, _, prod_monic, h_q0_bound, h_log_bound_158, ⟨J₀⟩⟩ := hIn w sc g q₀ l L m a q (h_set_eq_singleton.mono (by omega))
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have entropy_dual_neg : ∀ X : product_finite_type → ZMod q, uniform_random_variable X → ∃ B₀ : product_finite_type → ZMod Q₀, uniform_random_variable (shifted_pair B₀ X) := by
    intro X hX
    obtain ⟨E, hE, hi⟩ := exists_independent_rename (ZMod Q₀) hX.1
    exact ⟨E, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, hX, hi⟩⟩
  refine ⟨{ toapproximation_data_field_sieve_construction := approximation_data_field_sieve_construction.proj (smooth_number_approximation.eventually_exists_b_g J₀ q), cell := ?_ }, ?_⟩
  · intro Q _ hQ h_log_eq J B X hBX
    have h_proper_analytic_36 : uniform_random_variable (shifted_pair B X) := hBX
    obtain ⟨B₀, hB₀⟩ := entropy_dual_neg X (indep_pair_iff_probabilistic_independence_bounds_3.1 h_proper_analytic_36).2.1
    show dist _ ((approximation_data_field_sieve_construction.proj (smooth_number_approximation.eventually_exists_b_g J₀ q)).Y X ⊞₂ _) ≤ _
    rw [approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj _ B₀ X hB₀, smooth_number_approximation.product_index_Y_evaluation]
    have h1 := hSt w sc g q₀ l L m a q (h_set_eq_singleton.mono (by omega)) Q hQ h_log_eq J B X h_proper_analytic_36
    have h2 := hb_ne_zero (tower_height_base + cN) (by omega) w sc g q₀ l L m a q (h_set_eq_singleton.mono (by omega)) h_quadratic_form_lattice_bounds h_component_weight_3 hypothesis_3 Q hQ h_log_eq
      Q₀ prod_monic h_log_bound_158 J J₀ B B₀ X h_proper_analytic_36 hB₀
    have h3 : dist (preserves_truncation X (J.Y (shift_label B (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B)
        (preserves_truncation X (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ 3 / (4 * sc.T) := by
      refine (op_lipschitz _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2
    have h4 : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) ≤ 1 / sc.T := by
      have valuation_subring_integral : 0 < sc.T := by linarith
      have : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
      exact this.le
    exact (dist_triangle _ _ _).trans ((add_le_add h1 h3).trans h4)
  · intro X hX
    obtain ⟨B₀, hB₀⟩ := entropy_dual_neg X hX
    show |norm_from_origin ((approximation_data_field_sieve_construction.proj (smooth_number_approximation.eventually_exists_b_g J₀ q)).Y X) ^ 2 - _| ≤ _ ∧
      |inner_product_form ((approximation_data_field_sieve_construction.proj (smooth_number_approximation.eventually_exists_b_g J₀ q)).Y X) _ - _| ≤ _ ∧
      w.approximation_sequence ((approximation_data_field_sieve_construction.proj (smooth_number_approximation.eventually_exists_b_g J₀ q)).Y X) _ _ _
    rw [approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj _ B₀ X hB₀, smooth_number_approximation.product_index_Y_evaluation]
    have hA1 : 1 ≤ (smooth_number_approximation.rescaled_structure sc (tower_height_base + cN) h_quadratic_form_lattice_bounds h_component_weight_3).T := by show (1 : ℝ) ≤ 4 * sc.T; linarith
    have h_sign_map : (q : ℝ) * (smooth_number_approximation.rescaled_structure sc (tower_height_base + cN) h_quadratic_form_lattice_bounds h_component_weight_3).T ^ cN ≤ Q₀ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans h_q0_bound
    obtain ⟨hn, hip, y, hy, hd⟩ := mem_adjoin_inverse_eval w _ g q₀ l L m a q (hypothesis_3.mono (by omega)) Q₀ h_sign_map h_log_bound_158 J₀ B₀ X hB₀
    have h_indep_family_2 : 1 / (smooth_number_approximation.rescaled_structure sc (tower_height_base + cN) h_quadratic_form_lattice_bounds h_component_weight_3).T ≤ 1 / sc.T := by
      show 1 / (4 * sc.T) ≤ 1 / sc.T
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have h_iso : (smooth_number_approximation.rescaled_structure sc (tower_height_base + cN) h_quadratic_form_lattice_bounds h_component_weight_3).G ^ 10 ≤ sc.G := by
      show (max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))) ^ 10 ≤ sc.G
      rcases le_total (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) with h | h
      · rw [max_eq_right h, smooth_number_approximation.tenth_root_power_identity (by linarith [sc.t_upper_bound])]
      · rw [max_eq_left h]; exact h_g_le_iterate
    replace hy := hy.mono h_iso h_iso
    exact ⟨hn.trans h_indep_family_2, hip.trans h_indep_family_2, y, hy, hd.trans h_indep_family_2⟩

theorem main_theorem_zeta_smoothness (hS : uniform_nonempty_property) :
    ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → decreasing_truncated_sequence_prop m a → (∀ j μ, a j μ ≤ 1) → g.consistent_weighting a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.pairing_map i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : spectral_character_approximation.structure_with_cell_distance_bound w sc q a, spectral_character_approximation.zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
  obtain ⟨c, hc⟩ := main_theorem_zeta_approximation hS
  refine ⟨c, ?_⟩
  intro w sc g hR hG q₀ hq₀ mem_iunion_witness l L h_lift_mem_span exp_nilpotent_intertiner a m hm ha imaginary_part_inequality hon h_ball_bound_2 q _ hq hlq
  obtain ⟨ζ, hζ⟩ := hc w sc g hR hG q₀ hq₀ mem_iunion_witness l L h_lift_mem_span exp_nilpotent_intertiner a m hm ha imaginary_part_inequality hon h_ball_bound_2 q hq hlq
  exact ⟨ζ, ⟨fun X hX => (hζ X hX).1, fun X hX => (hζ X hX).2.1, fun X hX => (hζ X hX).2.2⟩⟩

end spectral_character_approximation.jacobian_chart_compatibility_lifting
