import Proofs.master_hypotheses_bundle
import Proofs.ackermann_growth_bounds
import Proofs.ackermann_approximation_bounds
import Proofs.lie_normalizer_bound_2
import Proofs.matrix_quadratic_bounds_2

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction
open matrix_quadratic_form_bounds approximation_growth_bounds

theorem ackermann_bound_by_A {x : ℕ} : ack 5 (x + 999) ≤ A 2 x ∨ x < 999 := (lt_or_ge x 999).symm.imp_left fun h => by
  have : x + 999 ≤ ack 6 x := le_trans (by nlinarith [Nat.pow_le_pow_right (show 0 < x by omega) (show 2 ≤ x by omega)]) (gl_scaling_invariance.approx_star x)
  exact ack_le_ack (by decide) this
theorem single_finsupp_probabilistic_independence_bounds {x : ℕ} (B : growth_param_conditions x) {k : ℕ} (h : k ≤ 400 := by decide) : E k x ≤ A 2 x :=
  ((E_ackermann5_bound (lt_ack_right 5 x).le k).trans (ack_le_ack le_rfl (by omega))).trans (ackermann_bound_by_A.resolve_right (not_lt.2 (le_trans (by decide) B)))
theorem sq_implies (finset_membership_characterization : ∀ g M, 0 < M → ∀ T, T ∈ all_valid_partitions_finset g M ↔ matrix_quadratic_form_bounds.number_theoretic_transfer.covering_set_property T) (good : base_data_existence_prop) (modular_form_norm_estimates : combined_conditions_hold_approximation_growth_bounds) (eqn : main_estimate_from_conditions) (alternative_bound_from_bundle_holds : large_radius_conclusion) (abstract_structural_existence : final_estimate)
    (witt_ideal : lie_normalizer_bound_property) (n1 : posdef_inverse_bound_matrix_quadratic_form_bounds_3) (square_cubic_bound : transform_inverse_bound) (triple_product_cubic_bound : matrix_set_entry_bound) : def_finite_stratification := fun g R B h => by
  have hM : 0 < 3 * approximation_growth_bounds.tag_of g := mul_pos three_pos (Nat.factorial_pos _)
  have m : 3 * approximation_growth_bounds.tag_of g ≤ A 4 R := gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) (gl_scaling_invariance.A_factorial_bound B ((ack_le_ack le_rfl (by omega)).trans
    (ackermann_bound_by_A.resolve_right (not_lt.2 (le_trans (by decide) B)))))
  have d3 : 3 ∣ 3 * approximation_growth_bounds.tag_of g := dvd_mul_right _ _
  have h_mu_property := good g _ hM (dvd_mul_left _ _)
  generalize 3 * approximation_growth_bounds.tag_of g = M at *
  have index_three : E 20 M ≤ A 6 R := ((E_monotone 20 m).trans (single_finsupp_probabilistic_independence_bounds (gl_scaling_invariance.tower_one_lower_bound B))).trans_eq gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence
  generalize E 20 M = b at h_mu_property index_three
  have f_preserves_bound := h_mu_property.tower_one_lower_bound
  have u : ∀ {a k}, a ≤ E k b → k ≤ 400 → a ≤ A 9 R := fun p q =>
    gl_scaling_invariance.up ((p.trans ((E_monotone _ index_three).trans (single_finsupp_probabilistic_independence_bounds (gl_scaling_invariance.tower_one_lower_bound B) q))).trans_eq gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence)
  obtain ⟨e1, e2⟩ := modular_form_norm_estimates g M b h_mu_property
  have lv : matrix_quadratic_form_bounds.number_theoretic_transfer.OpSubgroupStructure g M := ⟨dvd_trans ⟨4, rfl⟩ h_mu_property.dvd, ⟨_, h_mu_property.compatible_structure_canonical_family, finset_membership_characterization g M hM⟩, h_mu_property.p_adic_main_theorem, _, e1⟩
  have t := alternative_bound_from_bundle_holds g M _ lv ⟨h_mu_property.mono (E_geq_R_monotone_lower_bound 30 b), e1, (eqn g M b h_mu_property lv).mono (up le_rfl)⟩
  rw [E_add_cancel] at t
  have c := abstract_structural_existence g M _ (f_preserves_bound.E _) (le_R_implies_le_E _ h_mu_property.g_le_b) hM (le_R_implies_le_E _ h_mu_property.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) t
  rw [E_add_cancel] at c
  have io : Fintype.card (fin_g_coproduct g) ≤ E 1 b := by
    rw [Fintype.card_sum, Fintype.card_fin]; exact le_one_of_le_enum f_preserves_bound (.add (.le_of_le_R h_mu_property.g_le_b) (.le_of_le_R h_mu_property.g_le_b))
  have ad_scaling_real_extended : (0 : ℝ) < 1 / matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g := one_div_pos.2 (by exact_mod_cast matrix_quadratic_form_bounds.N.positivity_siegel_theta_bound_2 g)
  obtain ⟨c₁, p1, existence_bound_nat_param⟩ := square_cubic_bound g _ ad_scaling_real_extended b f_preserves_bound h_mu_property.g_le_b (by rw [one_div, inv_inv]; exact_mod_cast h_mu_property.red.2.2)
  obtain ⟨c₂, p2, s1⟩ := n1 (fin_g_coproduct g) c₁ existence_bound_nat_param.1 _ (f_preserves_bound.E 2) (up io) p1
  rw [E_add_cancel] at p2
  have abs_le_one_cases := lt_min existence_bound_nat_param.1 s1.1
  obtain ⟨C, two_pow_le_ack_three, iterated_ack_right_bound⟩ := triple_product_cubic_bound (fin_g_coproduct g × fin_g_coproduct g) _ (pow_pos abs_le_one_cases 2) _ (f_preserves_bound.E 4) (by
    rw [Fintype.card_prod]; exact approximate_function f_preserves_bound (.mul (.le_of_le_R (up io)) (.le_of_le_R (up io)))) (by
    rw [← inv_pow]
    refine ninety_nine_le_E_succ f_preserves_bound (.pow (.le_of_le_R (inv_pos.2 abs_le_one_cases).le ?_) .rational_num_bound)
    rcases min_choice c₁ c₂ with e | e <;> rw [e]
    exacts [le_E_up_real p1, p2])
  rw [E_add_cancel] at two_pow_le_ack_three
  exact ⟨u io (by decide), ⟨M, gl_scaling_invariance.up m, hM, (Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 3) (n := 4) (by decide) d3
    (dvd_trans ⟨16, rfl⟩ h_mu_property.dvd) :), ⟨_, _, h_mu_property.base⟩, h_mu_property.p_adic_main_theorem, _, u le_rfl (by decide), _, u le_rfl (by decide), c⟩,
    (witt_ideal g b f_preserves_bound h_mu_property.g_le_b).imp fun _ p => ⟨u p.1 (by decide), p.2⟩, _, c₁, c₂, C,
    ⟨ad_scaling_real_extended, fun τ m => (h_mu_property.red.1 τ m).imp fun _ => h_mu_property.red.2.1 _⟩, existence_bound_nat_param, s1, iterated_ack_right_bound, two_pow_le_ack_three.trans (Nat.cast_le.2 (u le_rfl (by decide)))⟩
end fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction
