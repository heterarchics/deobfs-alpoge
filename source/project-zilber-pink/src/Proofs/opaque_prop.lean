import Proofs.analytic_weierstrass_division
import Proofs.analytic_weierstrass_matrix
import Proofs.vanishing_predicate_transfer
import Proofs.iterated_power_tower
import Proofs.analytic_interpolation_path
import Proofs.symmetric_matrix_foundation_2
import Proofs.weierstrass_l_submodule

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.C
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses matrix_quadratic_form_bounds.noetherian_fiberwise_analysis matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.vanishing_ideal_cone_geometry Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem opaque_prop_from_hypotheses (h_degree_bound_3 : degree_bound_closure_properties_approximation_growth_bounds) (matrix_to_complex : transcendence_approximation_main.existence_of_bound_fast_growing_bounds_algebraic_2) (rational_modular_growth : rational_point_modular_growth) (h_main_implication : strip_domain_existence) : property_with_bound := by
  classical
  rintro g M b - hb ⟨I, _, _, L, K, τ, s, c1, c2, abs_le_one_cases, main_result_step_three, linear_bound_coefficient, main_result_final, main_classification_result, secondary_classification_result⟩ δ e V he ⟨𝒢, h_main_conjunction, rfl⟩ T S v hT hS hc
  have al := zero_count_main.A.number_field_extension_bound_main
  obtain ⟨F, f1, f2⟩ := finite_subset_determines_variety_analytic_weierstrass 𝒢
  obtain ⟨c, matrix_right_inverse, matrix_left_inverse⟩ := valuation_comap_le (g := g)
  obtain ⟨X, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, n_is_positive_choice_cardinality_bounds⟩ := rational_num_bound al δ e (unfolding_x _ _ ▸ hb)
  have witt_trunc_lift : ∀ t, sym (restrict_upper (τ t)) = τ t := fun t => sym_is_symm_inv (linear_bound_coefficient t).1.1
  have hs : ∀ t, restrict_upper (τ t) ∈ transcendence_flatness_framework g := fun t => show sym _ ∈ symm_implies g from (witt_trunc_lift t).symm ▸ (linear_bound_coefficient t).1
  have cd : Fintype.card (doubled_fin_pair g) = 16 * g ^ 4 := by simp; ring
  choose k unit_shift_lemma pair_four_eq_neg_2 using fun n : F => (h_main_conjunction n.1 (f1 n.2)).1
  choose! tt ht using fun p hp => main_result_final p (hS p hp).2.1
  obtain ⟨_, a1, _, a2, a3⟩ := floor_log_theta_inverse_over_f (φ := fun (n : F) z => eval (rational_theta_series M (sym z)) n.1) (cf := fun l a z => eval z (c l a))
    analytic_weierstrass_division_claim al matrix_to_complex K (y := fun t => restrict_upper (τ t)) (continuous_pi fun p => abs_le_one_cases.matrix_elem _ _)
    (fun t t' h => main_result_step_three ((witt_trunc_lift t).symm.trans ((congrArg sym h).trans (witt_trunc_lift t'))))
    (fun n t => (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
      (rational_modular_growth g fun j => ((i j : ℕ) : ℚ) / M).1.1 _ (hs t))) (fun l a t => AnalyticOnNhd.eval_mvPolynomial _ _ trivial)
    (u := ∑ n : F, fun t => ‖eval (fun i => s t * rational_theta_series M (τ t) i) n.1‖ ^ 2) (sum_mem fun n _ => (al.1 I L 0 _).1 X c0_prime_bound
      ((h_degree_bound_3 I L _ 0 _ 0).2.2.1 ((h_degree_bound_3 I L b δ 0 0).2.2.2.1 _ _ n.1 secondary_classification_result ((pair_four_eq_neg_2 n).totalDegree_le.trans (unit_shift_lemma n)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      refine forall_congr' fun n => ?_
      rw [hom_preserves_smul (pair_four_eq_neg_2 n), witt_trunc_lift]
      simp [(linear_bound_coefficient t).2])
    (fun l a => (h_degree_bound_3 I L b 4 0 0).2.2.2.1 _ (fun (p : finset_inr_univ g) t => τ t p.1.1 p.1.2) (c l a) (fun p => main_classification_result _ _) (matrix_right_inverse l a)) n0_times_c0_cubed_bound
    (c2 _ .inr X (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t a => v (τ t) a.1 a.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [matrix_left_inverse, witt_trunc_lift, ht p hp]
      exact ⟨fun n => (hS p hp).1.2 _ (f1 n.2), (bilinear_form_integer_cast_equivalence _ _).1 (hS p hp).2.2.1, fun a => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)), cd, n_is_positive_choice_cardinality_bounds,
        ← unfolding_x]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 delta_le_v0_times_two_pow_T))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have := vanishing_implies_Q_holds (Q := fun d σ => (∀ P ∈ 𝒢, eval (rational_theta_series M σ) P = 0) ∧ peirce_condition (twisted_product_property d) (lie_ideal_dimension_bounds σ))
    (fun d z h => ⟨f2 _ h.1, (matrix_left_inverse d z).1 h.2⟩) ((h_main_implication g).1.mem_nhds (hs _)) a3
  rw [witt_trunc_lift, ht p hp, ht q hq] at this
  exact ⟨p, hp, q, hq, analytic_path_existence_analytic_germ_subspace _ _ _ this⟩

end approximation_growth_bounds.C
