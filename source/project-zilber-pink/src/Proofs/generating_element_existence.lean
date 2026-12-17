import Proofs.scaled_evaluation_vanishing
import Proofs.automorphic_transfer_chain_2
import Proofs.prime_vanishing_lift

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.analytic_coordinate_subalgebra augmented_filter_structure
open theta_series_lie_algebra (co)
open theta_series_lie_algebra.good_uniformization_hypotheses (nonvanishing_product_set dx_ratio_eq_co_ratio)

theorem inst_mem_setOf (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (d : submodule_correspondence_property) (t : local_contractibility) (lc : compact_intersection_finiteness) (cut : dependence_transfer_lemma) : uniqueness_via_bilinear_form := by
  classical
  intro g r M B κ _ θ c h_main_conditions b_element 𝒯 l x Δ k u M0 block_matrix_type h_mu_property b monomial_to_poly fiber_norm_scaling e2_matrix_product fb kappa_injective analytic hb p m u0
  obtain ⟨G, Φ, π, gl_int_to_matrix_R⟩ := to_transfer_data a y d t lc (map_to_V a).delta_eq_difference M0 block_matrix_type fiber_norm_scaling
  obtain ⟨c₀, 𝒰, c0, proj_omega_action, un⟩ := equiv_extension_preserves_injectivity a y (map_to_V a) M0 h_mu_property b monomial_to_poly (gl_int_to_matrix_R.im.2 m)
  obtain ⟨U, o⟩ := un _ G Φ π gl_int_to_matrix_R e2_matrix_product
  have h_analytic_theta : ∀ c, AnalyticOnNhd ℂ (fun v => slice_by_index (co M) θ (Φ v) c) G.X := fun k v m => ((o.analytic v m).1 k.1).mul ((o.analytic v m).2 k.2)
  have n0 := monomial_to_poly.ne p (gl_int_to_matrix_R.im.2 m)
  obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨o.om, o.x, o.zero_set_periodic_point_existence, o.conn⟩
  clear o un fiber_norm_scaling
  generalize slice_by_index (co M) θ = Θ at *
  generalize shifted_set l x = W at *
  have i : ∀ v ∈ G.X, Φ v ∈ W := fun v m => gl_int_to_matrix_R.im.1.le ⟨v, m, rfl⟩
  have key : ∀ k u, AnalyticOnNhd ℂ (fun v => u (Φ v)) G.X → height_bound_condition_valuation_equivalence_asymptotics W Θ k u → base_change_data W Θ (∏ c ∈ 𝒰, X c) k u := fun k u analytic hb =>
    ⟨hb, theta_pair_proportional_vectors (property_from_element a) gl_int_to_matrix_R c0 m proj_omega_action one_le_I_one one_le_two_pow_nat positive_definite_preserved_by k_times_Co_le h_analytic_theta analytic hb.1 hb.2 membership_characterization_bounded_height_polynomials_and_eigenform_existence⟩
  refine cut _ _ _ _ _ _ _ _ _ fb m (by simpa only [map_prod, eval_X] using proj_omega_action.2) n0 kappa_injective (fun c => key 1 _ (h_analytic_theta c) ⟨fun _ _ _ _ s e => by simp [e], 1,
    fun x _ => by simpa using norm_le_pi_norm (Θ x) c⟩) (fun L h => key k _ (fun v m => (analytic _ Φ v (gl_int_to_matrix_R.analytic v m).1
      ((G.op.eventually_mem m).mono i)).add (theta_series_lie_algebra.good_uniformization_hypotheses.P.analyticAt_eval_mvPolynomial (analyticAt_pi_iff.2 fun c => h_analytic_theta c v m) L))
        ⟨fun x j x' j' s e => by simp only [hb.1 x j x' j' s e, e, val_eval_in_subring h, mul_add], ?_⟩) u0
  obtain ⟨⟨C, c⟩, C', c'⟩ := And.intro hb.2 (homogeneous_polynomial_norm_bound h)
  exact ⟨C + C', fun x j => (norm_add_le _ _).trans ((add_le_add (c x j) (c' _)).trans_eq (add_mul _ _ _).symm)⟩
end diophantine_approximation_bounds_7.direct_sum_decomposition
