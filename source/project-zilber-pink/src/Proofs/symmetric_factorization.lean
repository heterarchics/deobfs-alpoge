import Proofs.sym_analytic_continuity
import Proofs.block_diagonal_matrix_2
import Proofs.analytic_deformation_zeros
set_option autoImplicit false
noncomputable section
namespace good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
open Matrix Complex Filter Topology matrix_quadratic_form_bounds theta_series_lie_algebra
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym restrict_upper)
open MvPolynomial (X aeval rename)
open approximation_growth_bounds (growth_param_conditions E)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (sym_preserves_symmetry proj_invariant_under_embed add_embed_stays_in_set)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport

theorem many_hypotheses_implies (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (ci : good_uniformization_hypotheses.analytic_inverse_function_theorem_symmetric_matrix_foundation_3) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (bound_iterated : germ_valuation_axioms) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability)
    (good : main_prop_statement_good_triples_height) (finite_ideal_generator_completeness_group_representation_bounds : finite_ideal_generator_completeness_good_triples_height) : symmetric_determinant_vanishing := by
  rintro g M lv r R amf_construction T₀ hT₀ c₀ kernel_nonzero v ⟨y, one_le_y_x, y0_in_domain_X, y2, h_zero_set_cover⟩
  have h_mono_bound_5 : OpSubgroupStructure 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (approximation_growth_bounds.E_mono_left (by norm_num) _)).trans lv.2⟩
  have h_mu_property := (good g M h_mono_bound_5).good
  have b := graded_alg_hom_iterated g r M _ _ h_mu_property
  have U := height_bound_and_fiber_analysis.teichm_ller_lift choice_q_H_pi_bound delta_eq_difference h_main_implication double_poly_map ad_J_is_idempotent_cubed bound_iterated b
  obtain ⟨𝓔, A_succ2_E1, E2⟩ := finite_ideal_generator_completeness_group_representation_bounds g M h_mono_bound_5 r R amf_construction (none, c₀ none)
  have one : 1 ≤ E 10 R := approximation_growth_bounds.le_R_implies_le_E 10 ((approximation_growth_bounds.le_R_implies_le_E 95 lv.1).trans amf_construction.1)
  have two : E 9 R ≤ E 10 R := approximation_growth_bounds.E_mono_left (by norm_num) R
  generalize E 9 R = N' at A_succ2_E1 two
  generalize E 10 R = N at h_zero_set_cover one two
  clear lv h_mono_bound_5 amf_construction
  obtain ⟨S, s1, s2⟩ := exists_symmetric_matrix_for_orbit_form (fun o => log (theta_series_lie_algebra.co M T₀ (none, c₀ none) / theta_series_lie_algebra.co M T₀ (o, c₀ o)) / (2 * Real.pi * I))
    (by rw [div_self (kernel_nonzero none), log_one, zero_div])
  obtain ⟨T, eT⟩ : ∃ T, T = T₀ + corner_pair g S := ⟨_, rfl⟩
  have hT : T ∈ extended_siegel_domain g r := eT ▸ add_embed_stays_in_set hT₀ s1
  have zero_label : delta_i T = delta_i T₀ := eT ▸ proj_invariant_under_embed _ _
  have complex_test_function : ∀ o, cross_block_apply T o = cross_block_apply T₀ o := fun o => congrArg (· *ᵥ orbit_embedding o) (by rw [eT]; ext i j; simp [twist_unit])
  have c_k_in_T : ∀ p : coefficient_sum_type g r M, theta_series_lie_algebra.co M T p = y 0 p * theta_series_lie_algebra.co M T₀ (none, c₀ none) := fun ⟨o, c⟩ => by
    have a1 : theta_series_lie_algebra.co M T (o, c) = theta_series_lie_algebra.co M T₀ (o, c) * ex (imag_det_def S o) := by
      rw [eT, ← perturbed_at_one, (perturbed_co_factorization hT₀ isSymm_zero rfl s1 1).2, co_gaussian_formula hT₀.1, mul_assoc, ← torus_fourier_theta_series.exp_addition_formula]
      simp [cross_block_apply, quadratic_form_bottom_block, twist_unit, imag_det_def]
    rw [a1, s2, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (kernel_nonzero none) (kernel_nonzero o)), y0_in_domain_X]
    ring
  have u0 : ∀ o, y 0 (o, c₀ o) = 1 := fun o => by rw [y0_in_domain_X]; exact div_self (kernel_nonzero o)
  have n1 : ∀ o, theta_series_lie_algebra.co M T (o, c₀ o) ≠ 0 := fun o => by rw [c_k_in_T, u0, one_mul]; exact kernel_nonzero none
  have n0 := n1 none
  have ye : ∀ k, y 0 k = theta_series_lie_algebra.co M T k / theta_series_lie_algebra.co M T (none, c₀ none) := fun k => by
    rw [c_k_in_T, c_k_in_T, u0, one_mul, mul_div_cancel_right₀ _ (kernel_nonzero none)]
  have ring_hom_agreement_on_vanishing_elements : ∀ p c, y 0 p = growth_factor_growth_sequence_moments M (c₀ none) (delta_i T₀) c → v p = 0 := fun p c e =>
    (hasDerivAt_pi.1 y2 p).unique ((hasDerivAt_const _ (growth_factor_growth_sequence_moments M (c₀ none) (delta_i T₀) c)).congr_of_eventuallyEq
      ((h_zero_set_cover (X (.inr p) - X (.inl (some c))) ((strong_pred_sub _ _).mono one) (by rw [← y0_in_domain_X]; simpa [sub_eq_zero] using e)).mono
        fun s h => by simpa [sub_eq_zero] using h))
  have cn : ∀ c, y 0 (none, c) = growth_factor_growth_sequence_moments M (c₀ none) (delta_i T₀) c := fun c => by
    rw [y0_in_domain_X, growth_factor_growth_sequence_moments, ← co_none_eq hT₀.1, ← co_none_eq hT₀.1]
  rw [← y0_in_domain_X] at h_zero_set_cover
  have subspace_family_trivial : sym (restrict_upper T) = T := compatible_complex_real_algebra_structure.sym_is_symm_inv hT.1
  have v0 : restrict_upper T ∈ {v : upper_triangle_function (g + r) | sym v ∈ extended_siegel_domain g r} := show sym _ ∈ extended_siegel_domain g r by rwa [subspace_family_trivial]
  have xa := analyticAt_pi_iff.1 one_le_y_x
  have on : height_bound_and_fiber_analysis.is_pull_family {v : upper_triangle_function (g + r) | sym v ∈ extended_siegel_domain g r} (fun v => theta_series_lie_algebra.co M (sym v)) (none, c₀ none) (restrict_upper T) (y 0) :=
    ⟨v0, by simpa only [subspace_family_trivial] using n0, funext fun k => by simp only [F.proportional_entries_from, subspace_family_trivial, ye]⟩
  obtain ⟨ψ, combined_map_normalized_theta_component, psi_natAdd_succ_eq, combined_map_second_block⟩ := U.lift ci group_action_cocycle on
  have combined_map_first_component : ψ (y 0) = restrict_upper T := on.2.2 ▸ psi_natAdd_succ_eq.self_of_nhds
  have ne : ∀ k, theta_series_lie_algebra.co M T k ≠ 0 → ∀ᶠ s in 𝓝 0, y s k ≠ 0 := fun k hk =>
    (xa _).continuousAt.eventually_ne ((ye k).trans_ne (div_ne_zero hk n0))
  have off : ∀ᶠ s in 𝓝 0, bounded_prime_predicate (all_valid_partitions_finset g M) (y s) := by
    obtain ⟨⟨V, hV, a1⟩, -⟩ := b.off _ hT
    filter_upwards [V.eventually_all.2 fun c hc => ne _ (Finset.prod_ne_zero_iff.1 a1 c hc),
      eventually_all.2 fun o => ne _ (n1 o)] with s s1 s2
    exact ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 s1⟩, fun o => ⟨c₀ o, s2 o⟩⟩
  have fin_n_vector : ∀ (x : coefficient_sum_type g r M → ℂ) (f : MvPolynomial (Option (coefficient_sum_type g r M)) ℤ), aeval (Sum.elim (fun o : Option (separating_model_data g M) =>
      o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) (growth_factor_growth_sequence_moments M (c₀ none) (delta_i T₀))) x) (rename (fun o => o.elim (.inl none) .inr) f) =
      aeval (fun o : Option (coefficient_sum_type g r M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) x) f := fun x f => by
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext o; cases o <;> rfl
  have lt_def_2 : ∀ᶠ s in 𝓝 0, ∀ f ∈ 𝓔, aeval (fun o : Option (coefficient_sum_type g r M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) (y s)) f = 0 :=
    𝓔.eventually_all.2 fun f hf => (h_zero_set_cover _ (theta_function_properties_trace_identities_and_valuation_bounds.mono (rank_preserved_under_injective_rename (A_succ2_E1 f hf).1 _) two)
      (by rw [fin_n_vector, funext ye]; exact (A_succ2_E1 f hf).2 T hT n0)).mono fun s h => (fin_n_vector _ f).symm.trans h
  have p_lifts_to_ring : ∀ᶠ s in 𝓝 0, height_bound_and_fiber_analysis.is_pull_family {v : upper_triangle_function (g + r) | sym v ∈ extended_siegel_domain g r} (fun v => theta_series_lie_algebra.co M (sym v)) (none, c₀ none)
      (ψ (y s)) (y s) := by
    filter_upwards [off, lt_def_2, one_le_y_x.continuousAt.eventually combined_map_second_block] with s s1 s2 existence_bound_nat_param
    obtain ⟨τ, t1, t2, sum_bounded_by_next_growth⟩ := E2 (y s) s2 s1
    have := compatible_complex_real_algebra_structure.sym_is_symm_inv t1.1
    exact existence_bound_nat_param ⟨restrict_upper τ, show sym _ ∈ extended_siegel_domain g r by rwa [this], by simpa only [this] using t2,
      funext fun k => by simpa only [F.proportional_entries_from, this] using congrFun sum_bounded_by_next_growth k⟩
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun s => ψ (y s)) w 0 := ⟨_, (combined_map_normalized_theta_component.comp one_le_y_x).differentiableAt.hasDerivAt⟩
  have ln : HasDerivAt (fun s : ℂ => restrict_upper T + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (restrict_upper T)
  have sl : ∀ s : ℂ, sym (restrict_upper T + s • w) = T + s • sym w := fun s =>
    ((compatible_complex_real_algebra_structure.antisym_to_sym_linear _).map_add _ _).trans (congrArg₂ (· + ·) subspace_family_trivial ((compatible_complex_real_algebra_structure.antisym_to_sym_linear _).map_smul _ _))
  have action_preserves_C := analyticAt_pi_iff.1 (U.analytic _ v0)
  have main : ∀ p : coefficient_sum_type g r M, HasDerivAt
      (fun s : ℂ => theta_series_lie_algebra.co M (T + s • sym w) p / theta_series_lie_algebra.co M (T + s • sym w) (none, c₀ none)) (v p) 0 := fun p => by
    have a1 := ((action_preserves_C p).fun_div (action_preserves_C (none, c₀ none)) (by simpa only [subspace_family_trivial] using n0)).differentiableAt.hasFDerivAt
    have a2 := a1.comp_hasDerivAt_of_eq 0 hw combined_map_first_component.symm
    have a3 := a1.comp_hasDerivAt_of_eq 0 ln (by simp)
    rw [← (a2.congr_of_eventuallyEq (p_lifts_to_ring.mono fun s s1 => (congrFun s1.2.2 p).symm)).unique (hasDerivAt_pi.1 y2 p)]
    simp only [Function.comp_def, sl] at a3
    exact a3
  have d0 := (action_preserves_C (none, c₀ none)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln (by simp)
  simp only [Function.comp_def, sl] at d0
  generalize fderiv ℂ (fun v => theta_series_lie_algebra.co M (sym v) (none, c₀ none)) (restrict_upper T) w = D at d0
  have d1 := d0.continuousAt.eventually_ne (y := 0) (by simpa using n0)
  have t0 : delta_i (sym w : triplet_structure (g + r)) = 0 := by
    refine h_mu_property.base.derivative_injectivity (delta_i T) hT.2 _ (D / theta_series_lie_algebra.co M T (none, c₀ none)) ((sym_preserves_symmetry w).submatrix _) fun i => ?_
    have a1 := (main (none, i)).fun_mul d0
    rw [ring_hom_agreement_on_vanishing_elements _ _ (cn i), zero_mul, zero_add, zero_smul, add_zero] at a1
    rw [← co_none_eq hT.1, div_mul_comm]
    refine HasDerivAt.deriv (a1.congr_of_eventuallyEq ?_)
    filter_upwards [d1] with s s2
    rw [div_mul_cancel₀ _ s2, co_none_eq (hT.1.add ((sym_preserves_symmetry w).smul s))]
    rfl
  refine ⟨sym w, sym_preserves_symmetry w, t0, fun ⟨o, c⟩ => ?_⟩
  have a1 := (main (o, c)).fun_div (main (o, c₀ o)) (by simpa using ⟨n1 o, n0⟩)
  rw [ring_hom_agreement_on_vanishing_elements (o, c₀ o) _ ((u0 o).trans ((u0 none).symm.trans (cn _))), zero_smul, add_zero, ← ye (o, c₀ o), u0, mul_zero,
    sub_zero, mul_one, one_pow, div_one] at a1
  have a2 := theta_quotient_has_deriv_at_point (τ := delta_i T) hT.2 (cross_block_apply T o) (cross_block_apply (sym w) o) (s := 0) (c₁ := c₀ o) (by
    rw [zero_smul, add_zero]; exact left_ne_zero_of_mul (co_gaussian_formula (M := M) hT.1 o _ ▸ n1 o)) c
  rw [← zero_label, ← complex_test_function]
  refine (a1.unique (a2.congr_of_eventuallyEq ?_)).trans (by rw [zero_smul, add_zero])
  filter_upwards [d1] with s s2
  rw [div_div_div_cancel_right₀ s2, ← perturbed_at_zero, coefficient_ratio_equals_theta_quotient_ratio hT ⟨sym_preserves_symmetry w, t0⟩ isSymm_zero]

end good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
