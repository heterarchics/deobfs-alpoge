import Proofs.sym_analytic_continuity
import Proofs.germ_ring_evaluation
import Proofs.block_diagonal_matrix_2
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym restrict_upper)
open MvPolynomial (X aeval rename)

theorem derivation_root_of_unity_zero {𝒰 : Ultrafilter ℕ} (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) {ζ : ℂ} {n : ℕ}
    (h : ζ ^ (n + 1) = 1) : δ (fun _ => ζ : ℕ → ℂ) = 0 := by
  let G := gl_int_to_matrix_R 𝒰 fun _ => RingHom.id ℂ
  have a1 := δ.leibniz_pow (G ζ) (n + 1)
  rw [← map_pow, h, map_one, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← map_pow,
    ← map_natCast G, ← map_mul] at a1
  refine (mul_eq_zero.1 a1.symm).resolve_left ((_root_.map_ne_zero G).2 (mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero)
    (pow_ne_zero _ ?_)))
  rintro rfl
  simp at h

theorem epsilon_M_power_identity {M : ℕ} (M0 : 0 < M) : height_bounds_and_theta_series_approximation.epsilon_M M ^ (8 * M ^ 2 - 1 + 1) = 1 := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  rw [Nat.sub_add_cancel (show 0 < 8 * M ^ 2 by positivity), height_bounds_and_theta_series_approximation.epsilon_M, ex, ← Complex.exp_nat_mul]
  refine Eq.trans (congrArg exp ?_) Complex.exp_two_pi_mul_I
  push_cast
  field_simp

theorem charpoly_equality_under_symplectic_relation (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (c0 : good_uniformization_hypotheses.eigenvalue_bound_set) (ci : good_uniformization_hypotheses.analytic_inverse_function_theorem_symmetric_matrix_foundation_3) (dq : number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (double_poly_map : symplectic_embedding_axioms)
    (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (bound_iterated : germ_valuation_axioms) (good : base_data_existence_prop) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (gc : galois_equivariance_prop) (cl : prop_canonical_bound) : auxiliary_condition_b := by
  intro g
  obtain ⟨M₀, h₀, hM⟩ := good g
  refine ⟨M₀, h₀, fun M M0 hd r 𝒰 T pairing_eq_f_zero δ hT h1 h2 => ?_⟩
  obtain ⟨c', 𝒯, h_mu_property⟩ := hM M M0 hd
  have b := graded_alg_hom_iterated g r M c' 𝒯 h_mu_property
  have U := height_bound_and_fiber_analysis.teichm_ller_lift choice_q_H_pi_bound delta_eq_difference h_main_implication double_poly_map ad_J_is_idempotent_cubed bound_iterated b
  obtain ⟨𝔭, -, hp⟩ := (transfer_integral_closure g r).2.1
  obtain ⟨c₀, hc₀⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall (f := (𝒰 : Filter ℕ)) fun m => (b.off _ (hT m)).2 none)
  obtain ⟨𝓔, A_succ2_E1, E2⟩ := height_bound_and_fiber_analysis.exists_nonindep_polynomial dq (Y := extended_siegel_domain g r) (θ := theta_series_lie_algebra.co M) (ζ := height_bounds_and_theta_series_approximation.epsilon_M M)
    (O := fun x => bounded_prime_predicate 𝒯 x) (fun x o => (hp _ (hT 0)).2.1 ▸
      (cl g r M c' 𝒯 h_mu_property 𝔭 _ (hp _ (hT 0)).1).2.2.2 x o) (fun σ u p v => (gc g r M h_mu_property.compatible_structure_canonical_family.1 h_mu_property.p_adic_main_theorem σ (by
        rw [compatible_complex_real_algebra_structure.epsilon_M_exp_identity, map_pow]; exact congrArg (· ^ 4) u) p v).imp fun _ w => w.elim fun _ w => w.2) (none, c₀)
  have hz : δ (fun _ => height_bounds_and_theta_series_approximation.epsilon_M M : ℕ → ℂ) = 0 := derivation_root_of_unity_zero δ (epsilon_M_power_identity M0)
  have lattice_vector_bound : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ k, theta_series_lie_algebra.co M (T m) k ≠ 0 → ∀ᶠ m' in (𝒰 : Filter ℕ), theta_series_lie_algebra.co M (T m') k ≠ 0 :=
    eventually_all.2 fun k => (𝒰.em fun m => theta_series_lie_algebra.co M (T m) k ≠ 0).elim (fun h => .of_forall fun _ _ => h)
      fun h => h.mono fun _ a a' => absurd a' a
  filter_upwards [hc₀, lattice_vector_bound, analytic_extension_preserving_identities (δ := δ) c0 (fun m (o : Option (coefficient_sum_type g r M × coefficient_sum_type g r M)) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) (scaling_factor_existence (theta_series_lie_algebra.co M (T m))))
    (fun m o => o.elim 0 (pairing_eq_f_zero m)) {none} (by rintro (_ | j); exacts [hz, h1 j]) (by rintro _ rfl m; rfl)]
    with m n0 pm ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, n_is_positive_choice_cardinality_bounds⟩
  have subspace_family_trivial : sym (restrict_upper (T m)) = T m := compatible_complex_real_algebra_structure.sym_is_symm_inv (hT m).1
  have v0 : restrict_upper (T m) ∈ {v : upper_triangle_function (g + r) | sym v ∈ extended_siegel_domain g r} := show sym _ ∈ extended_siegel_domain g r by rw [subspace_family_trivial]; exact hT m
  let y : ℂ → coefficient_sum_type g r M → ℂ := fun s k => x s (some (k, (none, c₀)))
  have xa := analyticAt_pi_iff.1 x1
  have one_le_y_x : AnalyticAt ℂ y 0 := analyticAt_pi_iff.2 fun k => xa _
  have y0_in_domain_X : ∀ k, y 0 k = theta_series_lie_algebra.co M (T m) k / theta_series_lie_algebra.co M (T m) (none, c₀) := fun k => congrFun c0_prime_bound _
  have on : height_bound_and_fiber_analysis.is_pull_family {v : upper_triangle_function (g + r) | sym v ∈ extended_siegel_domain g r} (fun v => theta_series_lie_algebra.co M (sym v)) (none, c₀) (restrict_upper (T m)) (y 0) :=
    ⟨v0, by simpa only [subspace_family_trivial] using n0, funext fun k => by simp only [F.proportional_entries_from, subspace_family_trivial, y0_in_domain_X]⟩
  obtain ⟨ψ, combined_map_normalized_theta_component, psi_natAdd_succ_eq, combined_map_second_block⟩ := U.lift ci group_action_cocycle on
  have combined_map_first_component : ψ (y 0) = restrict_upper (T m) := on.2.2 ▸ psi_natAdd_succ_eq.self_of_nhds
  have ne : ∀ k, theta_series_lie_algebra.co M (T m) k ≠ 0 → ∀ᶠ s in 𝓝 0, y s k ≠ 0 := fun k hk =>
    (xa _).continuousAt.eventually_ne ((y0_in_domain_X k).trans_ne (div_ne_zero hk n0))
  have off : ∀ᶠ s in 𝓝 0, bounded_prime_predicate 𝒯 (y s) := by
    obtain ⟨⟨V, hV, a1⟩, a2⟩ := b.off _ (hT m)
    choose c hc using a2
    filter_upwards [V.eventually_all.2 fun c hc => ne _ (Finset.prod_ne_zero_iff.1 a1 c hc),
      eventually_all.2 fun o => ne _ (hc o)] with s s1 s2
    exact ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 s1⟩, fun o => ⟨c o, s2 o⟩⟩
  have lt_def_2 : ∀ᶠ s in 𝓝 0, ∀ f ∈ 𝓔, aeval (x s) (rename (Option.map (·, (none, c₀))) f) = 0 :=
    𝓔.eventually_all.2 fun f hf => n_is_positive_choice_cardinality_bounds _ (hc₀.mono fun m' hm' => by
      rw [MvPolynomial.aeval_rename, ← A_succ2_E1 _ (hT m') hm' f hf]
      congr 2
      funext o; cases o <;> rfl)
  have p_lifts_to_ring : ∀ᶠ s in 𝓝 0, height_bound_and_fiber_analysis.is_pull_family {v : upper_triangle_function (g + r) | sym v ∈ extended_siegel_domain g r} (fun v => theta_series_lie_algebra.co M (sym v)) (none, c₀) (ψ (y s)) (y s) := by
    filter_upwards [off, lt_def_2, delta_le_v0_times_two_pow_T, one_le_y_x.continuousAt.eventually combined_map_second_block] with s s1 s2 cancellation_mod_three existence_bound_nat_param
    obtain ⟨τ, t1, t2, sum_bounded_by_next_growth⟩ := E2 (y s) (fun f hf => by
      rw [← s2 f hf, MvPolynomial.aeval_rename]
      congr 2
      funext o
      cases o
      exacts [(cancellation_mod_three none rfl).symm, rfl]) s1
    have := compatible_complex_real_algebra_structure.sym_is_symm_inv t1.1
    exact existence_bound_nat_param ⟨restrict_upper τ, show sym _ ∈ extended_siegel_domain g r by rwa [this], by simpa only [this] using t2,
      funext fun k => by simpa only [F.proportional_entries_from, this] using congrFun sum_bounded_by_next_growth k⟩
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun s => ψ (y s)) w 0 := ⟨_, (combined_map_normalized_theta_component.comp one_le_y_x).differentiableAt.hasDerivAt⟩
  have ln : HasDerivAt (fun s : ℂ => restrict_upper (T m) + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (restrict_upper (T m))
  have sl : ∀ s : ℂ, sym (restrict_upper (T m) + s • w) = T m + s • sym w := fun s =>
    ((compatible_complex_real_algebra_structure.antisym_to_sym_linear _).map_add _ _).trans (congrArg₂ (· + ·) subspace_family_trivial ((compatible_complex_real_algebra_structure.antisym_to_sym_linear _).map_smul _ _))
  have action_preserves_C := analyticAt_pi_iff.1 (U.analytic _ v0)
  have main : ∀ j : coefficient_sum_type g r M × coefficient_sum_type g r M, theta_series_lie_algebra.co M (T m) j.2 ≠ 0 →
      HasDerivAt (fun s : ℂ => scaling_factor_existence (theta_series_lie_algebra.co M (T m + s • sym w)) j) (pairing_eq_f_zero m j) 0 := fun j hj => by
    have a1 := ((action_preserves_C j.1).fun_div (action_preserves_C j.2) (by simpa only [subspace_family_trivial] using hj)).differentiableAt.hasFDerivAt
    have a2 := a1.comp_hasDerivAt_of_eq 0 hw combined_map_first_component.symm
    have a3 := a1.comp_hasDerivAt_of_eq 0 ln (by simp)
    have a_le_t_minus_invR_times_J_with_Q : HasDerivAt (fun s => x s (some j)) (pairing_eq_f_zero m j) 0 := hasDerivAt_pi.1 n0_times_c0_cubed_bound (some j)
    rw [← (a2.congr_of_eventuallyEq ?_).unique a_le_t_minus_invR_times_J_with_Q]
    · simp only [Function.comp_def, sl] at a3
      exact a3
    filter_upwards [p_lifts_to_ring, ne _ hj, n_is_positive_choice_cardinality_bounds (X (some j) * X (some (j.2, (none, c₀))) - X (some (j.1, (none, c₀))))
      ((pm _ hj).mono fun m' hm' => by
        simp only [map_sub, map_mul, MvPolynomial.aeval_X, Option.elim, scaling_factor_existence]
        rw [div_mul_div_cancel₀ hm', sub_self])] with s s1 s2 cancellation_mod_three
    simp only [map_sub, map_mul, MvPolynomial.aeval_X] at cancellation_mod_three
    show _ = theta_series_lie_algebra.co M (sym (ψ (y s))) j.1 / theta_series_lie_algebra.co M (sym (ψ (y s))) j.2
    rw [congrFun s1.eq j.1, congrFun s1.eq j.2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ s1.2.1, eq_div_iff s2]
    exact sub_eq_zero.1 cancellation_mod_three
  refine ⟨sym w, sym_preserves_symmetry w, ?_, main⟩
  have d0 := (action_preserves_C (none, c₀)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln (by simp)
  simp only [Function.comp_def, sl] at d0
  generalize fderiv ℂ (fun v => theta_series_lie_algebra.co M (sym v) (none, c₀)) (restrict_upper (T m)) w = D at d0
  refine h_mu_property.base.derivative_injectivity (delta_i (T m)) (hT m).2 _ (D / theta_series_lie_algebra.co M (T m) (none, c₀)) ((sym_preserves_symmetry w).submatrix _) fun i => ?_
  have a1 := (main ((none, i), (none, c₀)) n0).fun_mul d0
  rw [h2, zero_mul, zero_add, zero_smul, add_zero] at a1
  rw [← (((bound_iterated g r).1 _ (hT m)).2.2.2 M (none, i)).2, div_mul_comm]
  refine HasDerivAt.deriv (a1.congr_of_eventuallyEq ?_)
  filter_upwards [ln.continuousAt.eventually_mem (U.op.mem_nhds (by simpa using v0)),
    d0.continuousAt.eventually_ne (by simpa using n0)] with s s1 s2
  have cancellation_mod_three : T m + s • sym w ∈ extended_siegel_domain g r := sl s ▸ s1
  rw [scaling_factor_existence, div_mul_cancel₀ _ s2, (((bound_iterated g r).1 _ cancellation_mod_three).2.2.2 M (none, i)).2]
  rfl

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
