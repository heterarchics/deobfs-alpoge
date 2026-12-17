import Mathlib
import Proofs.subfield_eval_algebraic_closure
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem main_result_12 (choice_q_H_pi_bound : symplectic_action_axiom) (action_preserves_subspace_and_rank : axiom_equivariance) (statement_bounded_integer_lifts_and_rational_submodules : symplectic_embedding_axioms) (hypothesis_9 : orbit_stabilizer_axioms) (h_submodule_prop : symplectic_action_axioms_theta_series_lie_algebra) (h_q_times_h1_exp_le_h1_pi : orbit_topology_axioms) (h_truncation_sub : analytic_range_containment) (germ : germ_existence_statement)
    (tan : auxiliary_condition_b) (least : minimality_of_lie_algebra) (fin : uniqueness_claim) (noetherian_implies_factorization_opaque : noetherian_operators_existence) (h_param_5 : transcendence_degree_bound_good_uniformization_hypotheses_3) (finite_gen_alg_trivial : analytic_zero_set_algebraicity) (noetherian_implies_matrix_connection_opaque : matrix_connection_existence) (matrix_eval_at_one : density_of_submonoid_orbit) (analytic_span_implication_opaque : norm_completeness_condition)
    (chain_rule_transfer : linear_independence_and_eigenvalue_property_good_uniformization_hypotheses_3) (derivation_aeval_chain_rule_adjoin_transcendence_transfer : algebraic_independence_transfer_property) {g r M L : ℕ} {c₀ : coefficient_sum_type g r M} (X : chart_data_structure g r M L c₀) (hΛ : ∀ γ ∈ star_preserves_lie_bracket g r M, fixes_low_vectors γ)
    {K : Subfield ℂ} (hKc : IsAlgClosed K) {𝒢 : Set (MvPolynomial (Fin X.n) ℂ)} (h𝒢 : 𝒢.Finite)
    (h_over_k : ∀ P ∈ 𝒢, Over K P) (h_extra_9 : Ideal.span 𝒢 = X.P)
    (hR : ∀ j, ∃ R, R ≠ 0 ∧ all_coeffs_over_subfield K R ∧ ∀ v ∈ X.U.Ω, eval_mod_p R (fun p => X.U.x v (X.C.f p)) (X.U.x v j) = 0)
    {z : ℕ} (D : Fin z → Derivation ℚ ℂ ℂ) (hK : ∀ t, t ∈ K ↔ ∀ j, D j t = 0) (σ : grid_pair (g + r) → ℂ)
    {v : upper_triangle_function (g + r)} (boolean_component_weight : v ∈ X.U.Ω) {y : matrix_over (g + r) ℂ} (hy : y.det ≠ 0)
    (threshold_le_u : y.toBlocks₁₂ = sym (fun p => σ p.1) * y.toBlocks₂₂)
    (h_d_eq_eval : ∀ j, y.map (D j) = y * ∑ k, D j (X.U.x v (X.C.f k)) • X.C.B k v)
    (hind : LinearIndependent ℂ fun j k => D j (X.U.x v (X.ι k))) :
    ∃ 𝔫, theta_series_lie_algebra.compatible_tau_lie 𝔫 (sym v) ∧
      (∀ j, ∃ Δ ∈ idempotent_trace_decomposition 𝔫 (sym v), one_point_from_gamma (F.proportional_entries_from (co M) c₀) (sym v) Δ = fun k => D j (X.U.x v (X.ι k))) ∧
      theta_series_lie_algebra.product_height 𝔫 (sym v) + z ≤ algebraic_independence_degree K σ + rank_in_subset K (co M (sym v)) ∧
      (∃ T₀ ∈ theta_series_lie_algebra.shifted_set 𝔫 (sym v), ∀ c k, co M T₀ k / co M T₀ c ∈ K) ∧
      ∀ 𝔮 T₁, theta_series_lie_algebra.good_sequence_properties 𝔮 T₁ → F.unit_avoidance_subset (extended_siegel_domain g r) (co M) K (sym v) ⊆ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set 𝔮 T₁) →
        ∃ γ ∈ star_preserves_lie_bracket g r M, ∃ exponential_size_witness, compatible_data (omega_is_good γ.1) 𝔫 exponential_size_witness ∧ exponential_size_witness ≤ 𝔮 ∧ theta_series_lie_algebra.good_sequence_properties 𝔮 (multiplicative_action_instance γ.1 (sym v)) := by
  classical
  have hW : ∀ u ∈ X.U.Ω, u ∈ X.C.W := fun u hu => X.full.all.1 ▸ hu
  have h_analytic_at_12 : ∀ u ∈ X.U.Ω, ∀ j, AnalyticAt ℂ (fun u => X.U.x u j) u := fun u hu => analyticAt_pi_iff.1 (X.U.analytic u hu)
  obtain ⟨n₁, n₂, a, hai, hn₁, h_algebraic_adjoin, h_last_component_2⟩ := h_param_5 _ _ _ K σ (fun k => co M (sym v) k / co M (sym v) c₀)
    fun q : topologically_generates (g + r) × topologically_generates (g + r) => y q.1 q.2
  obtain ⟨Q, data_structure_height_bounds_and_theta_series_approximation, s, gl_int_to_matrix_R, hS, hsa, hga, hQ, h_descent_approx, h_dual_result, transfer_result_2, f_eval_zero, hδ⟩ := derivation_aeval_chain_rule_adjoin_transcendence_transfer _ _ _ _ X.U X.v1 X.C K 𝒢 a
    (fun p => σ p.1) y v boolean_component_weight X.mu.sep X.full h𝒢 h_over_k (h_extra_9 ▸ X.zero_set_periodic_point_existence) hai
    (fun p => h_algebraic_adjoin _ (isAlgebraic_algebraMap (⟨σ p.1, (le_sup_right : _ ≤ K ⊔ _)
      (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))⟩ : ↥(K ⊔ Subfield.closure _))))
    (fun j => h_algebraic_adjoin _ (by
      obtain ⟨R, h1, h2, h3⟩ := hR j
      refine is_algebraic_monotone_subfield (sup_le_sup_left (Subfield.closure_mono ?_) K) (finite_gen_alg_trivial _ K (fun u p => X.U.x u (X.C.f p))
        (fun u => X.U.x u j) v R (analyticAt_pi_iff.2 fun p => h_analytic_at_12 v boolean_component_weight _) (X.C.p_adic_lift_bound v (hW v boolean_component_weight))
        (h_analytic_at_12 v boolean_component_weight j).continuousAt h1 h2 (Filter.mem_of_superset (X.U.isOpen.mem_nhds boolean_component_weight) h3))
      rintro _ ⟨p, rfl⟩
      obtain ⟨k, hk⟩ := X.cf p
      exact Or.inr ⟨k, by simp only [hk, (X.rat v boolean_component_weight).2]; rfl⟩)) (fun i j => h_last_component_2 (i, j)) hy threshold_le_u
  obtain ⟨⟨d_def_2, hdc_2, ha⟩, ⟨hs, hg⟩, h_solution_exists, house_one_le_one_house_function_and_theta_polynomials⟩ := id hS
  have sym_implies : ∀ w ∈ data_structure_height_bounds_and_theta_series_approximation, s w ∈ X.U.Ω := fun w hw => (h_solution_exists w hw).1.2.1
  have h_log_height_bound_11 : ∀ u ∈ X.U.Ω, (X.C.tower_fixed_subgroup u).det ≠ 0 := fun u hu => (X.C.ne _ (hW u hu)).2
  set c0 : (Fin n₁ ⊕ Fin n₂ → ℂ) → matrix_over (g + r) ℂ := fun w => gl_int_to_matrix_R w * (X.C.tower_fixed_subgroup (s w))⁻¹ with h_wd_decomp
  have hc0 : matrix_analytic_on ℂ c0 data_structure_height_bounds_and_theta_series_approximation := fun i j w hw => analytic_at_matrix_product (fun i j => hg i j w hw)
    (analytic_inverse_matrix_entries (fun i j => AnalyticAt.comp (g := fun u => X.C.tower_fixed_subgroup u i j) (X.C.matrix_analytic i j _ (sym_implies w hw)) (hs w hw))
      (h_log_height_bound_11 _ (sym_implies w hw))) i j
  have hcd : ∀ w ∈ data_structure_height_bounds_and_theta_series_approximation, (c0 w).det ≠ 0 := fun w hw => by
    simp only [c0, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (h_solution_exists w hw).2 (inv_ne_zero (h_log_height_bound_11 _ (sym_implies w hw)))
  have hD0 : ∀ j, matrix_fderiv ℂ c0 a (fun i => D j (a i)) = 0 := fun j => hδ (D j) (fun t ht => (hK t).1 ht j) (h_d_eq_eval j)
  obtain ⟨sk, μ, h_intro_var_66, hμ⟩ := noetherian_implies_matrix_connection_opaque _ _ K a (alternating_bilinear_form_siegel_parabolic_covering c0) hai transfer_result_2
  have hdn := matrix_eval_at_one _ _ _ K a c0 D sk μ hai hK
    (fun i j w hw => by rw [Set.mem_singleton_iff.1 hw]; exact hc0 i j a ha) (hcd a ha) h_intro_var_66 hμ hD0
  obtain ⟨homogeneous_submodule, hom⟩ := analytic_span_implication_opaque _ _ c0 data_structure_height_bounds_and_theta_series_approximation a sk μ d_def_2 hdc_2.isPreconnected ha hc0 hcd (fun i p q => by
    obtain ⟨-, P, hP, -, h⟩ := transfer_result_2 i p q
    exact ⟨_, h, P, hP, fun w hw => hw⟩) h_intro_var_66 (fun i k => (hμ i k).1) hdn
  set A := X.C.tower_fixed_subgroup v * y⁻¹ with normalized_cross_term
  have is_integral_y : A * y = X.C.tower_fixed_subgroup v := by rw [← hga, house_one_le_one_house_function_and_theta_polynomials, hsa]
  have hA : A.det ≠ 0 := fun h0 => h_log_height_bound_11 v boolean_component_weight (by rw [← is_integral_y, det_mul, h0, zero_mul])
  obtain ⟨e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := conjugation_preserves_structural_conditions d_def_2 ha hc0 hA hdn homogeneous_submodule hom
  have multi_index_state_construction := fin g r _ _ X.U X.v1 X.C Q data_structure_height_bounds_and_theta_series_approximation a s gl_int_to_matrix_R A X.mu X.full hS
  have hc : (fun w => A * gl_int_to_matrix_R w * (X.C.tower_fixed_subgroup (s w))⁻¹) = fun w => A * c0 w := funext fun w => Matrix.mul_assoc _ _ _
  simp only [hc] at multi_index_state_construction
  obtain ⟨S, Γ, 𝔩, 𝔫, hM, hn, cone_witt_cond, h_half_dim⟩ := multi_index_state_construction e2 g_inverse_lipschitz eventually_property_c_at_top
  rw [hsa] at h_half_dim
  obtain ⟨𝒩, h_up_result, hKN, -, hN⟩ := noetherian_implies_factorization_opaque _ K a hai
  have hch : ∀ j n, D j (X.U.x v n) = fderiv ℂ (fun u => X.U.x u n) v (fderiv ℂ s a fun i => D j (a i)) := fun j n => by
    have := (hN _ ((h_up_result _).2 (h_descent_approx n))).2.2.2 (D j) fun t ht => (hK t).1 ht j
    rw [fderiv_fun_comp (g := fun u => X.U.x u n) a (h_analytic_at_12 _ (sym_implies a ha) n).differentiableAt (hs a ha).differentiableAt,
      hsa] at this
    exact this
  obtain ⟨E, hE, homogeneous_form_eval_diophantine_approximation_main_2⟩ := (chain_rule_transfer _).1 _ _ z (sym v) (fun i => alternating_bilinear_form_siegel_parabolic_covering (fun w => A * c0 w) i a) (fun j i => D j (a i))
    (fun i => by
      rw [e1]
      exact (chain_rule_transfer _).2 _ _ A y _ (is_integral_y ▸ h_log_height_bound_11 v boolean_component_weight) threshold_le_u (is_integral_y ▸ X.C.flag v boolean_component_weight) (f_eval_zero i))
    (fun j => by rw [sum_scaled_identity, fderiv_const_matrix_mul A fun i j => hc0 i j a ha, hD0, Matrix.mul_zero, Matrix.zero_mul])
    (Fintype.linearIndependent_iff.2 fun l hl => Fintype.linearIndependent_iff.1 hind l (funext fun k => by
      have h1 := congrArg (fderiv ℂ (fun u => X.U.x u (X.ι k)) v)
        (h_dual_result (∑ j, l j • fun i => D j (a i)) fun i => by simpa using congrFun hl i)
      simp only [map_sum, map_smul, map_zero, ← hch] at h1
      simpa using h1))
  obtain ⟨h_dom, hsub, -⟩ := hn.top_divides_y0 _ ⟨_, cone_witt_cond a ha, congrArg sym hsa⟩
  have hws : ∀ w ∈ data_structure_height_bounds_and_theta_series_approximation, sym (s w) ∈ theta_series_lie_algebra.shifted_set 𝔩 (sym v) := fun w hw => hsub ⟨_, cone_witt_cond w hw, rfl⟩
  have co_intertwining : ∀ u ∈ X.U.Ω, co M (sym u) = co M (sym u) c₀ • fun k => X.U.x u (X.ι k) := fun u hu => funext fun k => by
    rw [Pi.smul_apply, (X.rat u hu).2, smul_eq_mul, F.proportional_entries_from, mul_div_cancel₀ _ (X.rat u hu).1]
  refine ⟨𝔩, h_dom, fun j => ⟨sym (fderiv ℂ s a fun i => D j (a i)), ?_, funext fun k => ?_⟩, ?_, ?_,
    fun 𝔮 T₁ hq hloc => ?_⟩
  · have h0 : a + (0 : ℂ) • (fun i => D j (a i)) = a := by simp
    have hl : HasDerivAt (fun t : ℂ => a + t • fun i => D j (a i)) (fun i => D j (a i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const fun i => D j (a i)).const_add a
    have ht := hl.continuousAt.tendsto
    rw [h0] at ht
    have := tan g r 𝔩 (fun t => s (a + t • fun i => D j (a i)))
      (AnalyticAt.comp_of_eq (g := s) (f := fun t : ℂ => a + t • fun i => D j (a i)) (hs a ha)
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) h0) (by
        rw [h0, hsa]
        exact (ht.eventually (d_def_2.mem_nhds ha)).mono fun t h => hws _ h)
    rw [h0, hsa, show deriv (fun t : ℂ => s (a + t • fun i => D j (a i))) 0 = _ from
      ((hs a ha).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm).deriv] at this
    exact this
  · set w := fderiv ℂ s a fun i => D j (a i) with hw
    have h1 := directional_deriv_as_complex_deriv (h_analytic_at_12 v boolean_component_weight (X.ι k)).differentiableAt (sym w)
    rw [sym_inv_x] at h1
    rw [hch, ← h1]
    have ht : Tendsto (fun t : ℂ => v + t • w) (𝓝 0) (𝓝 v) := by
      simpa using (show Continuous fun t : ℂ => v + t • w by fun_prop).tendsto 0
    refine Filter.EventuallyEq.deriv_eq ((ht.eventually (X.U.isOpen.mem_nhds boolean_component_weight)).mono fun t h => ?_)
    have h2 : sym v + t • sym w = sym (v + t • w) :=
      ((antisym_to_sym_linear.map_add v (t • w)).trans (congrArg _ (antisym_to_sym_linear.map_smul t w))).symm
    simp only [h2, sym_inv_x, (X.rat _ h).2]
  · have h1 := h_half_dim E homogeneous_form_eval_diophantine_approximation_main_2
    have h2 := normalized_invariant_le_original K (co M (sym v)) c₀
    rw [Fintype.card_fin] at hE
    omega
  · obtain ⟨w, hwK, hw⟩ := (dense_pi Set.univ fun _ _ => alg_closed_subfield_dense hKc).exists_mem_open d_def_2 ⟨a, ha⟩
    have hxK : ∀ n, X.U.x (s w) n ∈ K := fun n => root_of_unity_in_k hKc (p := (Q.P (.inl n)).map (MvPolynomial.eval w))
      (fun h0 => by
        obtain ⟨t, ht⟩ := Q.lc (.inl n)
        have h1 := congrArg (fun p => p.coeff (Q.P (.inl n)).natDegree) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
        exact (h_solution_exists w hw).1.1 (by rw [ht, map_mul, h1, zero_mul]))
      (fun k => by rw [Polynomial.coeff_map]; exact eval2_mv_poly_in_S (hQ _ k) fun i => hwK i trivial) ((h_solution_exists w hw).1.2.2 (.inl n))
    refine ⟨_, hws w hw, fun c k => ?_⟩
    rw [co_intertwining _ (sym_implies w hw), Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ (X.rat _ (sym_implies w hw)).1]
    exact div_mem (hxK _) (hxK _)
  · have := lie_group_analytic_existence choice_q_H_pi_bound action_preserves_subspace_and_rank statement_bounded_integer_lifts_and_rational_submodules hypothesis_9 h_submodule_prop h_q_times_h1_exp_le_h1_pi h_truncation_sub germ least hM hn hΛ
      (σ := fun w => (s w, fun x => (A * gl_int_to_matrix_R w) x.1 x.2)) d_def_2 hdc_2 ha
      (fun w hw => (hs w hw).prod (analyticAt_pi_iff.2 fun x => analytic_at_matrix_product (f := fun _ => A)
        (fun _ _ => analyticAt_const) (fun i j => hg i j w hw) _ _)) cone_witt_cond hq fun w hw =>
      hloc ⟨X.mu.mem _ (sym_implies w hw), by
        rintro _ ⟨k, P, hP, hPK, rfl⟩ h0
        let ψ : (Fin n₁ ⊕ Fin n₂ → ℂ) → ℂ := fun w => MvPolynomial.eval (fun k => X.U.x (s w) (X.ι k)) P
        have h1 : ψ ∈ 𝒩 := by
          have : ψ = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, (fun w => X.U.x (s w) (X.ι i)) ^ m i := by
            funext w
            simp [ψ, MvPolynomial.eval_eq']
          rw [this]
          exact sum_mem fun m _ => mul_mem (hKN _ (hPK m)) (prod_mem fun i _ => pow_mem ((h_up_result _).2 (h_descent_approx _)) _)
        have h2 : AnalyticOnNhd ℂ ψ data_structure_height_bounds_and_theta_series_approximation := fun w hw => AnalyticAt.aeval_mvPolynomial
          (fun k => AnalyticAt.comp (g := fun u => X.U.x u (X.ι k)) (h_analytic_at_12 _ (sym_implies w hw) _) (hs w hw)) P
        beta_reduce at h0 ⊢
        rw [co_intertwining v boolean_component_weight, hom_preserves_smul hP, mul_eq_zero_iff_left (pow_ne_zero _ (X.rat v boolean_component_weight).1), ← hsa] at h0
        rw [co_intertwining _ (sym_implies w hw), hom_preserves_smul hP, show MvPolynomial.eval _ P = 0 from
          h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero hdc_2.isPreconnected ha ((hN ψ h1).2.2.1 h0) hw, mul_zero]⟩
    rwa [hsa] at this

end theta_series_lie_algebra.good_uniformization_hypotheses
