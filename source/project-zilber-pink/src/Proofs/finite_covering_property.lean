import Proofs.matrix_cover_decomp
import Proofs.branch_cover_hypotheses

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

def finite_covering_existence_property (infinite_place_coefficient_data : ℕ) : Prop := ∀ g, holds_for_all_matrices infinite_place_coefficient_data g fun M => ∀ r (c₀ : coefficient_sum_type g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (chart_data_structure g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω

end theta_series_lie_algebra.good_uniformization_hypotheses
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

theorem main_hypotheses_imply_finite_covering {infinite_place_coefficient_data : ℕ} :
    existence_of_cover infinite_place_coefficient_data → theta_series_lie_algebra.germ_valuation_axioms → measurable_bounded_measurable_bounded_integrability → rational_point_modular_growth → reduced_equiv_property → injective_fderiv_and_chart_existence → inverse_coefficient_subalgebra → derivation_action_on_special_element → equivariant_determinant_ratio_property → invariant_function_existence → local_chart_reduction → preconnected_periodic_point → finite_covering_existence_property infinite_place_coefficient_data := by
  intro good _ graded_alg_hom_iterated rational_modular_growth max_bound_bounded_arithmetic_instances_3_2 units_map_matrix h_periodic_point h_exp_size_bound equiv_gamma_in_lie_algebra equiv_gamma_prop analytic_composition_secondary_property zero_set_periodic_point_existence g
  classical
  have h_pos_zero_two := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := h_pos_zero_two M hM hd
  obtain ⟨c', hl_bound, hG'⟩ := h_pos_zero_two (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have two_dvd_m : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.compatible_structure_canonical_family.2.1
  let up : coefficient_sum_type g r M → coefficient_sum_type g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have bound_monotone_exponent : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, co_intertwining, hpure⟩ := max_bound_bounded_arithmetic_instances_3_2 g r
  let Ok : Finset (coefficient_sum_type g r (M * M)) × (finset_inr_univ (g + r) → coefficient_sum_type g r M) × separating_model_data g M × (Fin g → separating_model_data g M) × (Fin r → separating_model_data g M) →
      upper_triangle_function (g + r) → Prop := fun i v => (growth_param_conditions hl_bound i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ nonvanishing_product_set (extended_siegel_domain g r) (co (M * M)) i.1 ∧ (structure_jordan_hom_data M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.proportional_entries_from (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : chart_data_structure g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨h_det_norm_lower_bound, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, h_validity, hU, one_point_weighted_sum_probabilistic_independence_bounds⟩ := (units_map_matrix g r _ c' hl_bound hG').2 𝒰 h_det_norm_lower_bound _ hc₀
    obtain ⟨𝓜, infimum_related_value, hinv, h_cong_lift, hM'⟩ := h_periodic_point g r _ c' hl_bound hG' 𝒰 h_det_norm_lower_bound _ hc₀ U h_validity hU
    obtain ⟨hΓ, sym_implies, hx⟩ := h_validity
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ nonvanishing_product_set (extended_siegel_domain g r) (co (M * M)) 𝒰 := fun v => by rw [sym_implies]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.proportional_entries_from (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [dx_ratio_eq_co_ratio, Option.elim, F.proportional_entries_from, bound_monotone_exponent]
    have kernel_nonzero : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v boolean_component_weight j hj =>
      bound_monotone_exponent _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 boolean_component_weight).2 _ hj
    have h_siegel_exists : ∀ v ∈ U.Ω, rational_theta_series M (delta_i (sym v)) θ ≠ 0 := fun v boolean_component_weight => co_none_eq M _ θ ▸ kernel_nonzero v boolean_component_weight _ hθ
    obtain ⟨P, hP⟩ := one_point_weighted_sum_probabilistic_independence_bounds ⟨v1, (hO _).2 hv1.1⟩
    have finite_prod_swap := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have theta_is_integral := hinv _ hθ
    simp only [bound_monotone_exponent] at theta_is_integral
    obtain ⟨analyticity_hyp_2, -, n, hn, hw⟩ := equiv_gamma_in_lie_algebra g r M _ c' hl_bound hG' hM two_dvd_m (by rw [sq]) θ y k
    obtain ⟨δ, hδ, h_small_denom, h_delta_nonneg_3, hC⟩ := equiv_gamma_prop _ _ U _ 𝓜 finite_prod_swap (structure_jordan_hom_data M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := infimum_related_value _ ((hH _).1 (hpure _ ((rational_modular_growth g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : upper_triangle_function (g + r), sym (restrict_upper (delta_i (sym v))) = delta_i (sym v) := fun v =>
              sym_is_symm_inv (by rw [delta_i, transpose_submatrix, sym_matrix_is_symmetric])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [structure_jordan_hom_data, of_apply, Fin.addCases_left, ← co_none_eq, div_eq_mul_inv (tau_shifted_sum _ _ _)]
            exact 𝓜.mul_mem h1 theta_is_integral
          · simp only [structure_jordan_hom_data, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact constant_function_is_meromorphic _
        · simp only [structure_jordan_hom_data, of_apply, Fin.addCases_right]
          exact finite_prod_swap.shift_deriv _ (𝓜.mul_mem (infimum_related_value _ ((hH _).1 (co_intertwining M _))) theta_is_integral) _)
      (𝓜.pow_mem theta_is_integral _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := analyticity_hyp_2 γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v boolean_component_weight => ⟨hl v (hU.mem v boolean_component_weight) (h_siegel_exists v boolean_component_weight), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v boolean_component_weight)
        have reduction_coordinate_height_dichotomy := U.unit_sum_preservation_hypothesis_r3 γ hγ v boolean_component_weight
        have h7 := h_siegel_exists v boolean_component_weight
        simp only [co_none_eq]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have h_theta_param : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, h_delta_nonneg_3 v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (kernel_nonzero v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := h_theta_param v1 ⟨⟨h_det_norm_lower_bound, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, h_c_bound_3, h_extend_w, h_obtained_16, h_coeff_bound_12⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2, h_weight_2, opaque_ten_hypothesis_implication_chain⟩ := analytic_composition_secondary_property _ _ U v1 C δ (finite_prod_swap.analytic δ hδ) h_extend_w
      (hCf ▸ (finite_prod_swap.alg δ hδ h_small_denom).mono C.sub) fun γ hγ v boolean_component_weight => ⟨h_small_denom γ hγ v (C.sub boolean_component_weight), (h_coeff_bound_12 γ hγ).1 v boolean_component_weight⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => h_weight_2 v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, h_extend_w]; exact (h_cong_lift δ hδ).2
    have cubic_diophantine_bound_for_helper_fn : C'.W = U'.Ω := g_inverse_lipschitz.trans e2.symm
    obtain ⟨P', hP'⟩ := zero_set_periodic_point_existence _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.p_adic_lift_bound v1 C'.mem⟩ (cubic_diophantine_bound_for_helper_fn ▸ C'.etale_nonvanishing_coefficient)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.h_fixes_low_vectors, fun v boolean_component_weight => hU.mem v (hsub boolean_component_weight), ?_,
      fun v boolean_component_weight v' hv' h => e1 ▸ hU.sep v (hsub boolean_component_weight) v' (hsub hv') (funext fun j => by rw [← h_weight_2, ← h_weight_2, h]), hcon⟩,
      ⟨⟨cubic_diophantine_bound_for_helper_fn, eventually_property_c_at_top.trans h_c_bound_3⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (opaque_ten_hypothesis_implication_chain a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v boolean_component_weight => ⟨kernel_nonzero v (hsub boolean_component_weight) _ hc₀, fun j => (h_weight_2 v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [nonzero_weight_existence_main_implication_chains_2, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.grow_function
      refine ⟨|K|, fun v boolean_component_weight i j => (hK v (hsub boolean_component_weight) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [bounded_height_and_index_main_implication]
      exact (h_coeff_bound_12 γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v boolean_component_weight => h.2 v (hsub boolean_component_weight)⟩
    · rw [bounded_height_and_index_main_implication]
      exact (h_cong_lift _ (h_obtained_16 i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, h_extend_w]
      exact h_theta_param v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v boolean_component_weight h0 => ?_⟩
  obtain ⟨𝒰, h_det_norm_lower_bound, h𝒰⟩ := support_extraction_from_finset ((graded_alg_hom_iterated g r _ c' hl_bound hG').off _ boolean_component_weight)
  obtain ⟨f, hf⟩ := (units_map_matrix g r M c 𝒯 hG).1 c₀ v boolean_component_weight h0
  choose k hk using ((graded_alg_hom_iterated g r M c 𝒯 hG).off _ boolean_component_weight).2
  have h2 : sym (restrict_upper (delta_i (sym v))) = delta_i (sym v) := sym_is_symm_inv boolean_component_weight.2.1
  obtain ⟨y, hy⟩ := (h_exp_size_bound g M hM two_dvd_m).1 (restrict_upper (delta_i (sym v))) (by show sym _ ∈ symm_implies g; rw [h2]; exact boolean_component_weight.2)
  rw [h2] at hy
  have h_theta_param : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨h_det_norm_lower_bound, (h𝒰 _).2 (by rwa [bound_monotone_exponent]), (h𝒰 _).2 (by rw [bound_monotone_exponent]; exact hk none)⟩,
      ⟨boolean_component_weight, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (equiv_gamma_in_lie_algebra g r M _ c' hl_bound hG' hM two_dvd_m (by rw [sq]) _ y _).2.1 v boolean_component_weight (co_none_eq M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, h_theta_param⟩, rfl⟩, hX _ v h_theta_param⟩

end theta_series_lie_algebra.good_uniformization_hypotheses
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

theorem alternative_hypotheses_imply_finite_covering {infinite_place_coefficient_data : ℕ} :
    height_bound_implications → prime_ideal_divisibility_tools → nonempty_extension_existence_symmetric_matrix_foundation → nonempty_second_extension_existence → solution_properties → field_extension_ideal_transfer → matrix_quadratic_form_bounds.good_uniformization_hypotheses.germ_valuation_axioms → analytic_derivative_vanishing → norm_slice_decomposition → orbit_topology_axioms → germ_existence_statement → finite_covering_existence_property infinite_place_coefficient_data → uniqueness_claim → condition_analytic_nonvanishing_bound infinite_place_coefficient_data := by
  intro n1 triple_product_cubic_bound blowup_nonempty base_hypotheses_2 main_hypotheses_a_2 main_hypotheses_chain_one_2 bound_iterated hypothesis_for_derivative_vanishing_2 norm_slice_decomp_2 h_q_times_h1_exp_le_h1_pi germ atlas fin g
  classical
  have h_pos_zero_two := fun M h1 h2 => atlas g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r T c₀ ⟨jet_implies, hs⟩ ⟨t1, main_hypothesis_bundle_instance, kernel_nonzero⟩ h0 => ?_
  obtain ⟨L, -, -, 𝒞, -, hcov⟩ := h_pos_zero_two M hM hd r c₀
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (restrict_upper (T t)) = T t := fun t ht => sym_is_symm_inv (hs t ht).1
  set α : ℂ → upper_triangle_function (g + r) := fun t => restrict_upper (T t) with hα
  have bilinear_sum_eq : ∀ t ∈ ball (0 : ℂ) 1, sym (α t) ∈ extended_siegel_domain g r := fun t ht => by rw [hsym t ht]; exact hs t ht
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (jet_implies p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨Y, -, hY⟩ := hcov (α 0) (bilinear_sum_eq 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  let C : analytic_connection_data Y.U (α 0) := { Y.C with mem := Y.full.all.1 ▸ hY }
  have hF : normalization_structure Y.U C := ⟨Y.full.all, Y.full.sign, Y.full.to_witness, Y.full.restrict_upper⟩
  obtain ⟨s, t, ρ, a, hP, hind⟩ := triple_product_cubic_bound _ _ Y.U α C (han 0 hz) fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h main_hypothesis_bundle_instance
    exact kernel_nonzero (by rw [← hsym _ main_hypothesis_bundle_instance, ← hsym _ hz]; exact congrArg sym this)
  obtain ⟨R⟩ := blowup_nonempty _ _ s t Y.U _ C α ρ a hP
  obtain ⟨X⟩ := base_hypotheses_2 _ _ s t Y.U _ C α ρ a hP R
  obtain ⟨hcan, differentiability_of_matrix_determinant, house_one_le_one_house_function_and_theta_polynomials, det_bound_2, h_dual_result⟩ := main_hypotheses_chain_one_2 _ _ s t Y.U _ C α ρ a X
  have reduction_coordinate_height_dichotomy := main_hypotheses_a_2 _ _ s t Y.U _ C α ρ a hP X
  obtain ⟨double_submodule_via_product, hu2, hsum, homogeneous_submodule, hmem⟩ := bound_iterated _ _ X.c a X.Δ X.D X.perturbed_matrix hcan differentiability_of_matrix_determinant house_one_le_one_house_function_and_theta_polynomials det_bound_2
  have hw0 : a double_submodule_via_product ∈ X.D := X.perturbed_matrix.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a double_submodule_via_product), w ∈ X.D := X.perturbed_matrix.h_domain_open.mem_nhds hw0
  have hΔ : ∀ᶠ u in 𝓝 double_submodule_via_product, u ∈ X.Δ := X.perturbed_matrix.isOpen.mem_nhds hu2
  have hG : C.G = C.tower_fixed_subgroup := funext fun v => by simp [analytic_connection_data.G, hF.all.2]
  have hc : (fun w => 1 * X.gl_int_to_matrix_R w * (C.tower_fixed_subgroup (X.s w))⁻¹) = X.c := funext fun w => by
    rw [Matrix.one_mul, ← hG]; rfl
  have hg0 : matrix_analytic_on ℂ X.gl_int_to_matrix_R {a double_submodule_via_product} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.triple_near_orthogonality_bound i j _ hw0
  have boolean_component_weight : ∀ i : t, ev (sym (α double_submodule_via_product)) (alternating_bilinear_form_siegel_parabolic_covering X.c (.inr i) (a double_submodule_via_product)) = 0 := fun i => by
    have hz := (reduction_coordinate_height_dichotomy _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_dual_result _ hw0 _ hz.2, ← (X.val double_submodule_via_product hu2).1]
    exact hypothesis_for_derivative_vanishing_2 _ _ X.gl_int_to_matrix_R X.σ _ _ hg0 (X.analytic_on_domain_2 _ hw0) (hD.mono fun w hw => (reduction_coordinate_height_dichotomy w hw).2.1) (X.eventually_finite_set_in_reduction _ hw0).2.1 hz.1
  obtain ⟨E, hE, homogeneous_form_eval_diophantine_approximation_main_2⟩ := norm_slice_decomp_2 _ s t (sym (α double_submodule_via_product)) (fun i => alternating_bilinear_form_siegel_parabolic_covering X.c i (a double_submodule_via_product))
    (fun i => deriv (fun t => a t i) double_submodule_via_product) boolean_component_weight hsum (X.co_exp_ad_eq_xi double_submodule_via_product hu2)
  have hdn : good_subalgebra_structure X.c (a double_submodule_via_product) := by
    rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ existence_of_differentiable_determinant_function
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
    have hypotheses_imply_all_satisfying := (X.perturbed_matrix.analytic double_submodule_via_product hu2).continuousAt.tendsto
    have h1 : ∀ᶠ u in 𝓝 double_submodule_via_product, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
      filter_upwards [hΔ, hypotheses_imply_all_satisfying.eventually existence_of_differentiable_determinant_function, hypotheses_imply_all_satisfying.eventually hψ.eventually_analyticAt] with u hu hk h_period_pair_eq_2
      have hau := (X.perturbed_matrix.analytic u hu).differentiableAt
      refine ⟨h_period_pair_eq_2.differentiableAt.comp u hau, ?_⟩
      rw [fderiv_fun_comp u h_period_pair_eq_2.differentiableAt hau]
      ext1
      refine hk (fderiv ℂ a u 1) ?_
      rw [← matrix_chain_rule (fun i j => (hcan i j _ (X.perturbed_matrix.maps hu)).differentiableAt) hau,
        fderiv_congr_eventuallyEq (Filter.mem_of_superset (X.perturbed_matrix.isOpen.mem_nhds hu) house_one_le_one_house_function_and_theta_polynomials), fderiv_const_x]
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ u in 𝓝 double_submodule_via_product, ψ (a u) - ψ (a double_submodule_via_product) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
      sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
        (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
    have h4 := (n1 _).1 (ball (a double_submodule_via_product) ε) (fun w => ψ w - ψ (a double_submodule_via_product)) a double_submodule_via_product isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).1.sub analyticAt_const)
      ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a double_submodule_via_product)))),
        Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
          simpa [eval_mod_p, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
      (X.perturbed_matrix.ind double_submodule_via_product hu2) ((hypotheses_imply_all_satisfying.eventually (ball_mem_nhds _ hε)).and h3)
    exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)
  have multi_index_state_construction := fin g r _ _ Y.U _ C X.Q X.D (a double_submodule_via_product) X.s X.gl_int_to_matrix_R 1 Y.mu hF
    ⟨⟨X.perturbed_matrix.h_domain_open, X.perturbed_matrix.conv, hw0⟩, ⟨X.integer_nullstellensatz_bound, X.triple_near_orthogonality_bound⟩, fun w hw => ⟨⟨(X.lt_def_2 w hw).1, C.sub (X.eventually_finite_set_in_reduction w hw).1, fun j => by
      have := (X.lt_def_2 w hw).2 j
      rw [← (reduction_coordinate_height_dichotomy w hw).1] at this
      exact this⟩, (X.eventually_finite_set_in_reduction w hw).2.1⟩, by rw [Matrix.one_mul, X.fiber_image_set_finite_branch_covering double_submodule_via_product hu2, ← hG]; exact (X.val double_submodule_via_product hu2).2.2⟩
  simp only [hc] at multi_index_state_construction
  obtain ⟨S, Γ, 𝔩, 𝔫, -, hn, cone_witt_cond, h_half_dim⟩ := multi_index_state_construction hdn homogeneous_submodule hmem
  rw [X.fiber_image_set_finite_branch_covering double_submodule_via_product hu2] at h_half_dim
  have hB : ∀ u ∈ X.Δ, sym (α u) ∈ (fun p : full_point (g + r) (s ⊕ t) (topologically_generates (g + r) × topologically_generates (g + r)) => sym p.2.1) '' S :=
    fun u hu => ⟨_, cone_witt_cond _ (X.perturbed_matrix.maps hu), congrArg sym (X.fiber_image_set_finite_branch_covering u hu)⟩
  obtain ⟨h_dom, hsub, -⟩ := hn.top_divides_y0 _ (hB double_submodule_via_product hu2)
  have g1 := (germ g r 𝔩 (sym (α double_submodule_via_product))).2 α (ball 0 ρ) (convex_ball _ _).isPreconnected hP.analytic_on_ball
    (fun u hu => Y.mu.mem _ (C.sub (hP.mem hu))) double_submodule_via_product (X.sub hu2) (hΔ.mono fun u hu => hsub (hB u hu))
  have g2 := (germ g r 𝔩 (sym (α double_submodule_via_product))).2 α (ball 0 1) (convex_ball _ _).isPreconnected han bilinear_sum_eq 0 hz
    (Filter.mem_of_superset (ball_mem_nhds _ hP.pos) g1)
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := (h_q_times_h1_exp_le_h1_pi g r 𝔩 _ h_dom).2.1 _ (g2 0 hz)
  rw [hsym 0 hz] at matrix_right_inverse matrix_left_inverse unit_shift_lemma
  refine ⟨𝔩, matrix_right_inverse, fun u hu => by rw [matrix_left_inverse, ← hsym u hu]; exact g2 u hu, fun a' b ha hb => ?_⟩
  choose f hf using Y.cf
  have aeval_injective : generic_point_condition_symmetric_matrix_foundation 0 fun u (i : s) => Sum.elim (α u) (fun p => F.proportional_entries_from (co M) c₀ (T u) (f p)) i.1 := fun P hP' => by
    refine hind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    have : (fun p => Y.U.x (α u) (C.f p)) = fun p => F.proportional_entries_from (co M) c₀ (T u) (f p) := funext fun p => by
      rw [show C.f p = Y.ι (f p) from hf p, (Y.rat _ (C.sub (hP.mem h2))).2, hsym u h3]
    rw [this]
    exact h1
  have h1 := finset_card_bound_by_rank s _ aeval_injective (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _ ha (by
    rintro (p | p) hp
    · exact ⟨p.1, fun u _ => rfl⟩
    · simp at hp)
  have h2 := finset_card_bound_by_rank s _ aeval_injective (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  have h5 := h_half_dim E homogeneous_form_eval_diophantine_approximation_main_2
  rw [Fintype.card_coe] at hE
  omega

end theta_series_lie_algebra.good_uniformization_hypotheses
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

theorem chain_of_hypotheses_to_ideal_decomposition {infinite_place_coefficient_data : ℕ} :
    existence_of_cover infinite_place_coefficient_data → orbit_stabilizer_axioms → measurable_bounded_measurable_bounded_integrability → prop_canonical_bound → group_action_analytic_cocycle → prime_ideal_zero_locus_existence → injective_fderiv_and_chart_existence → lift_decomposition_property → prime_ideal_zero_locus_covering → existence_of_good_structure → minimality_of_lie_algebra → condition_lie_ideal_decomposition infinite_place_coefficient_data := by
  intro good hypothesis_9 graded_alg_hom_iterated cl prove_group_action_analyticity G_property_6 units_map_matrix root w_condition_implies_k_condition h_root_3 least g
  have h_pos_zero_two := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r W hW => ?_
  obtain ⟨c, 𝒯, hG⟩ := h_pos_zero_two M hM hd
  have hB := graded_alg_hom_iterated g r M c 𝒯 hG
  have hWs : ∀ T ∈ W, T ∈ extended_siegel_domain g r := fun T h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨T1, analytic_approx_3⟩ := hW.2.1
  obtain ⟨𝒰, h_det_norm_lower_bound, h𝒰⟩ := support_extraction_from_finset (hB.off T1 (hWs _ analytic_approx_3))
  obtain ⟨c₀, hc₀⟩ := h_det_norm_lower_bound.2 none
  obtain ⟨U, ⟨hΓ, sym_implies, hx⟩, hU, -⟩ := (units_map_matrix g r M c 𝒯 hG).2 𝒰 h_det_norm_lower_bound _ hc₀
  obtain ⟨hhom, hprime⟩ := G_property_6 _ _ (extended_siegel_domain g r) (co M) 𝒰 _ hc₀
  obtain ⟨𝔭, -, h_intro_var_8⟩ := (hypothesis_9 g r).2.1
  obtain ⟨P, hP, one_point_weighted_sum_probabilistic_independence_bounds, hiff⟩ := hprime (fun x hx0 hrel => by
    have := (cl g r M c 𝒯 hG 𝔭 T1 (h_intro_var_8 T1 (hWs _ analytic_approx_3)).1).2.2.2 x (nonvanishing_product_implies h_det_norm_lower_bound hx0)
    rw [(h_intro_var_8 T1 (hWs _ analytic_approx_3)).2.1] at this
    exact this hrel) W hW ⟨T1, analytic_approx_3, hWs _ analytic_approx_3, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have sym_index_var : ∀ T ∈ nonvanishing_product_set (extended_siegel_domain g r) (co M) 𝒰, restrict_upper T ∈ U.Ω ∧ U.x (restrict_upper T) = dx_ratio_eq_co_ratio (co M) (none, c₀) 𝒰 T := fun T h => by
    rw [sym_implies, hx, Set.mem_preimage]
    simp only [sym_is_symm_inv h.1.1]
    exact ⟨h, trivial⟩
  obtain ⟨n, i, Q, S, Γ, hle, hcov, hconn, hS, h_morphism_eval_4⟩ := w_condition_implies_k_condition _ _ U P hP fun z hz => by
    obtain ⟨T, hT, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds hz
    exact ⟨_, (sym_index_var T hT).1, (sym_index_var T hT).2⟩
  have h_mem_omega : ∀ p ∈ S, p.2.1 ∈ U.Ω := fun p hp => (hS p hp).1.2.1
  have hO : ∀ p ∈ S, sym p.2.1 ∈ nonvanishing_product_set (extended_siegel_domain g r) (co M) 𝒰 := fun p hp => by
    have := h_mem_omega p hp
    rwa [sym_implies] at this
  have hxp : ∀ v, U.x v = dx_ratio_eq_co_ratio (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  obtain ⟨𝔩, 𝔫, hn⟩ := h_root_3 g r _ _ Q.h S Γ ⟨hcov, hconn, fun γ hγ => (hU.h_fixes_low_vectors γ (hle hγ)).1,
    fun p hp => hU.mem _ (h_mem_omega p hp), fun β hβ => hU.lift (root _ _ _ _ U Q S β (fun p hp => (hS p hp).1) hβ).1⟩
  obtain ⟨Φ, hΦ, phi_zero⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at phi_zero
  have h_wronskian_vanish : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp)).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => sym p.2.1) '' S, Φ, 𝔩, ?_, hΦ, ?_, fun T hT h0 => ?_,
    fun T hT => ⟨(hn.top_divides_y0 T hT).1, (hn.top_divides_y0 T hT).2.1, least g r _ Γ 𝔩 𝔫 hn T hT⟩, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_wronskian_vanish p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_wronskian_vanish p hp, (phi_zero _ (hO p hp).1).2 ⟨hO p hp, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (phi_zero _ (hWs T hT)).1 h0
    obtain ⟨p, hp, hpx⟩ := h_morphism_eval_4 _ ((hiff _ h3).2 hT) h4
    obtain ⟨γ, hγ, hh⟩ := hU.sep _ (h_mem_omega p hp) _ (sym_index_var T h3).1 (hpx.trans (sym_index_var T h3).2.symm)
    refine ⟨γ, hΓ ▸ hγ, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [← ((prove_group_action_analyticity _ _).2 γ (U.unit_sum_preservation_hypothesis_r3 γ hγ _ (h_mem_omega p hp))).2.1, ← hh, sym_is_symm_inv (hWs T hT).1]
  · obtain ⟨k, t, γ, h1, h2⟩ := hn.span A hA
    exact ⟨k, t, γ, fun j => ⟨hΓ ▸ hle (h1 j), (hn.u_range_countable _ (h1 j)).2.1⟩, h2⟩

end theta_series_lie_algebra.good_uniformization_hypotheses
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open good_triples_height (holds_for_all_matrices holds_for_all_groups)

theorem combined_conclusions_from_main_hypothesis {infinite_place_coefficient_data : ℕ} (r : branch_cover_hypotheses_bundle) (e : Ext) (go : existence_of_cover infinite_place_coefficient_data) : condition_analytic_nonvanishing_bound infinite_place_coefficient_data ∧ condition_lie_ideal_decomposition infinite_place_coefficient_data :=
  have diff_implies_analytic : differentiable_implies_analytic_good_uniformization_hypotheses := r.diff_implies_analytic
  have prime_ideal_locus : prime_ideal_zero_locus_existence := r.prime_ideal_locus
  have subalgebra_from_hypotheses_2 : reduced_equiv_property := r.subalgebra_from_hypotheses_2 e.modular_estimates_2 e.sl2_module
  have nonzero_set_preconnected_2 : nonzero_set_preconnected := r.nonzero_set_preconnected_2
  have conjunction_of_hyp : injective_fderiv_and_chart_existence := r.conjunction_of_hyp e.hL2 e.symplectic_embedding_axioms_2 e.orbit_decomposition_axioms_2 e.complex_conjugation_axioms_2 e.orbit_stabilizer_axioms_2 e.cocycle_x e.ps_val_galois e.orbit_separation nonzero_set_preconnected_2 prime_ideal_locus subalgebra_from_hypotheses_2
  have lift_decomp_prop : lift_decomposition_property := r.lift_decomp_prop
  have branch_cover_hyp : finite_basis_property := r.branch_cover_hyp e.cocycle_x e.analytic_lift
  have main_implication_denominator : cross_domain_galois_bound := r.main_implication_denominator e.nonvanishing_set_connected
  have main_implication_invariance_2 : invariant_function_dependence := r.main_implication_invariance_2 e.cocycle_x e.nonvanishing_set_connected branch_cover_hyp main_implication_denominator
  have subalg_membership_hyp : analytic_function_subalgebra_membership := r.subalg_membership_hyp e.alg_indep_sym_matrix e.symmetric_matrix_foundation_4 e.analytic_inverse_symmetric e.spectrum_map_comp_2 e.spectrum_map_composition e.zmod_two_2 e.ext_3 lift_decomp_prop main_implication_invariance_2
  have analytic_ext_prop : analytic_extension_property_good_uniformization_hypotheses := r.analytic_ext_prop
  have periodic_point_hyp : preconnected_periodic_point := r.periodic_point_hyp e.zariski_dense_ext e.analytic_inverse_symmetric e.zmod_two_2
  have h_lattice_bound_3 : main_conjecture_unfolded := main_result_55 e.ps_val_galois e.valuation_bound_submodule_2 diff_implies_analytic prime_ideal_locus subalgebra_from_hypotheses_2 conjunction_of_hyp subalg_membership_hyp analytic_ext_prop periodic_point_hyp
  have period_map_main_implication_2 : period_map_analyticity := r.period_map_main_implication_2 e.extension_defect e.threshold_bound_indexing_construction
  have period_map_consequence : germ_existence_statement := r.period_map_consequence e.modular_estimates_2 e.lattice_domain_bound e.complex_conjugation_axioms_2 period_map_main_implication_2
  have growth_bound : norm_polynomial_growth_bound := r.growth_bound e.diff_order_3 e.hJ2 e.cocycle_x
  have matrix_bound : matrix_entry_growth_bound := r.matrix_bound e.hJ1 e.hJ2 e.modular_estimates_2 e.analytic_image_bound_2
  have exponential_bound : exponential_growth_bound_good_uniformization_hypotheses := r.exponential_bound e.orbit_decomposition_axioms_2 matrix_bound
  have inverse_subalgebra : inverse_coefficient_subalgebra := r.inverse_subalgebra e.sl2_module nonzero_set_preconnected_2 subalgebra_from_hypotheses_2 growth_bound exponential_bound subalg_membership_hyp
  have det_property : derivation_action_on_special_element := r.det_property e.relation_degree_field e.analyticity_derivative e.commutator_relation e.commutator_relation_2
  have main_hypothesis_2 : equivariant_determinant_ratio_property := r.main_hypothesis_2 e.hL2 e.symplectic_embedding_axioms_2 e.orbit_decomposition_axioms_2 e.cocycle_x e.fderiv_denom_id_2 e.sl2_module e.ps_val_galois subalgebra_from_hypotheses_2 det_property
  have h_invariant_exists : invariant_function_existence := invariant_existence_hypotheses_instance e.cocycle_x e.fderiv_denom_id_2 e.valuation_bound_submodule_2
  have chart_reduction : local_chart_reduction := r.chart_reduction e.valuation_bound_submodule_2 analytic_ext_prop
  have h_finite_cover_2 := main_hypotheses_imply_finite_covering go e.sl2_module e.ps_val_galois e.rational_point_growth subalgebra_from_hypotheses_2 conjunction_of_hyp inverse_subalgebra det_property main_hypothesis_2 h_invariant_exists chart_reduction periodic_point_hyp
  have equivariant_under_iso : equivariant_under_linear_iso := r.equivariant_under_iso
  have special_repr_impl : existence_of_special_representations := r.special_repr_impl e.extension_defect e.hJ1 e.modular_estimates_2 e.conjecture_main_3
  have hHT : number_theoretic_transfer := r.hHT e.modular_estimates_2
  have h_main_implication_10 : submodule_span_condition_good_uniformization_hypotheses := r.h_main_implication_10 special_repr_impl hHT e.residue_ring_hom
  have main_implication_12 : rational_and_real_valuation_conditions := r.main_implication_12 e.ext_2 special_repr_impl hHT e.uniform_nonvanishing_bound h_main_implication_10
  have implication_chain_13 : ideal_membership_and_gamma_invariance := r.implication_chain_13 e.hJ1 e.modular_estimates_2 e.nilpotency_transfer e.coeff_map_3 e.lie_subalgebra_chain
  have trace_ineq_bound : trace_inequality_bound_good_uniformization_hypotheses := r.trace_ineq_bound
  have main_theorem_chain_2 : existence_of_special_element_good_uniformization_hypotheses := r.main_theorem_chain_2 e.hL2 e.symplectic_embedding_axioms_2 e.orbit_decomposition_axioms_2 e.cocycle_x matrix_bound period_map_main_implication_2 trace_ineq_bound
  have decomp_implication_2 : existence_axiom := r.decomp_implication_2 special_repr_impl hHT
  have analytic_const_impl : combined_property_def := r.analytic_const_impl e.lattice_domain_bound
  have main_implication_13 : separable_element := r.main_implication_13 e.extension_defect e.threshold_bound_indexing_construction e.modular_estimates_2 e.local_diffeomorphism_2 e.residue_ring_hom analytic_const_impl
  have main_implication_10 : connected_periodicity_implies_pi_condition := r.main_implication_10 hHT decomp_implication_2 main_implication_13
  have rational_submodule_ext : pair_to_lie_eval := r.rational_submodule_ext
  have coboundary_exists : coboundary_representative_existence := r.coboundary_exists
  have main_implication_7 : coboundary_shift_existence := r.main_implication_7 e.hJ1 matrix_bound
  have constancy_hyp : invariant_function_constancy_good_uniformization_hypotheses := r.constancy_hyp e.monotone_growth_cond e.lattice_domain_bound e.hK2 branch_cover_hyp
  have subharmonic_implication : sqrt_trace_subharmonic := r.subharmonic_implication e.extension_defect
  have main_implication_6 : equivariant_projection_existence := r.main_implication_6 special_repr_impl hHT main_implication_13
  have h_main_implication_8 : fixed_point_in_stable_submodule := r.h_main_implication_8 e.extension_defect e.hJ1 e.modular_estimates_2 e.conjecture_main_3 constancy_hyp subharmonic_implication analytic_const_impl main_implication_6
  have h_param_scheme : complex_torus_lattice := r.h_param_scheme
  have hD0 : zero_pos_def := r.hD0 h_param_scheme main_implication_10 coboundary_exists main_implication_7 h_main_implication_8
  have diff_span_inv_hyp : difference_span_invariance := r.diff_span_inv_hyp analytic_const_impl main_implication_12
  have implies_sum_bounds : ax_schining_main := r.implies_sum_bounds main_implication_10 rational_submodule_ext coboundary_exists main_implication_7 h_main_implication_8 hD0 diff_span_inv_hyp
  have negligible_implication : imaginary_linear_growth_implies_negligible_real := r.negligible_implication e.analytic_image_bound_2
  have stabilizer_bound : stabilizer_quadratic_bound := r.stabilizer_bound e.hJ1 main_implication_12 main_implication_6
  have bilinear_vanishing_hyp : bilinear_form_vanishing := r.bilinear_vanishing_hyp e.extension_defect e.hJ1 e.modular_estimates_2 matrix_bound constancy_hyp negligible_implication analytic_const_impl main_implication_12 stabilizer_bound
  have inv_decomp_hypotheses : matrix_determinant_diophantine_approximation := r.inv_decomp_hypotheses main_implication_10 main_implication_12 rational_submodule_ext main_implication_7 bilinear_vanishing_hyp
  have repr_implies_invariance : submodule_shift_invariance_good_uniformization_hypotheses := r.repr_implies_invariance h_param_scheme
  have cocycle_vanishing_2 : cocycle_vanishing := r.cocycle_vanishing_2 h_param_scheme repr_implies_invariance
  have commutator_decomp_hyp : hypothesis_pairwise := r.commutator_decomp_hyp e.seminorm_axioms_2 e.symplectic_embedding_axioms_2 h_param_scheme cocycle_vanishing_2
  have h_good_structure : existence_of_good_structure := main_result_chain_two e.hL2 e.axiom_equivariance_3 e.seminorm_axioms_2 e.symplectic_embedding_axioms_2 e.orbit_decomposition_axioms_2 e.complex_conjugation_axioms_2 e.h_symplectic_axioms e.stabilizer_axioms_2 e.cocycle_x e.main_existence e.lie_subalgebra_chain main_implication_12 implication_chain_13 main_theorem_chain_2 implies_sum_bounds inv_decomp_hypotheses commutator_decomp_hyp
  have h_parametric_algebraicity : unique_fixed_point_nearby := r.h_parametric_algebraicity e.hL2 e.galois_gl_finite_fiber_4 e.axiom_equivariance_3 e.galois_ring_of_int e.symplectic_embedding_axioms_2 e.orbit_decomposition_axioms_2
  have analytic_lift_chain : multivariable_analytic_lift_property := r.analytic_lift_chain e.extension_defect e.valuation_bound_submodule_2 e.lattice_domain_bound main_implication_invariance_2
  have lie_scalar_nonzero_chain : subgroup_action_scalar_nonzero := r.lie_scalar_nonzero_chain e.pade_approx_main e.gram_det e.symplectic_embedding_axioms_2
  have lie_membership_chain : span_range_lie_membership := r.lie_membership_chain e.extension_defect e.threshold_bound_indexing_construction e.seminorm_axioms_2
  have fixed_point_implication_2 : step_2_commutator_property := r.fixed_point_implication_2 e.complexification_tensor_lift_2 e.gram_det
  have central_elem_decomp : central_element_decomposition := r.central_elem_decomp e.pade_approx_main e.gram_det
  have eval_agreement : evaluation_agreement_submodule := r.eval_agreement e.seminorm_axioms_2 e.complex_conjugation_axioms_2 e.stabilizer_axioms_2 fixed_point_implication_2 central_elem_decomp
  have symplectic_action_chain : goal_g := r.symplectic_action_chain e.seminorm_axioms_2 e.symplectic_embedding_axioms_2 e.complex_conjugation_axioms_2 e.h_symplectic_axioms eval_agreement
  have main_conclusion_5 : uniqueness_claim := hypothesis_chain_yields_main_conclusion e.extension_defect e.spectrum_map_comp_2 e.connected_component_subgroup_2 e.etale_lifting_3 e.analytic_approx equivariant_under_iso lift_decomp_prop h_good_structure h_parametric_algebraicity analytic_lift_chain lie_scalar_nonzero_chain lie_membership_chain symplectic_action_chain
  have nonvanishing_bound := alternative_hypotheses_imply_finite_covering e.hN1 e.prime_ideal_div_tools e.ext_nonempty_x e.second_ext_existence e.solution_properties_2 e.field_extension_transfer e.sl2_triple_module_conv e.h_analytic_deriv e.norm_slice_decomp e.orbit_topology period_map_consequence h_finite_cover_2 main_conclusion_5
  have prime_ideal_chart_decomp : prime_ideal_zero_locus_covering := main_theorem_implication_chain_group_action_analytic_solution e.alg_indep_sym_matrix e.symmetric_matrix_foundation_4 e.spectrum_map_comp_2 e.connected_component_subgroup_2 e.lattice_domain_bound e.spectrum_map_composition e.ext_3 e.coord_projection_conv
  have main_theorem_chain : minimality_of_lie_algebra := r.main_theorem_chain e.hL2 e.pade_approx_main e.axiom_equivariance_3 e.seminorm_axioms_2 e.symplectic_embedding_axioms_2 e.complex_conjugation_axioms_2 e.h_symplectic_axioms e.stabilizer_axioms_2
  have lie_decomposition := chain_of_hypotheses_to_ideal_decomposition go e.orbit_stabilizer_axioms_2 e.ps_val_galois e.orbit_separation e.cocycle_x prime_ideal_locus conjunction_of_hyp lift_decomp_prop prime_ideal_chart_decomp h_good_structure main_theorem_chain
  ⟨nonvanishing_bound, lie_decomposition⟩

end theta_series_lie_algebra.good_uniformization_hypotheses
end
end

