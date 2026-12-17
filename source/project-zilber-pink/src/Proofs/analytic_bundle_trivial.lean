import Mathlib
import Proofs.analytic_ode_continuation
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem main_implication_chain_two_trivial : main_implication_chain_two_group_action_analytic_solution := by
  intro c1 connected_component main_hypotheses_a_2 main_hypotheses_chain_one_2 bound_iterated k_leq_R_bound hypothesis_for_derivative_vanishing_2 norm_slice_decomp_2 t1 g m d1 d2 _ _ _ _ _ U v1 C α ρ a hP X
  obtain ⟨han, differentiability_of_matrix_determinant, house_one_le_one_house_function_and_theta_polynomials, det_bound_2, h_dual_result⟩ := main_hypotheses_chain_one_2 g m d1 d2 U v1 C α ρ a X
  have reduction_coordinate_height_dichotomy := main_hypotheses_a_2 g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨double_submodule_via_product, hu2, hsum, homogeneous_submodule, hmem⟩ := bound_iterated (d1 ⊕ d2) (topologically_generates g) X.c a X.Δ X.D X.perturbed_matrix han differentiability_of_matrix_determinant house_one_le_one_house_function_and_theta_polynomials det_bound_2
  have hw0 : a double_submodule_via_product ∈ X.D := X.perturbed_matrix.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a double_submodule_via_product), w ∈ X.D := X.perturbed_matrix.h_domain_open.mem_nhds hw0
  have h_def_eq_2 := k_leq_R_bound (d1 ⊕ d2) (topologically_generates g) X.c X.D _ X.perturbed_matrix.h_domain_open X.perturbed_matrix.conv han differentiability_of_matrix_determinant hmem ⟨a double_submodule_via_product, hw0, house_one_le_one_house_function_and_theta_polynomials double_submodule_via_product hu2⟩
  let σ : (d1 ⊕ d2 → ℂ) → approximation_structure_probabilistic_independence_bounds g (topologically_generates g × topologically_generates g) := fun w => (X.s w, fun e => X.gl_int_to_matrix_R w e.1 e.2)
  have hσ : ∀ w ∈ X.D, AnalyticAt ℂ σ w := fun w hw =>
    (X.integer_nullstellensatz_bound w hw).prod (analyticAt_pi_iff.2 fun e => X.triple_near_orthogonality_bound e.1 e.2 w hw)
  have h_solution_exists : ∀ w ∈ X.D, sub_equiv_inductive U X.Q w (σ w) := fun w hw =>
    ⟨(X.lt_def_2 w hw).1, C.sub (X.eventually_finite_set_in_reduction w hw).1, fun j => by
      have := (X.lt_def_2 w hw).2 j
      rw [← (reduction_coordinate_height_dichotomy w hw).1] at this
      exact this⟩
  have h_approx_cond_3 : ∀ w ∈ X.D, (w, σ w) ∈ analytic_solution_set U X.Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (X.perturbed_matrix.h_domain_open.mem_nhds hw) h_solution_exists⟩
  obtain ⟨Γ, hΓ, hcov⟩ := connected_component g _ _ X.Q.h _ U.Γ (c1 g m _ _ U X.Q) (a double_submodule_via_product, σ (a double_submodule_via_product)) (h_approx_cond_3 _ hw0)
  have hgr : ∀ w ∈ X.D, (w, σ w) ∈ connectedComponentIn (analytic_solution_set U X.Q) (a double_submodule_via_product, σ (a double_submodule_via_product)) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' X.D) := X.perturbed_matrix.conv.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a double_submodule_via_product, σ (a double_submodule_via_product))) ⟨_, hw0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_approx_cond_3 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have sym_implies : ∀ p ∈ connectedComponentIn (analytic_solution_set U X.Q) (a double_submodule_via_product, σ (a double_submodule_via_product)), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_approx_cond_3 _ hw0)
  have hg0 : matrix_analytic_on ℂ X.gl_int_to_matrix_R {a double_submodule_via_product} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.triple_near_orthogonality_bound i j _ hw0
  have boolean_component_weight : ∀ i : d2, ev (sym (α double_submodule_via_product)) (alternating_bilinear_form_siegel_parabolic_covering X.c (.inr i) (a double_submodule_via_product)) = 0 := fun i => by
    have hz := (reduction_coordinate_height_dichotomy _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_dual_result _ hw0 _ hz.2, ← (X.val double_submodule_via_product hu2).1]
    exact hypothesis_for_derivative_vanishing_2 g _ X.gl_int_to_matrix_R X.σ _ _ hg0 (X.analytic_on_domain_2 _ hw0) (hD.mono fun w hw => (reduction_coordinate_height_dichotomy w hw).2.1) (X.eventually_finite_set_in_reduction _ hw0).2.1 hz.1
  obtain ⟨E, hE, homogeneous_form_eval_diophantine_approximation_main_2⟩ := norm_slice_decomp_2 g d1 d2 (sym (α double_submodule_via_product)) (fun i => alternating_bilinear_form_siegel_parabolic_covering X.c i (a double_submodule_via_product))
    (fun i => deriv (fun t => a t i) double_submodule_via_product) boolean_component_weight hsum (X.co_exp_ad_eq_xi double_submodule_via_product hu2)
  refine ⟨double_submodule_via_product, hu2, _, Γ, _, E, hΓ, hcov, hconn, sym_implies, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, homogeneous_submodule, ?_, hE, homogeneous_form_eval_diophantine_approximation_main_2⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.gl_int_to_matrix_R (a double_submodule_via_product) hcov hconn.isPreconnected hΓ sym_implies (X.integer_nullstellensatz_bound _ hw0).continuousAt hg0
    (by rw [X.fiber_image_set_finite_branch_covering double_submodule_via_product hu2]; exact (X.val double_submodule_via_product hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.eventually_finite_set_in_reduction w hw).1, h_def_eq_2 w hw⟩)

def equivariant_projection.analytic_bundle_construction_instance {g : ℕ} {d e : Type} [Fintype d] [Fintype e] (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g))
    (h : ∀ p ∈ S, p.2.1 ∈ transcendence_flatness_framework g) : equivariant_projection S Γ g where
  pr := id
  π := Γ.subtype
  analytic := fun p hp => ⟨analyticAt_id, h p hp⟩
  r_equivariance_under_sl2z := fun _ _ _ => rfl

theorem main_composite_hypothesis_bundle_trivial : main_composite_hypothesis_bundle := by
  intro delta_x_expansion_sum core mon lie_subalg_existence nilpotency_transfer_2 a3 dim_bound_implication_2 t2 g m d1 d2 _ _ _ U v1 C α ρ a hU hP X
  classical
  obtain ⟨double_submodule_via_product, hu2, S, Γ, 𝔥, E, -, hcov, hconn, sym_implies, hgr, -, homogeneous_submodule, row_op_closed, hE, homogeneous_form_eval_diophantine_approximation_main_2⟩ :=
    core g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨𝔫, hn⟩ := mon g _ _ _ S Γ hcov hconn g (equivariant_projection.analytic_bundle_construction_instance S Γ fun p hp => hU (sym_implies p hp))
  have opaque_X_property_from_group_data : ∀ u ∈ X.Δ, α u ∈ (fun p : full_point g (d1 ⊕ d2) (topologically_generates g × topologically_generates g) =>
      (equivariant_projection.analytic_bundle_construction_instance S Γ fun p hp => hU (sym_implies p hp)).pr p.2.1) '' S := fun u hu =>
    ⟨_, (hgr _ (X.perturbed_matrix.maps hu)).1, X.fiber_image_set_finite_branch_covering u hu⟩
  have hH : sym (α double_submodule_via_product) ∈ symm_implies g := hU (C.sub (hP.mem (X.sub hu2)))
  refine ⟨double_submodule_via_product, X.sub hu2, 𝔫, hn.sp, hn.normal _ (opaque_X_property_from_group_data _ hu2), ?_, ?_⟩
  · exact Filter.mem_of_superset (X.perturbed_matrix.isOpen.mem_nhds hu2) fun u hu => hn.diff _ (opaque_X_property_from_group_data u hu) _ (opaque_X_property_from_group_data _ hu2)
  · have hr : (equivariant_projection.analytic_bundle_construction_instance S Γ fun p hp => hU (sym_implies p hp)).π.range = Γ := Subgroup.range_subtype Γ
    have h2 := t2 g Γ 𝔥 (𝔫 : Set (matrix_over g ℚ)) homogeneous_submodule
      (fun γ hγ b hb => row_op_closed γ hγ 𝔥 b homogeneous_submodule fun c hc => by
        have := 𝔥.neg_mem (hb c hc)
        rwa [neg_sub] at this)
      (fun c hc => ((lie_subalg_existence g Γ).2 c (hr ▸ hn.span c hc)).2)
    have h3 := a3 g (upper_to_real_block (α double_submodule_via_product)) _ (delta_x_expansion_sum g _ hH).2.1 ((nilpotency_transfer_2 g 𝔫).2 hn.sp) (nilpotency_transfer_2 g 𝔫).1 (hn.normal _ (opaque_X_property_from_group_data _ hu2))
    have h4 := dim_bound_implication_2 g _ hH (real_span_of_rational_set (𝔫 : Set (matrix_over g ℚ)) ⊓ pp (upper_to_real_block (α double_submodule_via_product))) E inf_le_right
      (fun c hc => homogeneous_form_eval_diophantine_approximation_main_2 _ (h2 c (h3 hc)))
    omega

theorem alternative_composite_hypothesis_bundle_trivial : alternative_composite_hypothesis_bundle := by
  intro nilpotency_transfer_2 triple_product_cubic_bound blowup_nonempty base_hypotheses_2 sum_bounded_by_next_growth opaque_implication_3 g m _ U α C hU hα hnc
  obtain ⟨s, t, ρ, a, hP, hind⟩ := triple_product_cubic_bound g m U α C hα hnc
  obtain ⟨R⟩ := blowup_nonempty g m s t U _ C α ρ a hP
  obtain ⟨X⟩ := base_hypotheses_2 g m s t U _ C α ρ a hP R
  obtain ⟨double_submodule_via_product, hu2, 𝔫, exists_integer_valued_element_sharing_kernel, h_dom, homogeneous_form_eval_diophantine_approximation_main_2, hdim⟩ := opaque_implication_3 g m s t U _ C α ρ a hU hP X
  have h := sum_bounded_by_next_growth g α (ball 0 ρ) _ (convex_ball 0 ρ).isPreconnected hP.analytic_on_ball (fun u hu => hU (C.sub (hP.mem hu)))
    double_submodule_via_product hu2 h_dom (nilpotency_transfer_2 g 𝔫).1 homogeneous_form_eval_diophantine_approximation_main_2
  have h0 := h 0 (mem_ball_self hP.pos)
  refine ⟨𝔫, exists_integer_valued_element_sharing_kernel, h0.1, ?_, s, hind, ?_⟩
  · refine Filter.mem_of_superset (ball_mem_nhds 0 hP.pos) fun u hu => ?_
    have := Submodule.sub_mem _ (h u hu).2.1 h0.2.1
    rwa [sub_sub_sub_cancel_right] at this
  · rw [h0.2.2]
    simpa using hdim

theorem analytic_continuation_implies_property_trivial : analytic_continuation_implies_height_additivity := by
  intro delta_x_expansion_sum h_main_implication K_difference_in_span nonvanishing_bound_abc preserves_structure_2 lie_subalg_existence g d e _ _ h S Γ hcov hconn g' X
  set T := (fun p : full_point g d e => X.pr p.2.1) '' S with hT
  let A : Set (matrix_over g' ℚ) := {b | ∃ v ∈ T, ∃ v' ∈ T, ∃ l : ℝ →ₗ[ℚ] ℚ, b = (upper_to_real_block v - upper_to_real_block v').map l}
  obtain ⟨⟨L, hL⟩, ring_hom_ext_via_adic_hausdorff⟩ := lie_subalg_existence g' X.π.range
  have hle : LieSubalgebra.lieSpan ℚ (matrix_over g' ℚ) A ≤ L := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, l, rfl⟩
    refine (hL _).2 ⟨(preserves_structure_2 g' X.π.range _ l).2 ?_, (preserves_structure_2 g' X.π.range _ l).1 (K_difference_in_span g d e h S Γ hcov hconn g' X q hq q' hq')⟩
    have h1 : anti_commuting_with_J (upper_to_real_block (X.pr q.2.1)) := (delta_x_expansion_sum g' _ (X.analytic q hq).2).2.1.2.1
    have h2 : anti_commuting_with_J (upper_to_real_block (X.pr q'.2.1)) := (delta_x_expansion_sum g' _ (X.analytic q' hq').2).2.1.2.1
    unfold anti_commuting_with_J at h1 h2 ⊢
    rw [transpose_sub, sub_mul, mul_sub, sub_add_sub_comm, h1, h2, sub_zero]
  have hdiff : ∀ v ∈ T, ∀ v' ∈ T,
      upper_to_real_block v - upper_to_real_block v' ∈ real_span_of_rational_set (LieSubalgebra.lieSpan ℚ (matrix_over g' ℚ) A : Set (matrix_over g' ℚ)) := fun v boolean_component_weight v' hv' =>
    (nonvanishing_bound_abc g' _ _).2 fun l => Submodule.subset_span (LieSubalgebra.subset_lieSpan ⟨v, boolean_component_weight, v', hv', l, rfl⟩)
  refine ⟨LieSubalgebra.lieSpan ℚ (matrix_over g' ℚ) A, fun b hb => ((hL b).1 (hle hb)).1, hdiff, fun 𝔪 hm => ?_, ?_,
    fun b hb => ((hL b).1 (hle hb)).2⟩
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨v, boolean_component_weight, v', hv', l, rfl⟩
    have := (nonvanishing_bound_abc g' _ _).1 (hm v boolean_component_weight v' hv') l
    exact (Submodule.span_le (p := 𝔪.toSubmodule)).2 (fun _ hx => hx) this
  · rintro _ ⟨q, hq, rfl⟩ b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨s, k, hs, hk⟩ := (ring_hom_ext_via_adic_hausdorff c ((hL c).1 (hle hc)).2).1
      have := hk (upper_to_real_block (X.pr q.2.1))
      rw [← neg_sub, this]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ ?_)
      obtain ⟨δ, rfl⟩ := hs γ hγ
      rw [← ((h_main_implication g').2.2 _).2 _ (X.analytic q hq).2, ← X.r_equivariance_under_sl2z δ q hq]
      exact hdiff _ ⟨_, hcov.u_range_countable δ.1 δ.2 q hq, rfl⟩ _ ⟨q, hq, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ _ hx

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
