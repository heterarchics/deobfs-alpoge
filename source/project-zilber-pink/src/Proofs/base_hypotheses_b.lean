import Proofs.group_action_analytic_solution

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

theorem base_hypotheses_a_holds : base_hypotheses_a := by
  intro extension_defect analytic_inverse_symmetric g m d1 d2 _ _ _ U v1 C α ρ a hP R
  obtain ⟨u1, hu1⟩ := R.perturbed_matrix.ne
  have h_t_sub : α u1 ∈ C.W := hP.mem (R.sub hu1)
  let φ : upper_triangle_function g → finset_inr_univ g → ℂ := fun y p => U.x y (C.f p)
  have h_analytic_at_13 : AnalyticAt ℂ φ (α u1) :=
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.analytic (α u1) (C.sub h_t_sub)) (C.f p)
  obtain ⟨ψ, h_psi, hleft, hright⟩ := analytic_inverse_symmetric (finset_inr_univ g) φ (α u1) h_analytic_at_13 (C.p_adic_lift_bound (α u1) h_t_sub)
  have h_psi_eq_2 : ψ (φ (α u1)) = α u1 := hleft.self_of_nhds
  have hw1 : a u1 ∈ R.D := R.perturbed_matrix.maps hu1
  let index_map_2 : (d1 ⊕ d2 → ℂ) → finset_inr_univ g → ℂ := fun w p => R.ξ w (C.f p)
  have analytic_at_all_2 : ∀ w ∈ R.D, AnalyticAt ℂ index_map_2 w := fun w hw =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (R.analytic_on_domain w hw) (C.f p)
  have w_eq_phi_alpha : ∀ u ∈ R.Δ, index_map_2 (a u) = φ (α u) := fun u hu => by
    funext p
    simp only [index_map_2, φ, (R.val u hu).2.1]
  have det_analytic_2 : AnalyticOnNhd ℂ (fun w => (R.gl_int_to_matrix_R w).det) R.D :=
    ((extension_defect ℂ _ R.D).2.2 _ R.gl_int_to_matrix_R R.triple_near_orthogonality_bound).1
  have h_bezout_identity : (R.gl_int_to_matrix_R (a u1)).det ≠ 0 := by
    rw [(R.val u1 hu1).2.2, analytic_connection_data.G, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ h_t_sub).1)) (C.ne _ h_t_sub).2
  let s : (d1 ⊕ d2 → ℂ) → upper_triangle_function g := fun w => ψ (index_map_2 w)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝 (a u1), w ∈ R.D ∧ AnalyticAt ℂ s w ∧ s w ∈ C.W ∧ (R.gl_int_to_matrix_R w).det ≠ 0 ∧
      ∀ p, U.x (s w) (C.f p) = R.ξ w (C.f p) := by
    have hT : Tendsto index_map_2 (𝓝 (a u1)) (𝓝 (φ (α u1))) := by
      have h := (analytic_at_all_2 _ hw1).continuousAt.tendsto
      rwa [w_eq_phi_alpha u1 hu1] at h
    have hz : ∀ᶠ z in 𝓝 (φ (α u1)), AnalyticAt ℂ ψ z ∧ ψ z ∈ C.W ∧ φ (ψ z) = z :=
      h_psi.eventually_analyticAt.and
        (Filter.Eventually.and (h_psi.continuousAt.preimage_mem_nhds
          (by rw [h_psi_eq_2]; exact C.isOpen.mem_nhds h_t_sub)) hright)
    filter_upwards [R.perturbed_matrix.h_domain_open.mem_nhds hw1, hT.eventually hz,
      (det_analytic_2 _ hw1).continuousAt.eventually_ne h_bezout_identity] with w h_witness_67 hzw hd
    exact ⟨h_witness_67, hzw.1.comp (analytic_at_all_2 w h_witness_67), hzw.2.1, hd, fun p => congrFun hzw.2.2 p⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 homogeneous_form_eval_diophantine_approximation_main_2
  have support_subset_erase : ball (a u1) r ⊆ R.D := fun w hw => (hball w hw).1
  obtain ⟨V, h_mem_nhds, hVo, h_v_exists⟩ := _root_.mem_nhds_iff.1 hleft
  have hΔ₁ : IsOpen (R.Δ ∩ a ⁻¹' ball (a u1) r) :=
    R.perturbed_matrix.analytic.continuousOn.isOpen_inter_preimage R.perturbed_matrix.isOpen isOpen_ball
  have delta_ne_zero_3 : IsOpen ((R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V) :=
    ((hP.analytic_on_ball.continuousOn.mono R.sub).mono Set.inter_subset_left).isOpen_inter_preimage hΔ₁ hVo
  have h_intersection_subset : (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V ⊆ R.Δ := fun u hu => hu.1.1
  exact ⟨{
    Δ := (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V
    D := ball (a u1) r
    Q := R.Q
    σ := R.σ
    ξ := R.ξ
    gl_int_to_matrix_R := R.gl_int_to_matrix_R
    perturbed_matrix :=
      { h_domain_open := isOpen_ball
        conv := convex_ball _ _
        isOpen := delta_ne_zero_3
        ne := ⟨u1, ⟨hu1, mem_ball_self hr⟩, h_v_exists⟩
        analytic := R.perturbed_matrix.analytic.mono h_intersection_subset
        maps := fun u hu => hu.1.2
        ind := fun u hu => R.perturbed_matrix.ind u (h_intersection_subset hu) }
    sub := h_intersection_subset.trans R.sub
    co_exp_ad_eq_xi := fun u hu => R.co_exp_ad_eq_xi u (h_intersection_subset hu)
    analytic_on_domain_2 := R.analytic_on_domain_2.mono support_subset_erase
    analytic_on_domain := R.analytic_on_domain.mono support_subset_erase
    triple_near_orthogonality_bound := fun i j => (R.triple_near_orthogonality_bound i j).mono support_subset_erase
    alg_dep_id := fun p => by
      obtain ⟨P, hP0, h_product_bound_6⟩ := R.alg_dep_id p
      exact ⟨P, hP0, fun w hw => h_product_bound_6 w (support_subset_erase hw)⟩
    lt_def_2 := fun w hw => R.lt_def_2 w (support_subset_erase hw)
    val := fun u hu => R.val u (h_intersection_subset hu)
    s := s
    integer_nullstellensatz_bound := fun w hw => (hball w hw).2.1
    eventually_finite_set_in_reduction := fun w hw => ⟨(hball w hw).2.2.1, (hball w hw).2.2.2.1, (hball w hw).2.2.2.2⟩
    fiber_image_set_finite_branch_covering := fun u hu => by
      show ψ (index_map_2 (a u)) = α u
      rw [w_eq_phi_alpha u (h_intersection_subset hu)]
      exact h_mem_nhds hu.2 }⟩

end almost_complex_lattice_automorphic.group_action_analytic_solution
