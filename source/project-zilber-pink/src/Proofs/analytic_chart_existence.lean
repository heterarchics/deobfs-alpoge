import Proofs.analytic_det_nonvanishing

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.Z
open almost_complex_lattice_automorphic.Z.covering_condition_weight_decomposition_proximity (row det_row_derivative_identity block_matrix_theta_preservation set_membership_in_X maximal_minor_det extract_solution_from_related_config analytic_at_coefficient)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property inner_product_of_Z_up uniformly_expressible_family)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
variable {κ : Type} [Fintype κ] {D : data_bundle_almost_complex_lattice_automorphic} {c : chart_data_structure D} {θ : vec_2 D.n ℝ → κ → ℂ} (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω)
include hA
theorem index_type_constructor (lo : Z.lub_bound_property) (hr : analytic_det_one) (wr : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (cn : image_density_property) {𝒯 : Finset (Finset κ)} {k : ℕ} (b : D.Base 3 θ 𝒯)
    (theta_specialization : ∀ i, D.symplectic_change_of_basis 3 k fun y => θ y i) {v₁ : algebraic_element c.N} (h₁ : v₁ ∈ c.Ω) (a : D.cone_data_approximation_admissibility) : ∃ E : ℝ, ∀ t (r : ℝ)
      (ρ : κ → algebraic_element c.N → κ → ℂ), uniformly_expressible_family D t → t *ᵥ c.pt v₁ ∈ a.set → r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) →
      (∀ i, ∀ v ∈ c.Ω, ρ i v = proportional_entries_from θ i (t *ᵥ c.pt v)) → ∃ (i₀ : κ) (I : Fin c.N → κ), (∀ i, ‖ρ i₀ v₁ i‖ ≤ 1) ∧
        AnalyticOnNhd ℂ (fun v => ρ i₀ v ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, θ (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖ρ i₀ v‖ ≤ 3) ∧
          r ≤ ‖(fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det‖ := by
  classical
  have x₁ := (c.bij.1 v₁ h₁).1
  obtain ⟨C₁, l₁⟩ := lo D 3 κ _ _ a three_pos theta_specialization fun y hy => Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨C₂, l₂⟩ := lo D 3 (Fin (c.N + 1) → κ) _ (fun J y => (of fun j => row c θ y (J j)).det) a three_pos
    (fun J => wr D c 3 k (fun j y => θ y (J j)) fun j => theta_specialization _) fun y hy => by
      obtain ⟨i, z⟩ := Function.ne_iff.1 (b.model.ne y hy)
      obtain ⟨I, hI⟩ := group_action_analytic_solution.p_adic_lift_bound b hA (c₀ := i) (c.bij.2 y hy).1 (by rwa [(c.bij.2 y hy).2.1])
      exact ⟨_, (det_row_derivative_identity hA hy z I).2.trans_ne (mul_ne_zero (pow_ne_zero _ z) (LinearMap.isUnit_det _
        ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 hI))).ne_zero)⟩
  obtain ⟨B, e, germ_valuation_axioms, hB⟩ := block_matrix_theta_preservation b.jet_implies
  obtain ⟨δ, δ0, s, K, -, large_bound_formula, extend_scalars_submodule_theta_series_lie_algebra⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.Z_satisfies_relation c h₁
  obtain ⟨R, hR⟩ := large_bound_formula.isBounded.exists_norm_le
  obtain ⟨S, hS⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.sequence_selector_def (D := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 x₁)
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨G, germ_at_zero, hG⟩ : ∃ G : ℝ, 0 < G ∧ ∀ t, uniformly_expressible_family D t → ∀ v ∈ ball v₁ δ,
      ‖θ (t *ᵥ c.pt v)‖ ≤ G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e := ⟨B * (1 + D.n * (|S| * |R|)) ^ e, by positivity, fun t submonoid_element_is_nonsingular v boolean_component_weight => by
    rw [mul_assoc, ← mul_pow, add_mul, one_mul]
    refine (hB _ (submonoid_element_is_nonsingular.2 _ (c.bij.1 v (s boolean_component_weight)).1)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.lam_ge_1 _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (ultraproduct_germs_and_hyperfilter.matrix_vector_entry_bound
        (K := |S| * (1 + ‖t *ᵥ c.pt v₁‖)) (fun i j => (hS t submonoid_element_is_nonsingular.1 i j).1.trans (mul_le_mul_of_nonneg_right
          (le_abs_self S) (by positivity))) _ i).trans ?_)) e) (by positivity))
    rw [mul_assoc (D.n : ℝ), mul_right_comm |S| |R|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hR _ (extend_scalars_submodule_theta_series_lie_algebra boolean_component_weight)).trans (le_abs_self R)) (by positivity))
      (by positivity)⟩
  refine ⟨max (C₁ + e + Fintype.card κ * (4 * G) / δ) (C₂ + (e * (c.N + 1) + n : ℕ) +
    Fintype.card (Fin (c.N + 1) → κ) * (c.N + 1 : ℕ) * B ^ (c.N + 1) * (1 + |C|)), fun t r ρ submonoid_element_is_nonsingular m le hρ => ?_⟩
  have analytic : ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => θ (t *ᵥ c.pt v) i) v := fun i v boolean_component_weight =>
    ((hA i _ (c.bij.2 _ (submonoid_element_is_nonsingular.2 _ (c.bij.1 v boolean_component_weight).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (hr D c t submonoid_element_is_nonsingular v boolean_component_weight).1).congr
      ((c.op.1.eventually_mem boolean_component_weight).mono fun v boolean_component_weight => congrArg (θ · i) (c.bij.2 _ (submonoid_element_is_nonsingular.2 _ (c.bij.1 v boolean_component_weight).1)).2.1)
  have x := set_membership_in_X m
  have ne := b.model.ne _ x
  obtain ⟨i₀, -, max_bound_bounded_arithmetic_instances_3_2⟩ := Finset.univ.exists_max_image (fun i => ‖θ (t *ᵥ c.pt v₁) i‖)
    ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have h_d'_prop := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => max_bound_bounded_arithmetic_instances_3_2 i (Finset.mem_univ _)
  have z := norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le h_d'_prop)
  obtain ⟨I, hI⟩ := maximal_minor_det (row c θ (t *ᵥ c.pt v₁)) (i₀ := i₀) z fun i => max_bound_bounded_arithmetic_instances_3_2 i (Finset.mem_univ _)
  have mono : ∀ {E E' s : ℝ}, r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) → E' ≤ E →
      Real.exp (-(E' * (1 + ‖t *ᵥ c.pt v₁‖))) ≤ s → r ≤ s := fun a l b =>
    a.trans ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right l (by positivity)))).trans b)
  have r1 : r ≤ ‖θ (t *ᵥ c.pt v₁)‖ * δ / (4 * (G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e)) := mono le (le_max_left _ _)
    (extract_solution_from_related_config ((l₁ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => norm_le_pi_norm (θ (t *ᵥ c.pt v₁)) i).trans_eq (by
      rw [nsmul_eq_mul, Finset.card_univ]; field_simp))) (by positivity) (by positivity) (norm_nonneg _))
  have matrix_right_inverse := fun v (boolean_component_weight : v ∈ ball v₁ r) => analytic_at_coefficient (F := fun v => θ (t *ᵥ c.pt v)) (differentiableOn_pi.2 fun i v boolean_component_weight =>
    (analytic i v (s boolean_component_weight)).differentiableAt.differentiableWithinAt) (hG t submonoid_element_is_nonsingular) δ0 h_d'_prop ne ((mem_ball.1 boolean_component_weight).trans_le r1)
  refine ⟨i₀, I, fun i => ?_, fun v boolean_component_weight => ?_, fun v boolean_component_weight => ⟨(matrix_right_inverse v boolean_component_weight).2.1, (congrArg norm (hρ _ v (s (matrix_right_inverse v boolean_component_weight).1))).trans_le (matrix_right_inverse v boolean_component_weight).2.2⟩,
    mono le (le_max_right _ _) (extract_solution_from_related_config ((l₂ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun J _ => hI J).trans ?_))
      (norm_nonneg _) (by positivity) (norm_nonneg _))⟩
  · rw [hρ _ _ h₁]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 i (Finset.mem_univ _)) (norm_nonneg _))
  · have w := s (matrix_right_inverse v boolean_component_weight).1
    exact (analyticAt_pi_iff.2 fun p => (analytic (I p) v w).fun_div (analytic i₀ v w) (matrix_right_inverse v boolean_component_weight).2.1).congr
      ((c.op.1.eventually_mem w).mono fun v w => (congrArg (· ∘ I) (hρ i₀ v w)).symm)
  obtain ⟨d, e1⟩ := det_row_derivative_identity hA x z I
  have e2 : (fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det * D.twisted_determinant (t.map ofReal) (c.pt v₁) =
      (fderiv ℂ (fun v p => proportional_entries_from θ i₀ (c.pt v) (I p)) (c.cd (t *ᵥ c.pt v₁))).det := by
    rw [((HasFDerivAt.comp (f := fun v => c.cd (t *ᵥ c.pt v)) v₁ d.hasFDerivAt
      (hr D c t submonoid_element_is_nonsingular v₁ h₁).1.differentiableAt.hasFDerivAt).congr_of_eventuallyEq (f₁ := fun v => ρ i₀ v ∘ I)
        ((c.op.1.eventually_mem h₁).mono fun v w => congrArg (· ∘ I) ((hρ i₀ v w).trans
          (congrArg _ (c.bij.2 _ (submonoid_element_is_nonsingular.2 _ (c.bij.1 v w).1)).2.1.symm)))).fderiv]
    exact (congrArg (· * _) (LinearMap.det_comp _ _)).trans ((mul_assoc _ _ _).trans
      ((congrArg _ (hr D c t submonoid_element_is_nonsingular v₁ h₁).2).trans (mul_one _)))
  have g_inverse_lipschitz := ((cn D).1 _ (ultraproduct_germs_and_hyperfilter.map_ofReal_preserves submonoid_element_is_nonsingular.1) _ x₁ _ (ultraproduct_germs_and_hyperfilter.map_ofReal_preserves_action submonoid_element_is_nonsingular x₁)).2.2
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _,
    nonsing_inv_mul_cancel_right _ _ (ultraproduct_germs_and_hyperfilter.map_ofReal_preserves submonoid_element_is_nonsingular.1).1] at g_inverse_lipschitz
  replace g_inverse_lipschitz := g_inverse_lipschitz.trans_le (g _ x₁).2.1
  rw [e1, ← e2, nsmul_eq_mul, Finset.card_univ, norm_mul, norm_mul, norm_pow]
  have ring_int_embedding := norm_nonneg (D.twisted_determinant (t.map ofReal) (c.pt v₁))
  have g1 := (g _ x).2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
    (by positivity)) (g _ x).1.le)
  have t1 := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i₀).trans (hB _ x)) (c.N + 1)
  have w_of_EE_identity := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.lam_ge_1 (t *ᵥ c.pt v₁)
  generalize ‖D.twisted_determinant (t.map ofReal) (c.pt v₁)‖ = j at g_inverse_lipschitz ring_int_embedding ⊢
  generalize 1 + ‖t *ᵥ c.pt v₁‖ = w at g1 t1 w_of_EE_identity ⊢
  have delta_x_expansion_sum : j ≤ (1 + |C|) * w ^ n := by
    have := mul_le_mul_of_nonneg_left g_inverse_lipschitz (by positivity : 0 ≤ |C| * w ^ n)
    have := mul_le_mul_of_nonneg_right g1 (sq_nonneg j)
    have := one_le_pow₀ (n := n) w_of_EE_identity
    linarith [sq_nonneg (j - 1)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul t1 (mul_le_mul_of_nonneg_left delta_x_expansion_sum
    (norm_nonneg _)) (by positivity) (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  ring

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
