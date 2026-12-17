import Proofs.analytic_chart_zero_product

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.Ab
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (property_N : N.structural_axioms) (cast_to_complex : trivial_spectrum) (over_matrix_identity : jet_bundle_axioms) {k : ℕ} {f g f' : function_fin_to_complex D} {y : vec_2 D.n ℝ}
  {β γ : gl_int D.n}

theorem analytic_local_inverse_germ_extension_and_analytic_topology {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Φ : E → F} {a : E} (h : AnalyticAt ℂ Φ a) (i : Function.Injective (fderiv ℂ Φ a)) :
    ∃ Ψ : F → E, ∀ᶠ x in 𝓝 a, Ψ (Φ x) = x := by
  obtain ⟨L, hL⟩ := (fderiv ℂ Φ a).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  have : HasStrictFDerivAt (L ∘ Φ) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) a :=
    ((LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp a h.hasStrictFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v)
  exact ⟨fun z => this.localInverse _ _ _ (L z), this.eventually_left_inverse⟩
theorem jet_equality_from_invariants {c d : compatible_data D} (h1 : c.σ = d.σ) (h2 : c.y = d.y) (h3 : c.y' = d.y') (h4 : c.h = d.h) (z : K.lam d ≠ 0)
    (h5 : K.lam c = K.lam d) : c = d := by
  obtain ⟨σ, y, y', h, s, o⟩ := c
  obtain ⟨σ₁, y₁, tensor_compat_var, h₁, s₁, o₁⟩ := d
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  obtain rfl : s = s₁ := mul_right_cancel₀ (right_ne_zero_of_mul z) h5
  rfl
theorem action_inv_right (γ : gl_int D.n) (y : vec_2 D.n ℝ) : multiplicative_action_instance γ⁻¹ (multiplicative_action_instance γ y) = y := by rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one]

section
include cn
theorem mat2_mul_apply (h : γ ∈ D.tag_of 3) (hy : y ∈ D.X) : matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β k f) y = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (β * γ) k f y := by
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, action_composition_group_action_height_bounds_2, int_matrix_mul_compat_complex, (vector_x cn (membership_implies_condition h) hy).2.1, mul_pow, div_div]
theorem mat2_inv_formula (h : γ ∈ D.tag_of 3) (hy : y ∈ D.X) : matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ⁻¹ k (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f) y = f y := by
  rw [mat2_mul_apply cn (inv_mem h) hy, mul_inv_cancel, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, gl_rep_one, show integer_cast_bound_at_level D 1 = 1 from automorphic_forms_lie_algebra.B.gl_int_to_matrix_R_one, unit_element_one cn hy, one_pow, div_one]
theorem twist_trivial_on_invariant (m : D.symplectic_change_of_basis 3 k f) (h : γ ∈ D.tag_of 3) (hy : y ∈ D.X) : matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f y = f y :=
  (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (vector_x cn (membership_implies_condition h) hy).1))
end
include K cast_to_complex in
theorem coordinate_map_agreement (h : γ ∈ D.tag_of 3) (hy : y ∈ D.X) : map_submodule_by_linear D (integer_cast_bound_at_level D γ) y = multiplicative_action_instance γ y :=
  (cast_to_complex D K _ (gamma_decomposition_galois_analytic_approximation (membership_implies_condition h)).1 y hy _ ((gamma_decomposition_galois_analytic_approximation (membership_implies_condition h)).2.2 y hy)).1

include over_matrix_identity
theorem jet_local_equality_characterization {c : compatible_data D} (h : K.J c k f f') : K.J c k g f' ↔ f =ᶠ[𝓝[D.X] c.y] g := by
  obtain ⟨d, -, -, e, -, -, i⟩ := (over_matrix_identity D K c).2.2.2.2.2.2.1
  rw [i, ← e]
  exact ((over_matrix_identity D K d).2.2.2.1 _ _ _ ((i _ _ _).1 h)).2.2.2.1 g
include cn cast_to_complex
theorem iterated_power_tower_bounded_height_finiteness (d : compatible_data D) (h : γ ∈ D.tag_of 3) : ∃ d' : compatible_data D, d'.σ = d.σ ∧ d'.y' = d.y' ∧
    ∀ k f g, K.J d k (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f) g → K.J d' k f g := by
  have m := group_action_preserves_subset (membership_implies_condition h) d.ok.1
  have a := gamma_decomposition_galois_analytic_approximation (membership_implies_condition (inv_mem h))
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties⟩ := (over_matrix_identity D K d).2.2.2.2.2.2.2.2.2 _ a.1 _ m _ (a.2.2 _ m)
  rw [action_inv_right] at sum_bounded_by_next_growth
  obtain ⟨-, -, -, -, -, -, -, cm, zeta_norm_bounds, -⟩ := over_matrix_identity D K t
  obtain ⟨u, u1, -, triple_product_of_t_minus_one_is_zero, -, -, -, h_u_pow_7_le_one⟩ := cm d sum_bounded_by_next_growth.symm
  refine ⟨u, by rw [u1, t1]; rfl, triple_product_of_t_minus_one_is_zero, fun k f g j => h_u_pow_7_le_one _ _ _ _ (((zeta_norm_bounds t1).2 _ _ _).2 ⟨sum_bounded_by_next_growth ▸ ((over_matrix_identity D K d).2.2.2.1 _ _ _ j).1,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) j⟩
  rw [implies_four_properties, one_pow, one_smul, opaque_implication_3, rescaled_function, coordinate_map_agreement K cast_to_complex (inv_mem h) hx]
  exact (mat2_inv_formula cn h hx).symm

include property_N
theorem existence_skew_hermitian_preserving_det (term_soudpy : central_idempotent_axioms) (etale_and_subring : rank_bound_property) {r : ℕ} {θ θ' : vec_2 D.n ℝ → Fin r → ℂ} (B : cartan_matrix_condition 3 k θ) {e : sq_matrix D.n ℝ} (i_e_anticommutation : idempotent_projection D e) {c d : compatible_data D}
    (b_jacobi_identity : K.flat_up_to_order c k θ θ') (hσ : d.σ = c.σ) (hy : d.y' = c.y') (integrated_counting_function : K.flat_up_to_order d k θ θ') : (∃ β ∈ D.tag_of 3, d.y = multiplicative_action_instance β c.y) ∧
    ∀ β ∈ D.tag_of 3, d.y = multiplicative_action_instance β c.y → K.lam d ^ k = K.lam c ^ k ∧
      c.h * (e.map ofReal).map c.σ = d.h * integer_cast_bound_at_level D β * (e.map ofReal).map c.σ ∧
        ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j) f) f' := by
  obtain ⟨I, inj, -⟩ := etale_and_subring D K k r θ B d.y d.ok.1
  obtain ⟨⟨𝒯, b, -⟩, -, theta_specialization, -⟩ := B
  obtain ⟨i, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose, choice_cubic_bound, iterate_six_unfold⟩ := (over_matrix_identity D K d).2.2.2.2.2.2.1
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, -, implies_conjunction_of_properties, roundtrip⟩ := (over_matrix_identity D K c).2.2.2.2.2.2.2.1 i (inv_gamma_mul_eq_one.trans hy)
  have h_sigma_refl : t.σ = .refl ℂ := by rw [t1, i_two_ge_one, hσ]; exact c.σ.self_trans_symm
  obtain ⟨-, -, -, -, -, -, -, cm, zeta_norm_bounds, -⟩ := over_matrix_identity D K t
  obtain ⟨tr, coordinate_growth_bound⟩ := zeta_norm_bounds h_sigma_refl
  rw [t2, sum_bounded_by_next_growth, iterate_three_eq_compose] at tr coordinate_growth_bound
  have ta := t.ok.2.2.1
  have hθ : ∀ᶠ x in 𝓝[D.X] c.y, θ x = (K.lam t ^ k / D.twisted_determinant t.h x ^ k) • θ (map_submodule_by_linear D t.h x) :=
    (eventually_all.2 fun a => ((coordinate_growth_bound _ _ _).1 (roundtrip _ _ _ _ (b_jacobi_identity a) ((iterate_six_unfold _ _ _).1 (integrated_counting_function a)))).2).mono fun x h => funext fun a =>
      (h a).trans (by simp only [rescaled_function, Pi.smul_apply, smul_eq_mul]; ring)
  obtain ⟨m0, m1, double_poly_map, -⟩ := cast_to_complex D K t.h ta c.y c.ok.1 d.y tr
  have pr : Tendsto (fun x => (t.h, x)) (𝓝[D.X] c.y) (𝓝 t.h ×ˢ 𝓝[D.X] c.y) := tendsto_const_nhds.prodMk tendsto_id
  have mt : Tendsto (map_submodule_by_linear D t.h) (𝓝[D.X] c.y) (𝓝[D.X] d.y) := fun O hO => (pr.eventually (m1 O hO)).mono fun x h => (h ta).2
  have h0 := hθ.self_of_nhdsWithin c.ok.1
  rw [m0] at h0
  have s0 := left_ne_zero_of_smul (h0.symm.trans_ne (b.model.ne _ c.ok.1))
  refine ⟨(b.sep _ c.ok.1 _ d.ok.1).1 ⟨_, inv_ne_zero s0, by rw [h0, inv_smul_smul₀ s0]⟩, fun β hβ eβ => ?_⟩
  have a := membership_implies_condition hβ
  have law : ∀ x ∈ D.X, θ (multiplicative_action_instance β x) = D.twisted_determinant (integer_cast_bound_at_level D β) x ^ k • θ x := fun x hx => funext fun l => (theta_specialization l).2 β hβ x hx
  have μ1 : D.twisted_determinant (integer_cast_bound_at_level D β) c.y ^ k * (K.lam t ^ k / D.twisted_determinant t.h c.y ^ k) = 1 := smul_left_injective ℂ (b.model.ne _ d.ok.1) (by
    beta_reduce
    rw [one_smul, mul_smul, ← h0, ← law _ c.ok.1, eβ])
  obtain ⟨Ψ, hΨ⟩ := analytic_local_inverse_germ_extension_and_analytic_topology (AnalyticAt.pi fun l => (analyticAt_fst.pow 1).mul (((analyticity_chart_equivalence K.tochart_data_structure d.ok.1).1
    ((over_matrix_identity D K d).2.2.2.1 _ _ _ (integrated_counting_function (I l))).1).comp_of_eq analyticAt_snd rfl)) inj
  have cd := (K.analytic.2 _ d.ok.1).tendsto
  have T1 := (tendsto_const_nhds (x := (1 : ℂ))).prodMk_nhds (cd.comp (show Tendsto (multiplicative_action_instance β) (𝓝[D.X] c.y) (𝓝[D.X] d.y) from eβ ▸
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin fun x => group_action_preserves_subset a))
  have iterated_tower_bounds := (((analytic_implies_continuous_galois_analytic_approximation K.tochart_data_structure (evaluation_map_well_defined cn (integer_cast_bound_at_level D β)).1 _ c.ok.1).tendsto.pow k).mul ((tendsto_const_nhds (x := K.lam t ^ k)).div
    ((double_poly_map.comp pr).pow k) (pow_ne_zero k ((cn D).1 _ ta _ c.ok.1 _ tr).1))).prodMk_nhds (cd.comp mt)
  rw [μ1] at iterated_tower_bounds
  have a' := gamma_decomposition_galois_analytic_approximation (membership_implies_condition (inv_mem hβ))
  have fx := ((term_soudpy D e i_e_anticommutation).2.2.2 _ c.ok.1).2 (integer_cast_bound_at_level D β⁻¹ * t.h) ⟨by rw [det_mul]; exact a'.1.1.mul ta.1, L.parabolic_automorphism_structure.mul a'.1.2 ta.2⟩ (by
    filter_upwards [T1.eventually hΨ, iterated_tower_bounds.eventually hΨ, hθ, pr.eventually (m1 _ univ_mem), self_mem_nhdsWithin]
      with x e1 e2 g_inverse_lipschitz eventually_property_c_at_top hx
    have eventually_property_c_at_top : N.is_fixed_point_condition D t.h x (map_submodule_by_linear D t.h x) := (eventually_property_c_at_top ta).1
    have p1 := (K.bij.2 _ (group_action_preserves_subset a hx)).2.1
    have p2 := (K.bij.2 _ eventually_property_c_at_top.1).2.1
    have bounded_height_and_index_main_implication : K.cd (map_submodule_by_linear D t.h x) = K.cd (multiplicative_action_instance β x) := congrArg Prod.snd (e2.symm.trans ((congrArg Ψ (funext fun l => by
      change _ ^ 1 * θ (K.pt (K.cd (map_submodule_by_linear D t.h x))) (I l) = 1 ^ 1 * θ (K.pt (K.cd (multiplicative_action_instance β x))) (I l)
      rw [p1, p2, law x hx, g_inverse_lipschitz, pow_one, pow_one, one_mul]
      exact mul_assoc _ _ _)).trans e1))
    rw [p2.symm.trans ((congrArg K.pt bounded_height_and_index_main_implication).trans p1)] at eventually_property_c_at_top
    have := ((((property_N D).2.2 x hx).2.2.2 _ _ ta eventually_property_c_at_top).2.1 _ _ a'.1).1 (a'.2.2 _ eventually_property_c_at_top.1)
    rwa [action_inv_right] at this)
  have he : t.h * e.map ofReal = integer_cast_bound_at_level D β * e.map ofReal := by
    conv_rhs => rw [← fx, ← mul_assoc, ← mul_assoc, show integer_cast_bound_at_level D β * integer_cast_bound_at_level D β⁻¹ = 1 from (automorphic_forms_lie_algebra.B.gl_int_to_matrix_R_inv β).1, one_mul]
  have hm := fun x hx => ((term_soudpy D e i_e_anticommutation).2.2.2 x hx).1 _ _ he
  rw [(hm _ c.ok.1).2, mul_div_cancel₀ _ (pow_ne_zero k (vector_x cn a c.ok.1).1)] at μ1
  have Λ : d.σ (K.lam t) * K.lam d = K.lam c := by rw [implies_conjunction_of_properties, map_mul, i_two_ge_one, RingEquiv.apply_symm_apply, mul_assoc, choice_cubic_bound, mul_one]
  have make_tuple : ∀ A : sq_matrix D.n ℂ, (A.map d.σ.symm).map d.σ = A := fun A => Matrix.ext fun _ _ => d.σ.apply_symm_apply _
  have H : d.h * t.h.map d.σ = c.h := by rw [opaque_implication_3, iterate_four_eq_compose, i_two_ge_one, Matrix.map_mul, make_tuple, make_tuple, mul_nonsing_inv_cancel_left _ _ d.ok.2.2.1.1]
  refine ⟨by rw [← Λ, mul_pow, ← map_pow, μ1, map_one, one_mul], ?_, fun j f f' h => ?_⟩
  · rw [← H, ← hσ, mul_assoc, ← Matrix.map_mul, he, Matrix.map_mul, mul_assoc,
      show (integer_cast_bound_at_level D β).map d.σ = integer_cast_bound_at_level D β from Matrix.ext fun _ _ => map_intCast d.σ _]
  · obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, -, h_inv_pow6_lower, h_u_pow_7_le_one⟩ := cm d (sum_bounded_by_next_growth.trans iterate_three_eq_compose).symm
    rw [← jet_equality_from_invariants K (c := u) (d := c) (by rw [u1, h_sigma_refl, hσ]; rfl) (double_submodule_via_product.trans t2) (triple_product_of_t_minus_one_is_zero.trans hy) (u4.trans H) (over_matrix_identity D K c).1 (h_inv_pow6_lower.trans Λ)]
    refine h_u_pow_7_le_one _ _ _ _ ((coordinate_growth_bound _ _ _).2 ⟨((over_matrix_identity D K d).2.2.2.1 _ _ _ h).1, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) h
    rw [pow_mul, μ1, one_pow, one_smul, rescaled_function, (hm x hx).1, (hm x hx).2, coordinate_map_agreement K cast_to_complex hβ hx, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure]

theorem ramification_transfer_from_etale_localization (term_soudpy : central_idempotent_axioms) (etale_and_subring : rank_bound_property) : nilpotent_matrix_statement := fun D K k r θ B e c d θ' i_e_anticommutation b_jacobi_identity hσ hy integrated_counting_function => by
  obtain ⟨⟨β, h, b⟩, a⟩ := existence_skew_hermitian_preserving_det K cn property_N cast_to_complex over_matrix_identity term_soudpy etale_and_subring B i_e_anticommutation b_jacobi_identity hσ hy integrated_counting_function
  obtain ⟨a1, a2, a3⟩ := a β h b
  exact ⟨a1, β, h, b, a2, fun j f f' => ⟨a3 j f f', fun i => (jet_local_equality_characterization K over_matrix_identity (((existence_skew_hermitian_preserving_det K cn property_N cast_to_complex over_matrix_identity term_soudpy etale_and_subring B i_e_anticommutation integrated_counting_function hσ.symm hy.symm b_jacobi_identity).2
    β⁻¹ (inv_mem h) (by rw [b, action_inv_right])).2.2 j _ _ i)).2 (eventually_mem_nhdsWithin.mono fun x hx => mat2_inv_formula cn h hx)⟩⟩

end almost_complex_lattice_automorphic.galois_descent_framework.Ab
