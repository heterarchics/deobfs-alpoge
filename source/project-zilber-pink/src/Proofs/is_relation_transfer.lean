import Proofs.intertwining_eigenspace

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open Matrix Complex almost_complex_lattice_automorphic.L
open W (isomorphism_intertwining height_growth_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up proj_second_component image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V bool_flag_fin4 localized_domain_carrier_is_X)
open Z.ultraproduct_germs_and_hyperfilter (map_ofReal_mul_local_invertibility_and_analytic_estimates exists_inverse_pair_acting_on_y0)

section
variable {n : ℕ} {L L' : structure_alt_jac n} {g g' h : sq_matrix n ℝ} {a a' : vec_2 n ℝ} {m : a ∈ special_mu_set L} {m' : a' ∈ special_mu_set L'} (i : Is L L' g g')
  (b : g *ᵥ a ∈ almost_complex_lattice_automorphic.affine_set L' a')
include i b
lemma Is.submonoid_element_is_nonsingular (r : uniformly_expressible_family ⟨n, L, a, m⟩ h) : uniformly_expressible_family ⟨n, L', a', m'⟩ (g * (h * g')) :=
  have j := (i.symm.mul (is_conj_transpose_inverse r)).mul i
  ⟨⟨isUnit_det_of_right_inverse j.e, j.h⟩, fun y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact i.affine_set b m (r.2 _ (i.symm.affine_set (i.conjugate_sandwich_eq_id b m m') m' hy))⟩
lemma Is.beta_characterization_via_ring_hom (r : h ∈ height_growth_structure ⟨n, L, a, m⟩) : g * (h * g') ∈ height_growth_structure ⟨n, L', a', m'⟩ :=
  (isPreconnected_connectedComponentIn.image (fun h => g * (h * g')) (continuous_const.matrix_mul
    (continuous_id.matrix_mul continuous_const)).continuousOn).subset_connectedComponentIn
    ⟨1, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨h, r⟩), (congrArg _ (one_mul _)).trans i.e⟩
    (by rintro _ ⟨_, c, rfl⟩; exact i.submonoid_element_is_nonsingular b (connectedComponentIn_subset {g | uniformly_expressible_family ⟨n, L, a, m⟩ g} 1 c)) ⟨h, r, rfl⟩
lemma Is.M_of : ∃ h₀ G G', uniformly_expressible_family ⟨n, L', a', m'⟩ h₀ ∧ Is L L' G G' ∧ a' = G *ᵥ a ∧ g = h₀ * G := by
  obtain ⟨h₀, k, r, r', e, z⟩ := exists_inverse_pair_acting_on_y0 (D := ⟨n, L', a', m'⟩) b
  have j : Is L' L' h₀ k := ⟨e, r.1.2⟩
  exact ⟨h₀, _, _, r, i.mul j.symm, by rw [← mulVec_mulVec, ← show h₀ *ᵥ a' = _ from z, j.b_matrix_equality_from_gamma], by rw [← mul_assoc, e, one_mul]⟩
lemma Is.is_relation_function_transfer (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) {f : vec_2 n ℝ → ℂ} (k : data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition ⟨n, L', a', m'⟩ f) : data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  obtain ⟨h₀, G, G', r, j, e, rfl⟩ := i.M_of (m' := m') b
  simpa only [mulVec_mulVec] using j.jet_implies (m := m) e (fixed_under_composed_action matrix_entry_bound_conjTranspose r k)
lemma Is.analytic_on_chart_iff (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (f : vec_2 n ℝ → ℂ) : data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition ⟨n, L', a', m'⟩ f ↔ data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) :=
  ⟨i.is_relation_function_transfer b matrix_entry_bound_conjTranspose, fun k => by simpa only [i.symm.b_matrix_equality_from_gamma] using i.symm.is_relation_function_transfer (m := m') (i.conjugate_sandwich_eq_id b m m') matrix_entry_bound_conjTranspose k⟩
end

theorem transpose_2 (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : lie_algebra_padic_definitions := by
  rintro ⟨n, L, a, m⟩ ⟨n', L', a', m'⟩ g ⟨h1, rfl : n = n', h2, b⟩
  have i : Is L L' g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (h1.trans (Module.finrank_fin_fun ℝ).symm))))), h2⟩
  have b' := i.conjugate_sandwich_eq_id b m m'
  refine ⟨Set.InvOn.bijOn (f' := (g⁻¹ *ᵥ ·)) ⟨fun x _ => i.b_matrix_equality_from_gamma x, fun x _ => i.symm.b_matrix_equality_from_gamma x⟩ (fun x => i.affine_set b m) fun x => i.symm.affine_set b' m',
    i.evaluation_norm_bound, i.co, i.analytic_on_chart_iff b matrix_entry_bound_conjTranspose, ?_⟩
  obtain ⟨h₀, G, G', r, j, e, eg⟩ := i.M_of (m' := m') b
  have mG : ∀ x ∈ affine_set L a, G *ᵥ x ∈ affine_set L' a' := fun x => j.affine_set (by rw [← e]; exact mem_connectedComponentIn m') m
  have H_satisfies_conditions : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  have h_e_in_group : ∀ h x, real_part_of_2i_mu ⟨n, L', a', m'⟩ (G * h * G') (G *ᵥ x) = real_part_of_2i_mu ⟨n, L, a, m⟩ h x := fun h x =>
    (congrArg (data_bundle_almost_complex_lattice_automorphic.twisted_determinant _ · _) (j.real_matrix_conjugation_identity h)).trans (j.twisted_determinant e _ x)
  have ideal_restriction : ∀ y x, data_bundle_almost_complex_lattice_automorphic.twisted_determinant ⟨n, L', a', m'⟩ (proj_second_component _ (G *ᵥ y)) (G *ᵥ x) = data_bundle_almost_complex_lattice_automorphic.twisted_determinant ⟨n, L, a, m⟩ (proj_second_component _ y) x := fun y x =>
    (congrArg (data_bundle_almost_complex_lattice_automorphic.twisted_determinant _ · _) (j.proj_second_component e y)).trans (j.twisted_determinant e _ x)
  have product_height : (fun x => real_part_of_2i_mu ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)) ∈ data_bundle_almost_complex_lattice_automorphic.tempered_analytic_functions ⟨n, L, a, m⟩ := by
    have := h_e_in_group (G' * h₀ * G)
    simp only [← mul_assoc, j.e, one_mul] at this
    simp only [mul_assoc, j.e, mul_one] at this
    simp only [this]
    exact matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn _
  have to_onnf_abbrev : ∀ x ∈ affine_set L a, ‖real_part_of_2i_mu ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖ ^ 2 * inner_product_of_Z_up ⟨n, L', a', m'⟩ (g *ᵥ x) = inner_product_of_Z_up ⟨n, L, a, m⟩ x :=
    fun x hx => by rw [H_satisfies_conditions]; exact (jacobian_norm_measure_invariance r (mG x hx)).trans (congrArg norm (ideal_restriction x x))
  obtain ⟨C, c, s, -⟩ := (cn ⟨n, L, a, m⟩).2.2.2.2
  obtain ⟨_, _, s', -⟩ := (cn ⟨n, L', a', m'⟩).2.2.2.2
  have n0 : ∀ x ∈ affine_set L a, real_part_of_2i_mu ⟨n, L', a', m'⟩ h₀ (G *ᵥ x) ≠ 0 := fun x hx z => (s x hx).1.ne (by rw [← to_onnf_abbrev x hx, z]; simp)
  refine ⟨_, product_height, ⟨?_, 1 + |C|, c, fun x hx => ?_⟩, fun x hx => ⟨to_onnf_abbrev x hx, fun y hy => ?_⟩, fun h₁ h paired_weight_bracket_h_e_o => ⟨?_, ?_, fun basis_matrices x hx => ?_⟩⟩
  · simpa only [pow_one, one_div] using matrix_entrywise_analytic_complex_structure_analytic_matrices.P.division_preserves_membership (f := fun _ => 1) ⟨fun _ => 1, differentiableOn_const 1, fun _ _ => rfl⟩ product_height.1 n0 1
  · have p := norm_pos_iff.2 (n0 x hx)
    have q := (s x hx).2.2.2.1
    have o : 1 ≤ (1 + ‖x‖) ^ c := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
    replace q := q.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) ((to_onnf_abbrev x hx).symm.trans_le
      (mul_le_of_le_one_right (sq_nonneg _) (s' _ (i.affine_set b m hx)).2.1)) (s x hx).1.le (by positivity))
    rw [← div_le_iff₀ (pow_pos p 2), one_div, ← inv_pow] at q
    rw [norm_inv]
    nlinarith [sq_nonneg (‖real_part_of_2i_mu ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖⁻¹ - 1), inv_pos.2 p]
  · rw [H_satisfies_conditions, H_satisfies_conditions]
    exact (jacobian_cocycle_identity r (mG x hx) (mG y hy)).trans (ideal_restriction y x)
  all_goals
    have e1 : h = g * (h₁ * g⁻¹) := by rw [← mul_assoc, ← show h * g = g * h₁ from paired_weight_bracket_h_e_o, mul_assoc, i.e, mul_one]
    have e2 : h₁ = g⁻¹ * (h * g) := by rw [show h * g = g * h₁ from paired_weight_bracket_h_e_o, ← mul_assoc, i.e', one_mul]
  · exact ⟨fun k => e2 ▸ i.symm.submonoid_element_is_nonsingular b' k, fun k => e1 ▸ i.submonoid_element_is_nonsingular b k⟩
  · exact ⟨fun k => e2 ▸ i.symm.beta_characterization_via_ring_hom b' k, fun k => e1 ▸ i.beta_characterization_via_ring_hom b k⟩
  have r1 := j.submonoid_element_is_nonsingular (m := m) (m' := m') (mG a (mem_connectedComponentIn m)) (e2 ▸ i.symm.submonoid_element_is_nonsingular b' basis_matrices)
  have t := bilinear_form_group_action_transform r1 (mG x hx) (h₀.map ofReal)
  rw [← mulVec_mulVec, ← mulVec_mulVec, j.b_matrix_equality_from_gamma, ← map_ofReal_mul_local_invertibility_and_analytic_estimates, ← mul_assoc G, h_e_in_group, ← mul_assoc, ← mul_assoc, ← eg,
    ← show h * g = g * h₁ from paired_weight_bracket_h_e_o, eg, mul_assoc, mul_assoc, j.e, mul_one, map_ofReal_mul_local_invertibility_and_analytic_estimates] at t
  rw [H_satisfies_conditions]
  exact (bilinear_form_group_action_transform r (mG x hx) _).symm.trans t

theorem is_relation_secondary_result (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : domain_regular_axiom := fun D y hy => by
  obtain ⟨g, g', r, r', e, z⟩ := exists_inverse_pair_acting_on_y0 hy
  refine ⟨fun f => ?_, ?_, fun x hx => ⟨star_symmetry x y, fun c => ?_, ?_, fun g a => jacobian_cocycle_identity a hx hy⟩, fun θ x hx => ?_⟩
  · have := Is.analytic_on_chart_iff (g := 1) (g' := 1) (m := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 hy) (m' := D.mem) ⟨one_mul 1, by simp⟩ (by rwa [one_mulVec]) matrix_entry_bound_conjTranspose f
    simp only [one_mulVec] at this
    rw [holomorphic_extension, ← localized_domain_carrier_is_X hy]
    exact this
  · have k := jacobian_cocycle_identity r zero_mem_V zero_mem_V
    have k' := congrArg ofReal (jacobian_norm_measure_invariance r zero_mem_V)
    rw [z, bilinear_form_basepoint_one cn zero_mem_V, mul_assoc, star_def, mul_conj'] at k
    rw [z, show inner_product_of_Z_up D D.y₀ = 1 from (congrArg norm (bilinear_form_basepoint_one cn zero_mem_V)).trans norm_one, ofReal_mul, ofReal_pow, ofReal_one] at k'
    exact (eq_inv_of_mul_eq_one_left k).trans (eq_inv_of_mul_eq_one_right k').symm
  · have k := jacobian_cocycle_identity r (r'.2 x hx) zero_mem_V
    rw [z, mulVec_mulVec, e, one_mulVec, c, zero_mul, zero_mul, bilinear_form_basepoint_one cn (r'.2 x hx)] at k
    exact zero_ne_one k
  · have k : ∀ x y, coercion_difference D y x = -((x - y) ⬝ᵥ transpose_relation D.L ℝ *ᵥ (x - y)) + 2 * ((ad D.L ℝ y *ᵥ x) ⬝ᵥ transpose_relation D.L ℝ *ᵥ ad D.L ℝ y *ᵥ x) :=
      fun x y => by
      rw [show ad D.L ℝ y *ᵥ x = ad D.L ℝ y *ᵥ (x - y) by rw [mulVec_sub, ad_self_zero, sub_zero], ad_skew_orthogonality, coercion_difference, evaluation_norm_bound, data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, neg_mulVec,
        ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_neg,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [k, k, ad_antisymmetric_simultaneous_diagonalization_lie y x, ← neg_sub x y]
    simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have a : uniformly_expressible_family D (NormedSpace.exp (θ • ad D.L ℝ y)) := ad_smul_linear_bilinear_symplectic_bounds θ y ▸ exp_ad_preserves_data_structure D _
  have c : (NormedSpace.exp (θ • ad D.L ℝ y)).map ofReal = NormedSpace.exp ((θ : ℂ) • D.embed_right_real y) := by
    rw [N.exp_derivative_projection.matrix_exp_continuous, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real]
    exact congrArg _ (Matrix.ext fun _ _ => ofReal_mul _ _)
  have f : NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ y = y := funext fun j => ofReal_injective (congrFun (show unit_conjugate _ = unit_conjugate y by
    rw [mat_vec_mul_commutes_real_embedding, c, exp_eigenvector_central_idempotent_decomposition (a := 0) (by rw [smul_mulVec, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_self_zero, smul_zero, zero_smul]), exp_zero, one_smul]) j)
  have := (is_conj_transpose_inverse a).co (m := D.mem) (m' := D.mem) y x
  rw [f, c] at this
  refine this.trans (exp_eigenvector_central_idempotent_decomposition ?_)
  rw [smul_mulVec, show D.embed_right_real y *ᵥ D.co y x = _ from N.matrix_regularity_and_sqrt.conjugate_eigenvector_eigenvalue_neg_I (N.matrix_regularity_and_sqrt.uniform_ball hy) (((arc_relation_property_instance D).1 y hy).2 x hx).1, smul_smul, mul_neg]

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
