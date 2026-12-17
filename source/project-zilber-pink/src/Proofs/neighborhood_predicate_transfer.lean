import Proofs.eigenform_twist_character

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.local_data_structure_weight_decomposition_proximity
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.galois_descent_framework.Ab
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (group_action_preserves_subset)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) (H : good_element_structure_graded_factorization_step) {k w r : ℕ} {x y : vec_2 D.n ℝ} {T : compatible_data D} {β : gl_int D.n} {e : sq_matrix D.n ℝ}
  {θ η : vec_2 D.n ℝ → Fin r → ℂ} {h h' : sq_matrix D.n ℂ}

def Q (k : ℕ) (e : sq_matrix D.n ℝ) (η θ : vec_2 D.n ℝ → Fin r → ℂ) (h : sq_matrix D.n ℂ) (x : vec_2 D.n ℝ) : Prop :=
  ∃ T : compatible_data D, T.σ = .refl ℂ ∧ T.y = x ∧ K.flat_up_to_order T k η θ ∧ T.h * e.map ofReal = h * e.map ofReal

include H K in
theorem exists_element_satisfying_conditions (cm : commutant_extension_with_group_action) (i_e_anticommutation : idempotent_projection D e) (s : T.σ = .refl ℂ) {Γ : Subgroup (gl_int D.n)} (i : Γ.relIndex (D.tag_of 3) ≠ 0)
    (p : ∀ γ ∈ Γ, γ ∈ D.tag_of 3 → ∃ β ∈ D.tag_of 3, T.h * integer_cast_bound_at_level D γ * e.map ofReal = integer_cast_bound_at_level D β * T.h * e.map ofReal) :
    ∃ a, degree_bound_transfer D a ∧ le_pow_base_bound D a * e.map ofReal = T.h * e.map ofReal ∧ map_to_real_x a *ᵥ T.y = T.y' := by
  obtain ⟨c, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, -⟩ := (H.over_matrix_identity D K T).2.2.2.2.2.2.1
  rw [s] at a1 a_le_t_minus_invR_times_J_with_Q
  replace a_le_t_minus_invR_times_J_with_Q : c.h = T.h⁻¹ := a_le_t_minus_invR_times_J_with_Q
  have u := T.ok.2.2.1.1
  have z : ∀ γ ∈ D.tag_of 3, integer_cast_bound_at_level D γ * e.map ofReal = e.map ofReal * integer_cast_bound_at_level D γ := fun γ m => transformed_index_eq γ ▸ root_of_unity_map K H T i_e_anticommutation (transformed_gamma_satisfies_condition H m)
  obtain ⟨a, q, p1, p2⟩ := cm D e c Γ i_e_anticommutation a1 (e_is H i_e_anticommutation a1) i fun γ m => (p γ m.1 m.2).imp fun β b => ⟨b.1, calc
    _ = T.h⁻¹ * (T.h * integer_cast_bound_at_level D γ * e.map ofReal) * T.h⁻¹ := by rw [a_le_t_minus_invR_times_J_with_Q, mul_assoc T.h, nonsing_inv_mul_cancel_left _ _ u, z γ m.2]
    _ = _ := by rw [b.2, mul_assoc (integer_cast_bound_at_level D β), e_is H i_e_anticommutation s, ← mul_assoc (integer_cast_bound_at_level D β), mul_assoc T.h⁻¹,
      mul_nonsing_inv_cancel_right _ _ u, z β b.1, ← mul_assoc, ← a_le_t_minus_invR_times_J_with_Q, e_is H i_e_anticommutation a1]⟩
  have q' := ((H.el D).2.1 a q).1
  have i_two_ge_one := galois_descent_framework.K.rational_matrix_inverse_product q.1
  replace p1 : e.map ofReal * le_pow_base_bound D a = _ := (Matrix.map_mul (f := ofRealHom)).symm.trans p1
  refine ⟨_, q', ?_, by rw [← a3, ← p2, mulVec_mulVec, mul_eq_one_comm.1 i_two_ge_one, one_mulVec, a2]⟩
  have inv_gamma_mul_eq_one : le_pow_base_bound D a * le_pow_base_bound D a⁻¹ = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans
    ((congrArg (·.map ofReal) i_two_ge_one).trans (Matrix.map_one _ ofReal_zero ofReal_one))
  rw [← mul_one (T.h * _), ← inv_gamma_mul_eq_one, ← mul_assoc, mul_assoc T.h, p1, a_le_t_minus_invR_times_J_with_Q, ← mul_assoc, e_is H i_e_anticommutation s, mul_nonsing_inv_cancel_right _ _ u,
    root_of_unity_map K H T i_e_anticommutation q']

variable {K} (B : cartan_matrix_condition 3 k θ)
include H B
theorem lift_to_QD (s : T.σ = .refl ℂ) (j : K.flat_up_to_order T k η θ) : ∀ᶠ x in 𝓝[D.X] T.y, Q K k e η θ T.h x := by
  obtain ⟨t, p⟩ := (H.over_matrix_identity D K T).2.2.2.2.2.2.2.2.1 s
  filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually ((H.cast_to_complex D K _ T.ok.2.2.1 _ T.ok.1 _ t).2.1 _
    self_mem_nhdsWithin), eventually_all.2 fun i => eventually_eventually_nhdsWithin.2 ((p _ _ _).1 (j i)).2,
    self_mem_nhdsWithin] with x a b hx
  obtain ⟨d, d1, d2, -, D4_vec_mul_injective, -, derivation_six_is_zero⟩ := mk K H T T.ok.2.2.1 hx (a T.ok.2.2.1).1 (H.over_matrix_identity D K T).1
  exact ⟨d, d1, d2, fun i => derivation_six_is_zero _ _ _ (jet_implies H (B.2.2.1 i).1 (a T.ok.2.2.1).2) (b i), by rw [D4_vec_mul_injective]⟩
theorem shift (i_e_anticommutation : idempotent_projection D e) (a : Q K k e η θ h x) (b : Q K k e η θ h' x) (p : Q K k e η θ h y) : Q K k e η θ h' y := by
  obtain ⟨c, c1, c2, abs_le_one_cases, main_result_step_three⟩ := a
  obtain ⟨d, d1, d2, d3, D4_vec_mul_injective⟩ := b
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := p
  obtain ⟨β, m, -, q, -⟩ := third_root_scalar_existence H B i_e_anticommutation abs_le_one_cases (d1.trans c1.symm) (d2.trans c2.symm) d3
  obtain ⟨u, u1, double_submodule_via_product, -, u4, h_snd_bound⟩ := post K H T (transformed_gamma_satisfies_condition H m)
  exact ⟨u, u1.trans t1, double_submodule_via_product.trans t2, fun i => (h_snd_bound _ _ _ (B.2.2.1 i).1).2 (J_relation_respects_eq H (sum_bounded_by_next_growth i) (fun _ _ => rfl) fun x hx => by
    rw [invariance_under_map, twist_trivial_on_invariant H.cn (B.2.2.1 i) m hx]), by rw [u4, transformed_index_eq, mul_assoc, opaque_implication_3, ← D4_vec_mul_injective, q c1, mul_assoc, main_result_step_three]⟩
theorem const (i_e_anticommutation : idempotent_projection D e) (a : ∀ x ∈ D.X, ∃ T : compatible_data D, T.σ = .refl ℂ ∧ T.y = x ∧ K.flat_up_to_order T k η θ) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    Q K k e η θ h x → Q K k e η θ h y :=
  isPreconnected_connectedComponentIn.induction₂' (fun x y => Q K k e η θ h x → Q K k e η θ h y) (fun x hx => by
    obtain ⟨T, t1, rfl, sum_bounded_by_next_growth⟩ := a x hx
    exact (lift_to_QD H B t1 sum_bounded_by_next_growth).mono fun y p => ⟨fun q => shift H B i_e_anticommutation ⟨T, t1, rfl, sum_bounded_by_next_growth, rfl⟩ q p,
      fun q => shift H B i_e_anticommutation p q ⟨T, t1, rfl, sum_bounded_by_next_growth, rfl⟩⟩) (fun _ _ _ _ _ _ p q => q ∘ p) hx hy

omit B in
theorem neighborhood_property_from_trivial_hypotheses (la : lam_power_invariance_axioms) (cm : commutant_extension_with_group_action) : neighborhood_property := by
  intro D K k r θ B e c i_e_anticommutation he b_jacobi_identity t
  refine ⟨fun j f m => ⟨?_, ?_⟩, fun g d q s p integrated_counting_function => ?_⟩
  · exact (up H B b_jacobi_identity (fun x hx => (t x hx).2) (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  · exact (teichmuller_downward H B b_jacobi_identity t (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  obtain ⟨η, e1, e2⟩ := up H B b_jacobi_identity (fun x hx => (t x hx).2) (fun _ => dvd_rfl) fun i => independence_under_group_translation (K := K) H B dvd_rfl (theta_components_satisfy H B i) q
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties, implies_conjunction_of_properties⟩ := composition_lift_existence K H q s p
  have componentwise_lift : K.flat_up_to_order T k (fun y i => η i y) θ := fun i => (implies_conjunction_of_properties _ _ _ _ (integrated_counting_function i)).2 (e1 i).2
  obtain ⟨Γ, i, hΓ⟩ := lift_matrix_invariance H fun i => (e1 i).1
  obtain ⟨a, semiconj_map, a1, a2⟩ := exists_element_satisfying_conditions K H cm i_e_anticommutation t1 i fun γ m ad_J_is_idempotent_cubed => by
    obtain ⟨v, v1, v2, v3, bound_g_by_beta_J⟩ := const H B i_e_anticommutation (fun x hx => by
      obtain ⟨c', ⟨c1, c2, -⟩, main_result_step_three⟩ := e2 x hx
      obtain ⟨d', d1, d2, d3⟩ := (t _ ((submonoid_element_is_nonsingular H q).2 _ c'.ok.1)).1
      obtain ⟨T, t1, t2, -, -, -, implies_conjunction_of_properties⟩ := composition_lift_existence K H q (d1.trans c1.symm) d2
      exact ⟨T, t1, t2.trans c2, fun i => (implies_conjunction_of_properties _ _ _ _ (d3 i)).2 (main_result_step_three i)⟩) T.ok.1 ((submonoid_element_is_nonsingular H (transformed_gamma_satisfies_condition H ad_J_is_idempotent_cubed)).2 _ T.ok.1) ⟨T, t1, rfl, componentwise_lift, rfl⟩
    obtain ⟨u, u1, double_submodule_via_product, -, u4, -, h_inv_pow6_lower⟩ := pre K H (transformed_gamma_satisfies_condition H ad_J_is_idempotent_cubed) T.ok.1 v2
    obtain ⟨β, bound_iterated, -, k_leq_R_bound, -⟩ := third_root_scalar_existence H B i_e_anticommutation componentwise_lift (u1.trans (v1.trans t1.symm)) double_submodule_via_product fun i =>
      J_relation_respects_eq H (h_inv_pow6_lower _ _ _ (v3 i)) (fun x hx => by rw [invariance_under_map]; exact hΓ γ m i x hx) fun _ _ => rfl
    exact ⟨β, bound_iterated, by rw [← k_leq_R_bound t1, u4, ← transformed_index_eq, mul_assoc, mul_assoc, root_of_unity_map K H T i_e_anticommutation (transformed_gamma_satisfies_condition H ad_J_is_idempotent_cubed), ← mul_assoc, ← mul_assoc, bound_g_by_beta_J]⟩
  have ch := (H.term_soudpy D e i_e_anticommutation).2.2.1 c he
  have l1 : K.lam T ^ k = 1 := mul_right_cancel₀ (pow_ne_zero k (H.over_matrix_identity D K c).1) (by
    rw [← mul_pow, implies_four_properties, one_mul]
    exact la D K k r θ B _ θ (fun x hx => (t x hx).2) _ d _ c ⟨s, rfl, integrated_counting_function⟩ ⟨rfl, rfl, b_jacobi_identity⟩)
  refine ⟨a, semiconj_map, by rw [← t2, a2, sum_bounded_by_next_growth], by rw [← opaque_implication_3, mul_assoc, mul_assoc, ch, ← mul_assoc, ← mul_assoc, a1], fun j f f' J =>
    (implies_conjunction_of_properties _ _ _ _ J).1 ((((H.over_matrix_identity D K T).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨sum_bounded_by_next_growth ▸ (alg_hom_rename H J).2.1,
      eventually_mem_nhdsWithin.mono fun x hx => ?_⟩)⟩
  obtain ⟨integer_matrix_one, total_scale⟩ := ((H.term_soudpy D e i_e_anticommutation).2.2.2 x hx).1 _ _ a1
  rw [pow_mul, l1, one_pow, one_smul, ← transformed_operator_agrees K H semiconj_map hx, rescaled_function, rescaled_function, integer_matrix_one, total_scale]

omit H B in
theorem neighborhood_property_conclusion (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (cast_to_complex : trivial_spectrum) (over_matrix_identity : jet_bundle_axioms) (term_soudpy : central_idempotent_axioms) (it : analytic_function_axioms) (rk : jet_polynomial_factorization) (un : nilpotent_matrix_statement) (p_lifts_to_ring : local_jet_extension_axioms) (reindex_family_via_equiv_structure_transfer_via_reindexing : contractible_trace_balls_covering) (el : group_action_closure_axioms)
    (la : lam_power_invariance_axioms) (cm : commutant_extension_with_group_action) : neighborhood_property := neighborhood_property_from_trivial_hypotheses ⟨cn, cast_to_complex, over_matrix_identity, term_soudpy, it, rk, un, p_lifts_to_ring, reindex_family_via_equiv_structure_transfer_via_reindexing, el⟩ la cm

end almost_complex_lattice_automorphic.galois_descent_framework.local_data_structure_weight_decomposition_proximity
