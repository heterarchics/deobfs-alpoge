import Proofs.lie_algebra_height_control
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.pade_approximation_main
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n : Type} (K : Type) [Field K] [CharZero K]
omit [CharZero K] in
theorem monotone_bounded_integer_lifts_and_rational_submodules {A B : Submodule ℚ (Matrix m n ℚ)} (h : A ≤ B) : extend_scalars_submodule_theta_series_lie_algebra K A ≤ extend_scalars_submodule_theta_series_lie_algebra K B := Submodule.span_mono (Set.image_mono h)
theorem scalar_extend_sup {U A B : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ A ⊔ B) : extend_scalars_submodule_theta_series_lie_algebra K U ≤ extend_scalars_submodule_theta_series_lie_algebra K A ⊔ extend_scalars_submodule_theta_series_lie_algebra K B :=
  scalar_extend_span K (s := A ∪ B) (by rwa [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]) _ fun x hx => hx.elim
    (fun h => Submodule.mem_sup_left (Submodule.subset_span ⟨x, h, rfl⟩))
    fun h => Submodule.mem_sup_right (Submodule.subset_span ⟨x, h, rfl⟩)
omit [CharZero K] in
theorem symm_from_span_membership {L : Submodule ℚ (Matrix n n ℚ)} (h : ∀ S ∈ L, S.IsSymm) : ∀ Y ∈ extend_scalars_submodule_theta_series_lie_algebra K L, Y.IsSymm :=
  scalar_extend_map_linear (LinearMap.eqLocus (transposeLinearEquiv n n K K).toLinearMap LinearMap.id) LinearMap.id
    fun S hS => (h S hS).map _
end
theorem symm_matrix_block_decomposition (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ) : IsNilpotent (submodule_of_sub 0 0 v S) :=
  IsNilpotent.map (r := fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
    (fromBlocks (-(0 : ℚ) • 1) S 0 ((0 : ℚ) • 1))) ⟨3, by
      simp [pow_succ, fromBlocks_multiply, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromRows_mul_fromCols,
        fromBlocks_mul_fromRows]⟩ (reindexAlgEquiv ℚ ℚ (g_inverse_lipschitz g r))
theorem zero_on_trivial_support (l1 : inverse_sq_list) {𝔩 : Lie g} {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (h : ∀ A ∈ 𝔩, cast_to_complex τ * toR A = toR A * cast_to_complex τ) :
    matrix_quadratic_form_bounds.product_height 𝔩 τ = 0 := by
  have : real_span_lie 𝔩 ⊓ mono_order τ = ⊥ := eq_bot_iff.2 fun Y hY => by
    have h1 : cast_to_complex τ * Y = Y * cast_to_complex τ := scalar_extend_map_linear (U := 𝔩.toSubmodule)
      (LinearMap.eqLocus (LinearMap.mulLeft ℝ (cast_to_complex τ)) (LinearMap.mulRight ℝ (cast_to_complex τ))) LinearMap.id h Y hY.1
    have h2 : cast_to_complex τ * Y + Y * cast_to_complex τ = 0 := hY.2
    rw [← h1, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h2
    have h3 := congrArg (cast_to_complex τ * ·) h2
    simpa only [← Matrix.mul_assoc, ((l1 g).1 τ hτ).1, neg_one_mul, mul_zero, neg_eq_zero, Submodule.mem_bot] using h3
  rw [matrix_quadratic_form_bounds.product_height, this, finrank_bot]
def alternating_bilinear_form_siegel_parabolic_covering (g r : ℕ) (R : Type) [Field R] : LinearMap.BilinForm R (is_product_function g r R) :=
  LinearMap.mk₂ R (fun x y => (xᵀ * (J (Fin g) R * y)).trace) (fun _ _ _ => by simp [Matrix.add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add]) fun _ _ _ => by simp
theorem antisymmetry_of_J_dot_product {R : Type} [Field R] (x y : is_product_function g r R) : alternating_bilinear_form_siegel_parabolic_covering g r R x y = -alternating_bilinear_form_siegel_parabolic_covering g r R y x := by
  simp only [alternating_bilinear_form_siegel_parabolic_covering, LinearMap.mk₂_apply]
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, Matrix.mul_assoc]
theorem trace_bilinear_form_adjoint {R : Type} [Field R] {a : matrix_over g R} (h : anti_commutes_with_J a) (x y : is_product_function g r R) :
    alternating_bilinear_form_siegel_parabolic_covering g r R x (a * y) = -alternating_bilinear_form_siegel_parabolic_covering g r R (a * x) y := by
  simp only [alternating_bilinear_form_siegel_parabolic_covering, LinearMap.mk₂_apply]
  rw [← Matrix.mul_assoc (J _ _), eq_neg_of_add_eq_zero_right h, transpose_mul]
  simp only [Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
theorem is_compl_via_orthogonal (l1 : inverse_sq_list) {B : Submodule ℚ (is_product_function g r ℚ)} {τ : triplet_structure g} (hτ : τ ∈ symm_implies g)
    (h : ∀ b ∈ B, cast_to_complex τ * map_to_real_x b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B) : IsCompl B ((alternating_bilinear_form_siegel_parabolic_covering g r ℚ).orthogonal B) := by
  refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y h => by rw [antisymmetry_of_J_dot_product, h, neg_zero]).2
    (Submodule.disjoint_def.2 fun x hx hx' => ?_)
  have h1 : alternating_bilinear_form_siegel_parabolic_covering g r ℝ (map_to_real_x x) (cast_to_complex τ * map_to_real_x x) = 0 := scalar_extend_map_linear ⊥ (alternating_bilinear_form_siegel_parabolic_covering g r ℝ (map_to_real_x x)) (fun y hy => by
    have h2 : alternating_bilinear_form_siegel_parabolic_covering g r ℚ x y = 0 := by rw [antisymmetry_of_J_dot_product, show alternating_bilinear_form_siegel_parabolic_covering g r ℚ y x = 0 from hx' y hy, neg_zero]
    have h3 := (AddMonoidHom.map_trace (Rat.castHom ℝ) (xᵀ * (J (Fin g) ℚ * y))).symm.trans
      ((congrArg (Rat.castHom ℝ) h2).trans (map_zero _))
    rw [Matrix.map_mul, Matrix.map_mul, ← integral_span_base_change ℚ, show (conditional_vector_map ℚ (J (Fin g) ℤ)).map (Rat.castHom ℝ) = _ from determinant_rat_cast_compat ℝ _,
      integral_span_base_change] at h3
    exact h3) _ (h x hx)
  have hp := ((l1 g).1 τ hτ).2.2.1
  have h2 : ∑ j, ((map_to_real_x x)ᵀ * (neg_j_times_tau τ * map_to_real_x x)) j j = 0 := by
    show ((map_to_real_x x)ᵀ * (neg_j_times_tau τ * map_to_real_x x)).trace = 0
    rw [neg_j_times_tau, Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc, neg_eq_zero]
    exact h1
  ext i j
  by_contra kernel_nonzero
  exact (hp.dotProduct_mulVec_pos (x := (map_to_real_x x)ᵀ j) fun e => kernel_nonzero (Rat.cast_eq_zero.1 (congrFun e i))).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg ((map_to_real_x x)ᵀ j)).1 h2 j
      (Finset.mem_univ j))

theorem lie_subalgebra_extension_exists (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (t0 : spec_condition_a) (m1 : seminorm_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (stabilizer_axioms : stabilizer_classification_axioms) (pair_descent : orbit_topology_axioms) {𝔮 𝔟 : Lie (g + r)}
    {𝔲 : Sub r} {T : triplet_structure (g + r)} (hA : good_sequence_properties 𝔮 T) (hw : central_element g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer) (h3 : pair_well_formed g 𝔲 ≤ 𝔟) :
    ∃ h_lie_subalgebra theta_series_sub, 𝔲 ≤ theta_series_sub ∧ lie_algebra_extension_property 𝔮 𝔟 h_lie_subalgebra theta_series_sub ∧ ((∀ x ∈ poly_q_is 𝔮, ∀ y ∈ poly_q_is 𝔮, make_tuple x y ∈ 𝔲) → theta_series_sub = 𝔲) := by
  have of_symm_c := hA.2.1
  have pb : ∀ A ∈ 𝔟, is_block_upper_triangular A := fun A h => of_symm_c A (h1 h)
  obtain ⟨diagonal_torus_element_root_group_frobenius, -, eq, -⟩ := (stabilizer_axioms g r T hA.1).2.2.1 𝔮 of_symm_c (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, good_sequence_properties 𝔮 T → compatible_tau_lie 𝔟 T := fun T h =>
    (((transfer_integral_closure g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((transfer_integral_closure g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, good_sequence_properties 𝔮 T → (matrix_quadratic_form_bounds.compatible_tau_lie (zeta_eval_pair 𝔟) (delta_i T) ∧ ∀ b ∈ poly_q_is 𝔟, cast_to_complex (delta_i T) * map_to_real_x b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (poly_q_is 𝔟)) ∧ _ := fun T h =>
    have a := (stabilizer_axioms g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((stabilizer_axioms g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := is_compl_via_orthogonal l1 hA.1.2 (gb T hA).1.2
  have weight_le_of_val_zero_le : zeta_eval_pair 𝔟 ≤ zeta_eval_pair 𝔮 := fun _ h => (diagonal_component_membership m1 of_symm_c).2 (h1 ((diagonal_component_membership m1 pb).1 h))
  have r_le_f_r : poly_q_is 𝔟 ≤ poly_q_is 𝔮 := fun _ h => (vector_component_membership m1).2 (h1 ((vector_component_membership m1).1 h))
  have phi_le_psi_of_neg_shift : p_ne_two_jet_integral_uniqueness 𝔟 ≤ p_ne_two_jet_integral_uniqueness 𝔮 := fun _ h => (symmetric_component_membership m1).2 (h1 ((symmetric_component_membership m1).1 h))
  have h_ideal_le : 𝔲 ≤ p_ne_two_jet_integral_uniqueness 𝔟 := fun S h => (symmetric_component_membership m1).2 (h3 (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩))
  obtain ⟨L, L1, L2, pade_approximation_main, analytic_coordinate_subalgebra, gram_matrix_determinant⟩ : ∃ L : Sub r, 𝔲 ≤ L ∧ L ≤ p_ne_two_jet_integral_uniqueness 𝔮 ∧ p_ne_two_jet_integral_uniqueness 𝔮 ≤ L ⊔ p_ne_two_jet_integral_uniqueness 𝔟 ∧ (∀ x ∈ poly_q_is 𝔮, ∀ y ∈ poly_q_is 𝔮, make_tuple x y ∈ L) ∧
      ((∀ x ∈ poly_q_is 𝔮, ∀ y ∈ poly_q_is 𝔮, make_tuple x y ∈ 𝔲) → L ⊓ p_ne_two_jet_integral_uniqueness 𝔟 = 𝔲) := by
    by_cases hP : ∀ x ∈ poly_q_is 𝔮, ∀ y ∈ poly_q_is 𝔮, make_tuple x y ∈ 𝔲
    · obtain ⟨L, a1, a2⟩ := IsModularLattice.exists_inf_eq_and_sup_eq h_ideal_le phi_le_psi_of_neg_shift
      have a3 : 𝔲 ≤ L := a1.ge.trans inf_le_right
      exact ⟨L, a3, le_sup_right.trans a2.le, a2.ge.trans (sup_comm _ _).le, fun x hx y hy => a3 (hP x hx y hy),
        fun _ => (inf_comm _ _).trans a1⟩
    · exact ⟨_, h_ideal_le.trans phi_le_psi_of_neg_shift, le_rfl, le_sup_left, diagonal_torus_element_root_group_frobenius.2.2.2, fun h => absurd h hP⟩
  obtain ⟨t, -, ht⟩ := t0 g (zeta_eval_pair 𝔟)
  obtain ⟨𝔷, integer_matrix_one, total_scale⟩ := (choice_cp_log_q_bound g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at integer_matrix_one total_scale
  have tr : principal_element_conditions (zeta_eval_pair 𝔮 ⊓ 𝔷) (poly_q_is 𝔮 ⊓ (alternating_bilinear_form_siegel_parabolic_covering g r ℚ).orthogonal (poly_q_is 𝔟)) L := ⟨fun a h => diagonal_torus_element_root_group_frobenius.1 a h.1, fun S h => diagonal_torus_element_root_group_frobenius.2.1 S (L2 h),
    fun a ha v boolean_component_weight => ⟨diagonal_torus_element_root_group_frobenius.2.2.1 a ha.1 v boolean_component_weight.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((diagonal_component_membership m1 of_symm_c).1 ha.1)) _ ((vector_component_membership m1).1 hx)
      rw [bracket_formula _ _ _ _ _ _ m1 (diagonal_torus_element_root_group_frobenius.1 a ha.1) zero_is_central] at h4
      have h5 := (adjusted_value m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (trace_bilinear_form_adjoint (diagonal_torus_element_root_group_frobenius.1 a ha.1) x v).trans (neg_eq_zero.2 (boolean_component_weight.2 _ h5))⟩, fun x hx y hy => analytic_coordinate_subalgebra x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (zeta_eval_pair 𝔮 ⊓ 𝔷) (poly_q_is 𝔮 ⊓ (alternating_bilinear_form_siegel_parabolic_covering g r ℚ).orthogonal (poly_q_is 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, boolean_component_weight, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ diagonal_torus_element_root_group_frobenius).1 A).2 ⟨c, hc, a, ha.1, v, boolean_component_weight.1, S, L2 hS, e⟩)
  have hw' := element_in_normalizer_bounded_integer_lifts_and_rational_submodules m1 tr true
  have block_sign_matrix := fun T h => ((stabilizer_axioms g r T h).2.1 _ _ _ tr).1.2
  clear hm
  generalize mk true (zeta_eval_pair 𝔮 ⊓ 𝔷) (poly_q_is 𝔮 ⊓ (alternating_bilinear_form_siegel_parabolic_covering g r ℚ).orthogonal (poly_q_is 𝔟)) L = h_lie_subalgebra at *
  refine ⟨h_lie_subalgebra, L ⊓ p_ne_two_jet_integral_uniqueness 𝔟, le_inf L1 h_ideal_le, ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩, gram_matrix_determinant⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(symmetric_component_membership m1).1 (e2.ge hS.1), (symmetric_component_membership m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((stabilizer_axioms g r T h.1).2.1 _ _ _ diagonal_torus_element_root_group_frobenius).1.1 (eq ▸ h :)
  obtain ⟨τ', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (scalar_extend_sup ℝ (A := poly_q_is 𝔟) (B := poly_q_is 𝔮 ⊓ (alternating_bilinear_form_siegel_parabolic_covering g r ℚ).orthogonal (poly_q_is 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ r_le_f_r, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, twisted_eval_hom⟩ := Submodule.mem_sup.1 (scalar_extend_sup ℂ pade_approximation_main a2)
  obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 τ' bound_iterated.1 v' s' (symm_from_span_membership ℂ tr.2.1 _ hs')
  have d1 : good_sequence_properties h_lie_subalgebra (scaled_y0 τ' v' s') := block_sign_matrix _ c1 (by
    rw [c2, abs_le_one_cases, main_result_step_three]
    refine ⟨⟨bound_iterated.1, tr.1, ?_⟩, hv', hs'⟩
    have := (choice_cp_log_q_bound g).1 {zeta_eval_pair 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (cast_to_complex τ') (cast_to_complex (delta_i T)) ▸ (real_span_lie (zeta_eval_pair 𝔮)).add_mem (monotone_bounded_integer_lifts_and_rational_submodules ℝ (A := (zeta_eval_pair 𝔟).toSubmodule) weight_le_of_val_zero_le bound_iterated.2)
      a0.2.2, (total_scale _).2 k_leq_R_bound⟩)
  have d2 : scaled_y0 τ' v' s' ∈ shifted_set 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ bound_iterated, ?_, ?_⟩
    · rw [abs_le_one_cases, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [main_result_step_three, ← twisted_eval_hom, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((pair_descent g r _ _ (((transfer_integral_closure g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((pair_descent g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have D4_vec_mul_injective := (((stabilizer_axioms g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(h_lie_subalgebra.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : poly_q_is (h_lie_subalgebra ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v boolean_component_weight => cp.disjoint.le_bot
    ⟨(vector_component_membership m1).2 ((vector_component_membership m1).1 boolean_component_weight).2, (e1.le ((vector_component_membership m1).2 ((vector_component_membership m1).1 boolean_component_weight).1)).2⟩
  have f2 : p_ne_two_jet_integral_uniqueness (h_lie_subalgebra ⊓ 𝔟) = L ⊓ p_ne_two_jet_integral_uniqueness 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, symmetric_component_membership m1, symmetric_component_membership m1, symmetric_component_membership m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, zero_on_trivial_support l1 bound_iterated.1 fun A hA => by
    have := (diagonal_component_membership m1 d3.2.1).1 hA
    exact card_le_two_pow_T A ((diagonal_component_membership m1 pb).2 this.2) ((integer_matrix_one A).1 (e0.le ((diagonal_component_membership m1 d1.2.1).2 this.1)).2)] at D4_vec_mul_injective
  exact ⟨_, d2, d1, by omega⟩

theorem fiber_set_bounded_dependence_structure (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (t0 : spec_condition_a) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra)
    (stabilizer_axioms : stabilizer_classification_axioms) (pair_descent : orbit_topology_axioms) : SL := by
  intro g r 𝔮 𝔟 𝔲 T hA h1 h2 h3
  obtain ⟨⟨v₀, s₀, hs, hw⟩, -⟩ := stabilizer_axioms g r T hA.1
  have of_symm_c := block_matrix_property double_poly_map (one_mem _) v₀ hs
  have hu := positive_definite_implies_invertible_det of_symm_c
  obtain ⟨pq', wronskian_growth_bound, -, reduction_coordinate_height_dichotomy⟩ := galois_analytic_div g r _ of_symm_c
  obtain ⟨h_subgroup_bound, int_to_rat_coe⟩ := lie_correspondence_total hu 𝔮
  obtain ⟨ideal_sheaf_data, tuple_x⟩ := lie_correspondence_total hu 𝔟
  have A1 := ((reduction_coordinate_height_dichotomy _ _ int_to_rat_coe).2.2 T hA.1).2.1 hA
  obtain ⟨h_poly_map, theta_series_sub, matrix_right_inverse, ⟨⟨-, -, matrix_left_inverse, unit_shift_lemma⟩, pair_four_eq_neg_2⟩, K_difference_in_span⟩ := lie_subalgebra_extension_exists l1 choice_cp_log_q_bound t0 m1 ad_J_is_idempotent_cubed transfer_integral_closure stabilizer_axioms pair_descent A1
    (((transfer_integral_closure g r).2.2 _ A1.1).2.1 _ A1.2.2 hw) ((lie_correspondence_preserves_order hu tuple_x int_to_rat_coe).1 h1) ((lie_correspondence_preserves_order hu int_to_rat_coe (normalizer_interaction hu tuple_x)).1 h2)
    ((lie_correspondence_preserves_order hu (wronskian_growth_bound 𝔲) tuple_x).1 h3)
  obtain ⟨𝔨, matrix_map_K_to_C⟩ := exists_equivariant_conjugate hu h_poly_map
  have ci : compatible_data (six_zero_instance 1 v₀ s₀) (𝔨 ⊓ 𝔟) (h_poly_map ⊓ ideal_sheaf_data) := fun A => and_congr (matrix_map_K_to_C A) (tuple_x A)
  refine ⟨𝔨, theta_series_sub, matrix_right_inverse, ⟨⟨h1, h2, (lie_correspondence_preserves_order hu matrix_map_K_to_C int_to_rat_coe).2 matrix_left_inverse, (lie_correspondence_preserves_order hu (wronskian_growth_bound theta_series_sub) ci).2 unit_shift_lemma⟩, fun T h => ?_⟩,
    fun hP => K_difference_in_span fun x hx y hy => ?_⟩
  · obtain ⟨X, a1, a2, a3⟩ := pair_four_eq_neg_2 _ (((reduction_coordinate_height_dichotomy _ _ int_to_rat_coe).2.2 T h.1).2.1 h)
    rw [← ((reduction_coordinate_height_dichotomy _ _ tuple_x).2.2 T h.1).2.2.1] at a1
    obtain ⟨T', a1, rfl⟩ := a1
    have a_le_t_minus_invR_times_J_with_Q := (((galois_analytic_div g r _ pq').2.2.2 _ _ (divisibility_symmetry hu matrix_map_K_to_C)).2.2 _ a2.1).2.1 a2
    have ackermann_bound_by_A := mobius_transform_inv_is_identity choice_q_H_pi_bound galois_division_valuation galois_analytic_div pq' a1.1
    rw [nonsing_inv_nonsing_inv _ hu] at ackermann_bound_by_A
    exact ⟨T', a1, ackermann_bound_by_A ▸ a_le_t_minus_invR_times_J_with_Q, ((reduction_coordinate_height_dichotomy _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩
  · have sign_form : ∀ x ∈ poly_q_is h_subgroup_bound, ∃ S, submodule_of_sub 0 0 x S ∈ 𝔮 := fun x hx => by
      obtain ⟨v', S', bound_iterated, -, k_leq_R_bound⟩ := conjugate_sandwich_eq_id m1 double_poly_map (one_mem _) v₀ hs hA.2.1 int_to_rat_coe ((vector_component_membership m1).1 hx)
      rw [(k_leq_R_bound rfl rfl).1, Matrix.mul_zero, Matrix.zero_mul, inv_one, Matrix.one_mul] at bound_iterated
      exact ⟨S', bound_iterated⟩
    obtain ⟨S, hS⟩ := sign_form x hx
    obtain ⟨S', hS'⟩ := sign_form y hy
    obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, e⟩ := ((m1 g r).2.2.1 𝔲 _).1 (hP _ hS _ hS' (symm_matrix_block_decomposition _ _) (symm_matrix_block_decomposition _ _)
      ((m1 g r).1 ℚ 0 0 0 0 0 x x S S).2.2.1 ((m1 g r).1 ℚ 0 0 0 0 0 y y S' S').2.2.1)
    have := ((tuple_eq_iff _ _ _ _ _ _ _ _ m1).1 ((bracket_formula 0 0 x y S S' m1 zero_is_central zero_is_central).symm.trans e)).2.2.2
    simp only [mul_zero, zero_smul, add_zero, sub_zero] at this
    exact this ▸ one_point_weighted_sum_probabilistic_independence_bounds

end theta_series_lie_algebra.pade_approximation_main
