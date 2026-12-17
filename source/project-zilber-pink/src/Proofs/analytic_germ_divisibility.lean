import Proofs.determinant_eval_invariance
import Proofs.congruence_subgroup_action
import Proofs.lie_algebra_ad_stability
import Proofs.lie_algebra_complexification

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.Q
open Matrix Complex almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open almost_complex_lattice_automorphic.L (lie_algebra_property_instance lie_instance field_property_instance)
open almost_complex_lattice_automorphic.transfer_structure_congruence (taylor_determinant spectral_sl2_analytic)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def)
open almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form (fromBlocks_2)
variable {D : data_bundle_almost_complex_lattice_automorphic} {α β : sq_matrix D.n ℚ}

theorem det_unit_of (h : D.matroid_isomorphism D α) : IsUnit α.det := Ne.isUnit fun z =>
  (submonoid_element_is_nonsingular h).1.1.ne_zero (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem equiv_bounded_iff (u : IsUnit α.det) (h : L.parabolic_automorphism_structure D.L α) (m : ∀ y ∈ D.X, map_submodule_by_linear D α y ∈ D.X) : D.matroid_isomorphism D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem inverse_cancels (h : D.matroid_isomorphism D α) (y : vec_2 D.n ℝ) : map_submodule_by_linear D α⁻¹ (map_submodule_by_linear D α y) = y := by
  rw [← transitivity_of, nonsing_inv_mul _ (det_unit_of h)]
  exact (congrArg (· *ᵥ y) L.coe_matrix_one).trans (one_mulVec y)
theorem unit_mul_closed (h : D.matroid_isomorphism D α) (h' : D.matroid_isomorphism D β) : D.matroid_isomorphism D (α * β) :=
  equiv_bounded_iff (by rw [det_mul]; exact (det_unit_of h).mul (det_unit_of h')) (L.parabolic_automorphism_structure.mul h.2.2.1 h'.2.2.1) fun y m => by
    rw [transitivity_of]; exact eval_preserves_domain h (eval_preserves_domain h' m)
theorem inv_unit_closed (h : D.matroid_isomorphism D α) : D.matroid_isomorphism D α⁻¹ :=
  equiv_bounded_iff (isUnit_nonsing_inv_det _ (det_unit_of h)) (L.parabolic_automorphism_structure.action_preserves_membership h.2.2.1 (mul_nonsing_inv _ (det_unit_of h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (L.equiv_implies_bijective_and_image_containment h).2 m
    exact Set.mem_of_eq_of_mem (inverse_cancels h z) a
theorem group_action_fixes_vector (C : D.galois_descent_data_approximation_admissibility) {δ : gl_int D.n} (d : δ ∈ D.tag_of 3) {a : vec_2 D.n ℚ} (h : ∀ x ∈ D.X, spectral_sl2_analytic D x a) : int_vec_to_rat δ *ᵥ a = a := by
  obtain ⟨n, A, -, n0, e, -⟩ := transfer_structure_congruence.exists_common_denominator_for_two_vectors a a
  have k : δ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (((C.wf _ _ _ _ ((transfer_structure_congruence.transfer_from_class C).one' zero_mem_V d)).2.2.2.2 (((δ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x m => by
      rw [e, show int_to_rat_coe ((n : ℚ) • a) = (n : ℝ) • int_to_rat_coe a from funext fun i => by simp [int_to_rat_coe], mulVec_smul, h x m, smul_zero]) i)
    (Nat.lt_succ_self _))
  have := transfer_structure_congruence.embedding_mul_vec δ.1 A
  rw [k, e, mulVec_smul] at this
  exact ((transfer_structure_congruence.lift_factorization_existence n0).1 this).symm
theorem det_row_determines_row {n : ℕ} {J : sq_matrix n ℂ} (h : J.det ≠ 0) {u v : Fin n → ℂ}
    (e : ∀ p, (J.updateRow p u).det = (J.updateRow p v).det) : u = v := by
  have k := mulVec_cramer Jᵀ u
  rw [show cramer Jᵀ u = cramer Jᵀ v from funext fun p => by rw [cramer_transpose_apply, cramer_transpose_apply, e],
    mulVec_cramer, det_transpose] at k
  exact (smul_right_injective _ h k).symm

theorem minpoly_separable_from_posdef_intertwining (cn : image_density_property) (wn : transfer_structure_congruence.nonvanishing_jacobian_condition) (sp : transfer_structure_congruence.step_2_commutator_property) : uniqueness_via_bilinear_form := by
  intro D C c k w q α β ⟨⟨a, _⟩, _, a'⟩ ⟨⟨b, _⟩, _, b'⟩ x m e
  have B := (C.base 3 three_pos dvd_rfl).1
  have W := wn D 3 _ _ _ three_pos dvd_rfl B c
  have ho : ∀ i, D.smooth_decay_condition (coefficient_true_branch C i) := fun i => (B.jet_implies i).1
  obtain ⟨I, hI⟩ := (W x m).2
  have up : ∀ p f, taylor_determinant c (Function.update (coefficient_true_branch C ∘ I) p f) x =
      ((of fun i => cons_vector_def c (coefficient_true_branch C (I i)) x).updateRow p (cons_vector_def c f x)).det := fun p f =>
    congrArg det (funext fun i => Function.apply_update (fun _ f => cons_vector_def c f x) (coefficient_true_branch C ∘ I) p f i)
  have delta_x_expansion_sum : ∀ i, cons_vector_def c (transcendence_flatness_framework.e_is_idempotent α k (coefficient_true_branch C i)) x = cons_vector_def c (transcendence_flatness_framework.e_is_idempotent β k (coefficient_true_branch C i)) x := fun i => det_row_determines_row hI fun p =>
    (up p _).symm.trans ((mul_right_cancel₀ (pow_ne_zero _ hI) (e (I, p, i))).trans (up p _))
  obtain ⟨δ, d, hδ⟩ := (B.sep _ (eval_preserves_domain a m) _ (eval_preserves_domain b m)).1 ⟨D.twisted_determinant (le_pow_base_bound β) x ^ k / D.twisted_determinant (le_pow_base_bound α) x ^ k,
    div_ne_zero (pow_ne_zero _ (eval_nonvanishing cn b m)) (pow_ne_zero _ (eval_nonvanishing cn a m)), funext fun i =>
      ((eq_div_iff (pow_ne_zero _ (eval_nonvanishing cn b m))).1 (congrFun (delta_x_expansion_sum i) 0)).symm.trans (by
        change C.θ 3 (map_submodule_by_linear D α x) i / _ * _ = _ / _ * C.θ 3 (map_submodule_by_linear D α x) i
        ring)⟩
  have h_map_submodule_eq : ∀ y, map_submodule_by_linear D (int_vec_to_rat δ) y = multiplicative_action_instance δ y := congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding δ)
  obtain ⟨s, S, hs, sum_x_coords⟩ : ∃ s, D.matroid_isomorphism D s ∧ β * s = int_vec_to_rat δ * α ∧ map_submodule_by_linear D s x = x :=
    ⟨_, unit_mul_closed (inv_unit_closed b) (unit_mul_closed ((field_property_instance D 3).2 δ (((field_property_instance D 3).1 δ).1 d).1) a),
      mul_nonsing_inv_cancel_left _ _ (det_unit_of b), by rw [transitivity_of, transitivity_of, h_map_submodule_eq, ← hδ, inverse_cancels b]⟩
  refine ⟨δ, d, (mul_one β).symm.trans ((congrArg (β * ·) ?_).trans hs)⟩
  obtain ⟨T, -, t1, t2⟩ := existence_of_transform_matrix_diagonalization_polynomial_relations c lie_algebra_property_instance lie_instance (submonoid_element_is_nonsingular S) m
  obtain ⟨r, t2⟩ := t2 _ (reciprocal_power_integrability_on_matrix_domain cn S k)
  rw [show map_to_real_x s *ᵥ x = x from sum_x_coords] at t1 t2
  have delta_eq_difference : ∀ i, cons_vector_def c (transcendence_flatness_framework.e_is_idempotent β k (coefficient_true_branch C i)) x = cons_vector_def c (transcendence_flatness_framework.e_is_idempotent β k (coefficient_true_branch C i)) x ᵥ* fromBlocks_2 _ r _ := fun i =>
    (delta_x_expansion_sum i).symm.trans ((function_agreement_preserves_evaluation c (fun y n => by
      have e1 := eval_product_decomposition cn (α := int_vec_to_rat δ) (k := k) (f := coefficient_true_branch C i) a n
      rw [← hs, eval_product_decomposition cn S n, eval_equiv_construction] at e1
      refine Eq.trans ?_ (e1.symm.trans ((div_eq_mul_one_div _ _).trans (mul_comm _ _)))
      exact congrArg (· / _) (twist_trivial_on_invariant cn (componentwise_preserves_property w i) d (eval_preserves_domain a n)).symm) m).trans (t2 _ (division_preserves_membership
        (action_preserves_function_space c lie_algebra_property_instance lie_instance (submonoid_element_is_nonsingular b) (B.jet_implies i)).1 (evaluation_map_well_defined cn _).1 (fun y n => eval_nonvanishing cn b n) k)))
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (W _ (eval_preserves_domain b m)).2
  have n0 : (of fun i => cons_vector_def c (transcendence_flatness_framework.e_is_idempotent β k (coefficient_true_branch C (J i))) x).det ≠ 0 :=
    (composition_evaluation_identity c lie_algebra_property_instance lie_instance cn b m fun i => ho (J i)).trans_ne (div_ne_zero left_kernel_of_one_minus_eps (pow_ne_zero _ (eval_nonvanishing cn b m)))
  have o := ((isUnit_iff_isUnit_det _).2 n0.isUnit).mul_left_cancel ((mul_one _).trans (funext fun i => delta_eq_difference (J i) :
    (of fun i => cons_vector_def c (transcendence_flatness_framework.e_is_idempotent β k (coefficient_true_branch C (J i))) x) = (of fun i => cons_vector_def c (transcendence_flatness_framework.e_is_idempotent β k (coefficient_true_branch C (J i))) x) * fromBlocks_2 _ r _))
  generalize 1 / D.twisted_determinant (le_pow_base_bound s) x ^ k = z at o
  obtain rfl : 1 = z := (one_apply_eq _).symm.trans (congrFun₂ o 0 0)
  obtain rfl : 1 = T := Matrix.ext fun i j => by simpa [fromBlocks_2, one_apply] using congrFun₂ o i.succ j.succ
  obtain ⟨G, -, g2⟩ := apply_group_element_at_index c lie_algebra_property_instance lie_instance m
  have p1 : D.pm x = (map_to_real_x s).map ofReal * D.pm x := by
    rw [Matrix.mul_one] at t1
    exact g2.symm.trans ((congrArg (· * G) t1).trans (by rw [Matrix.mul_assoc, g2]))
  have p2 : map_to_real_x s * ad D.L ℝ x = ad D.L ℝ x := Matrix.ext fun i j => by
    have map_ofReal_formula : ∀ A B : sq_matrix D.n ℝ, A.map ofReal * B.map ofReal = (A * B).map ofReal := fun A B =>
      (Matrix.map_mul (f := ofRealHom)).symm
    rw [data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real, L.ad_complex_lifts_real, pow_two, mul_smul_comm, mul_sub, mul_smul_comm, map_ofReal_formula, map_ofReal_formula, map_ofReal_formula] at p1
    have := congrArg im (congrFun₂ (smul_right_injective _ (inv_ne_zero two_ne_zero) p1) i j)
    generalize map_to_real_x s * (ad D.L ℝ x * ad D.L ℝ x) = A₁, ad D.L ℝ x * ad D.L ℝ x = A₂, map_to_real_x s * ad D.L ℝ x = A₃ at this
    simpa using this.symm
  obtain ⟨⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩, -⟩ := sp D
  have le : U ⊔ D.exists_commute U ≤ LinearMap.eqLocus s.mulVecLin .id := sup_le ((triple_product_of_t_minus_one_is_zero x m).1.2 _
    (fun v (h : s *ᵥ v = v) v' (h' : s *ᵥ v' = v') => show s *ᵥ _ = _ from (L.parabolic_automorphism_structure.commutator_x S.2.2.1 v v').trans (by rw [h, h']; rfl))
    fun y ⟨_, v, h⟩ => L.toR_mem_span_toR.2 fun φ => (L.qlinear_map_matrix_vecMul_commute φ s y).symm.trans (congrArg (φ ∘ ·) (by
      rw [← h]; exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) p2)))) fun v h =>
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (det_unit_of b)) (show β *ᵥ s *ᵥ v = β *ᵥ v by
      rw [mulVec_mulVec, hs, ← mulVec_mulVec, a' v ((double_submodule_via_product v).1 h), b' v ((double_submodule_via_product v).1 h), group_action_fixes_vector C d ((double_submodule_via_product v).1 h)])
  rw [u1.sup_eq_top] at le
  exact ext_iff_mulVec.2 fun v => (one_mulVec v).trans (le Submodule.mem_top).symm

end almost_complex_lattice_automorphic.transcendence_flatness_framework.Q
