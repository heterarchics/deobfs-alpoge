import Proofs.orbit_decomposition_hypotheses
import Proofs.galois_scalar_factorization
import Proofs.bounded_fiber_membership
import Proofs.bounded_predicate_tower
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open Matrix Complex automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers Filter Topology Metric
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct separating_model_data multiplicative_submultiplicative anti_commutes_with_J symm_implies cast_to_complex omega_is_good toR toC extract_row_from_torus den differentiable_on_matrix_subset rational_theta_series coefficient_true_branch lift_matrix_invariance valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.poly_q (gamma_existence_2 equiv_mod_iff_map_eq rel_dvd_of_dvd unit_mul_inv)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
variable {g : ℕ}
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {b : Fin D.n → matrix_over g ℤ} {π : triplet_structure g → vec_2 D.n ℝ} (h : main_structure_graded_algebra_evaluation_complex D b π)
include h
theorem main_structure_graded_algebra_evaluation_complex.bounded_degree_section_existence : ∃ (F : triplet_structure g → period_domain_seminorm_axiom_bundle D.L D.y₀) (p q : ℕ), 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧ (∀ i j, ∃ (φ : matrix_over g ℂ →ₗ[ℂ] ℂ) (s : triplet_structure g), ∀ τ,
    F τ i j = φ (twist_map τ s)) ∧ ∀ τ ∈ symm_implies g, matrix_factorization_of_submodule D.L D.y₀ (π τ) (F τ) ∧ ∀ (β : multiplicative_submultiplicative g) (γ : gl_int D.n), structure_equiv_lift b β.1 γ.1 →
      ∃ u : Matrix _ _ ℂ, integer_cast_bound_at_level D γ * of (F τ) = of (F (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 τ)) * u ∧ u.det ^ p = (den β.1 τ).det ^ q := by
  obtain ⟨S, s, product_distribution_via_fin⟩ := h.sym
  let B := Module.finBasisOfFinrankEq ℂ S product_distribution_via_fin
  obtain ⟨l, hl⟩ := (threshold_count ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.coord_injective)
  let cg : triplet_structure g →* Module.End ℂ S := ⟨⟨fun a => (LinearMap.mulLeftRight ℂ (a, aᵀ)).restrict fun x u => (s _).2 (by
      rw [LinearMap.mulLeftRight_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose, ((s x).1 u).eq, mul_assoc]),
    LinearMap.ext fun x => Subtype.ext (show 1 * x.1 * 1ᵀ = x.1 by rw [transpose_one, one_mul, mul_one])⟩,
    fun a a' => LinearMap.ext fun x => Subtype.ext (show a * a' * x.1 * (a * a')ᵀ = a * (a' * x.1 * a'ᵀ) * aᵀ by
      simp only [transpose_mul, mul_assoc])⟩
  obtain ⟨p, q, p0, q0, of_symm_c⟩ : ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ a : triplet_structure g, a.det ≠ 0 → LinearMap.det (cg a) ^ p = a.det ^ q := by
    cases g with
    | zero => exact ⟨1, 1, one_pos, ⟨one_pos, le_rfl⟩, fun a _ => by rw [Subsingleton.elim a 1, map_one, map_one, det_one]⟩
    | succ m =>
      have : Nontrivial S := ⟨⟨1, (s _).2 isSymm_one⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩
      have rk : Module.finrank ℂ S ≤ (m + 1) * (m + 1) := S.finrank_le.trans_eq (by rw [Module.finrank_matrix]; simp)
      refine ⟨m + 1, 2 * Module.finrank ℂ S, m.succ_pos, ⟨mul_pos two_pos Module.finrank_pos, by omega⟩,
        det_power_from_ring_hom (LinearMap.det.comp cg) fun c => ?_⟩
      rw [MonoidHom.comp_apply, show cg (c • 1) = c ^ 2 • 1 from LinearMap.ext fun x => Subtype.ext
        (show c • 1 * x.1 * (c • 1)ᵀ = c ^ 2 • x.1 by
          rw [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]),
        LinearMap.det_smul, map_one, mul_one, pow_mul]
  have k : ∀ τ x, threshold_count ℂ b ((of fun i j => l (twist_map τ (B j)) i) *ᵥ x) = twist_map τ (B.equivFun.symm x) := fun τ x => by
    obtain ⟨z, e⟩ := h.coord_surjective_onto_special (twist_map_preserves_symmetry τ ((s _).1 (B.equivFun.symm x).2))
    rw [← e, ← show l (threshold_count ℂ b z) = z from LinearMap.congr_fun hl z, e, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum,
      map_sum]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct, Finset.sum_apply, mul_comm])
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ {A A' : Matrix (Fin D.n) (Fin (good_dim D.L D.y₀)) ℂ}, (∀ x, threshold_count ℂ b (A *ᵥ x) = threshold_count ℂ b (A' *ᵥ x)) → A = A' := fun e =>
    Matrix.ext fun i j => by simpa using congrFun (h.coord_injective (e (Pi.single j 1))) i
  refine ⟨fun τ i j => l (twist_map τ (B j)) i, p, q, p0, q0, fun i j => ⟨LinearMap.proj i ∘ₗ l, B j, fun _ => rfl⟩, fun τ t =>
    ⟨⟨h.bij.1 t, max_bound_bounded_arithmetic_instances_3_2 fun x => smul_right_injective _ (two_ne_zero (α := ℂ)) ?_, ?_⟩, fun β γ a =>
      ⟨LinearMap.toMatrix B B (cg (den β.1 τ)), max_bound_bounded_arithmetic_instances_3_2 fun x => lift_factorization_existence (w := β.1.map (Int.castRingHom ℂ)) (w' := β⁻¹.1.map (Int.castRingHom ℂ))
        (by rw [← Matrix.map_mul, matrix_quadratic_form_bounds.poly_q.unit_mul_inv]; exact map_one (Int.castRingHom ℂ).mapMatrix) ?_,
        by rw [LinearMap.det_toMatrix, of_symm_c _ (((matrix_quadratic_form_bounds.helper_lemma g).2.1 β).2 τ t).1]⟩⟩⟩
  · have e : toC (matrix_quadratic_form_bounds.cast_to_complex τ) = (2 : ℂ) • threshold_count ℂ b fun i => π τ i := by
      rw [h.cast_to_complex τ t, ← map_smul, ← map_smul]
      exact (coord_map_ring_hom ofRealHom _).trans (congrArg _ (funext fun i => by simp))
    change (2 : ℂ) • _ = (2 : ℂ) • _
    rw [← mulVec_mulVec, automorphic_forms_lie_algebra.gram_matrix_invariance.ad_map_ofReal_compat, h.commutator_x, smul_mulVec, map_smul, k, ← twist_map_commutator_relation t, e, smul_sub, smul_mul_assoc, mul_smul_comm]
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (Module.finrank_fin_fun ℂ)
    exact B.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (twist_map_injective τ _ ((k τ x).symm.trans ((congrArg _ e).trans (map_zero _)))))
  · obtain ⟨z, rfl⟩ := B.equivFun.surjective x
    refine Eq.trans ?_ (congrArg (fun y => threshold_count ℂ b y * _) (mulVec_mulVec _ _ _))
    rw [← mulVec_mulVec, k, show LinearMap.toMatrix B B (cg (den β.1 τ)) *ᵥ B.equivFun z =
      B.equivFun (cg (den β.1 τ) z) from LinearMap.toMatrix_mulVec_repr B B _ z, LinearEquiv.symm_apply_apply]
    refine (a.map (Int.castRingHom ℂ) _).symm.trans ?_
    rw [k, LinearEquiv.symm_apply_apply, twist_map_intertwining β t]
    rfl
variable {t : vec_2 D.n ℝ → triplet_structure g} (ht : ∀ τ ∈ symm_implies g, t (π τ) = τ)
include ht
theorem main_structure_graded_algebra_evaluation_complex.matrix_quadratic_form_transfer (fr : realization_and_frame_condition) (theta_specialization : automorphic_forms_lie_algebra.analytic_torsor_property) : (∀ y, D.is_good_embedding_p_adic_galois_framework y → HasDerivAt (fun s i j => t (y s) i j) 0 0 →
    ∀ i, deriv (fun s => D.co D.y₀ (y s) i) 0 = 0) ∧ ∃ H ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D, ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ τ ∈ symm_implies g, H (π τ) ≠ 0 ∧
      ∀ (β : multiplicative_submultiplicative g) (γ : gl_int D.n), structure_equiv_lift b β.1 γ.1 →
        H (π (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 τ)) ^ p * (den β.1 τ).det ^ q = D.twisted_determinant (integer_cast_bound_at_level D γ) (π τ) ^ p * H (π τ) ^ p := by
  obtain ⟨F, p, q, p0, q0, f1, f2⟩ := h.bounded_degree_section_existence
  obtain ⟨B, T, d, _, -, analytic, ⟨E, e⟩, k⟩ := fr D
  choose φ s f1 using f1
  have k' := fun τ m => (k _ (h.bij.1 m)).2.2.2.2.2 _ (f2 τ m).1
  have d0 : ∀ τ ∈ symm_implies g, d (F τ) ≠ 0 := fun τ m => let ⟨_, a, _, c⟩ := (k' τ m).2; c.trans_ne a
  refine ⟨fun y a z i => ?_, fun y => d (F (t y)), ?_, p, q, p0, q0, fun τ m => ⟨(congrArg (fun x => d (F x)) (ht τ m)).trans_ne (d0 τ m), fun β γ a => ?_⟩⟩
  · have m : ∀ r ∈ ball (0 : ℂ) 1, t (y r) ∈ symm_implies g ∧ D.co D.y₀ (y r) = T (F (t (y r))) := fun r u => by
      obtain ⟨τ, m, c⟩ := h.bij.2.2 (a.2.1 r u)
      rw [← c, ht τ m]
      exact ⟨m, (k' τ m).1.symm⟩
    have vec_val_fin_to_nat_valued : Differentiable ℂ fun x : Fin g → Fin g → ℂ => F (of x) := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
      simp only [f1]
      exact twist_map_ring_membership (R := tau_difference_formula _) (t := of) differentiable_const (fun i j => show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x i j by
        fun_prop) _ _
    have formal_derivative_coeffwise : DifferentiableAt ℂ (T ∘ fun x : Fin g → Fin g → ℂ => F (of x)) fun i j => t (y 0) i j :=
      .comp _ ((analytic _).2 (d0 _ (m 0 (mem_ball_self one_pos)).1)).differentiableAt (vec_val_fin_to_nat_valued _)
    have d2 := formal_derivative_coeffwise.hasFDerivAt.comp_hasDerivAt 0 z
    have := d2.congr_of_eventuallyEq (f₁ := fun r => D.co D.y₀ (y r))
      (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (m r u).2)
    rw [map_zero] at this
    exact (hasDerivAt_pi.1 this i).deriv
  · simp only [e, det_apply', Matrix.mul_apply, of_apply, f1]
    exact sum_preserves_S fun _ _ => mul_mem (const_mem_bounded_diff_on _) (prod_preserves_S fun _ _ => sum_preserves_S fun _ _ => mul_mem (const_mem_bounded_diff_on _) (twist_map_ring_membership const_mem_bounded_diff_on (h.matrix_eq_entrywise ht fr theta_specialization) _ _))
  · obtain ⟨u, u1, double_submodule_via_product⟩ := (f2 τ m).2 β γ a
    obtain ⟨w, -, w_of_EE_identity, w_of_WEx_identity⟩ := (k' τ m).2
    beta_reduce
    rw [ht τ m, ht _ (matrix_quadratic_form_bounds.poly_q.group_action_preserves_subset matrix_quadratic_form_bounds.helper_lemma β m), ← double_submodule_via_product, ← mul_pow, ← mul_pow, w_of_WEx_identity, ← (k _ (h.bij.1 m)).2.2.2.2.1, e,
      show d (integer_cast_bound_at_level D γ * special_theta_set D B (π τ) :) = (E * (integer_cast_bound_at_level D γ * special_theta_set D B (π τ))).det from e _, ← det_mul, ← det_mul]
    exact congrArg (fun M => det M ^ p) ((Matrix.mul_assoc _ _ _).trans ((congrArg (E * ·) (u1.symm.trans
      (by rw [w_of_EE_identity]; exact (Matrix.mul_assoc _ _ _).symm : _ = integer_cast_bound_at_level D γ * special_theta_set D B (π τ) * w))).trans (Matrix.mul_assoc _ _ _).symm))
end
theorem property_R_monotone_with_params {L : ℕ} (h_zero_smul : 0 < L) {H : Subgroup (multiplicative_submultiplicative g)} (h : ∀ δ : multiplicative_submultiplicative g, matrix_quadratic_form_bounds.approx_mod_integer L δ.1 1 → δ ∈ H) : H.index ≤ (L ^ (g + g)) ^ (g + g) := by
  have : NeZero L := ⟨h_zero_smul.ne'⟩
  refine (Nat.card_le_card_of_injective (β := fin_g_coproduct g → fin_g_coproduct g → ZMod L) (fun q : multiplicative_submultiplicative g ⧸ H => gamma_existence_2 L q.out.1) fun a b e => ?_).trans_eq (by simp)
  refine (QuotientGroup.out_eq' a).symm.trans ((QuotientGroup.eq.2 (h _ (equiv_mod_iff_map_eq.2 ?_))).trans (QuotientGroup.out_eq' b))
  rw [Submonoid.coe_mul, map_mul, ← show gamma_existence_2 L a.out.1 = gamma_existence_2 L b.out.1 from e, ← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]
  rfl
open fast_growing_bounds_algebraic fast_growing_bounds_algebraic.gl_scaling_invariance in
theorem main_conclusion_under_hypotheses_antisymmetric_forms_and_lie_algebra_coordinates (a2 : matrix_quadratic_form_bounds.differential_order) (lc : matrix_quadratic_form_bounds.jet_extension_local) (delta_eq_difference : matrix_quadratic_form_bounds.good_uniformization_hypotheses.s_unit_equation_bound) (map_ofReal_formula : matrix_quadratic_form_bounds.good_uniformization_hypotheses.rational_point_modular_growth) (theta_specialization : automorphic_forms_lie_algebra.analytic_torsor_property) (fr : realization_and_frame_condition) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) : diophantine_approximation_bounds_7.H.bounded_multiplicity_property := by
  intro g D ρ π s N 𝒯 R lam_eq ad_J_is_idempotent_cubed index_three seq_E6_toM K_analytic_subring _
  classical
  obtain ⟨b, rfl, h⟩ := good_config_implies_basis s
  have l1 := matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds
  have choice_q_H_pi_bound := matrix_quadratic_form_bounds.helper_lemma
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 lam_eq
  have minimum_exponential_sum_implies_zero_derivative : R * (R * R) ≤ A 1 R := (pow_three R).ge.trans (nat_poly_bound_growth_bound_predicates index_three (j := 0) le_rfl (ring_hom_agreement_on_vanishing_elements index_three (by decide)))
  have r2 : g + g ≤ tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates R := by nlinarith [tower_exp_and_integral_bounds.sq_le_pow_three R]
  have height_zero_real : 65536 ≤ R := index_three
  have shift_two : N ^ 2 ≤ R * R := (pow_two N).trans_le (Nat.mul_le_mul K_analytic_subring K_analytic_subring)
  obtain ⟨graded_alg_hom_iterated, existence_bound_nat_param⟩ := matrix_determinant_diophantine_approximation.T.bounded_fiber_membership_conclusion g N 𝒯 lam_eq
  obtain ⟨e, e0, prime_bound, graded_alg_hom_iterated⟩ : ∃ e, 0 < e ∧ e ≤ A 2 R ∧ ∀ (δ : multiplicative_submultiplicative g) (z : ℂ), ∀ τ ∈ symm_implies g, δ ∈ lift_matrix_invariance g N →
      rational_theta_series N (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 τ) = z • rational_theta_series N τ → z ^ (2 * e) = (den δ.1 τ).det ^ e :=
    ⟨_, mul_pos (mul_pos (by decide) (pow_pos lam_eq.1 2)) (Nat.factorial_pos _), filter_mul_step index_three ((Nat.mul_le_mul (by omega) shift_two).trans minimum_exponential_sum_implies_zero_derivative)
      ((tower_exp_and_integral_bounds.factorial_le_tower_exp _).trans ((tower_exp_and_integral_bounds.strict_mono_iff (le_trans (by simp) (tower_exp_and_integral_bounds.two_pow_q_leq_C (a := N) (b := g + g) (by have := tower_exp_and_integral_bounds.power_ge_self R; omega)
        (by omega)))).trans (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (k := 3) index_three))), graded_alg_hom_iterated⟩
  have fintype_index := (property_R_monotone_with_params (mul_pos two_pos (pow_pos lam_eq.1 2)) existence_bound_nat_param).trans (nat_poly_bound_growth_bound_predicates index_three (nat_poly_bound_growth_bound_predicates index_three ((Nat.mul_le_mul (by omega) shift_two).trans minimum_exponential_sum_implies_zero_derivative)
    (r2.trans (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (k := 1) index_three))) (up (r2.trans (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (k := 1) index_three))))
  replace lc := lc g N 𝒯 lam_eq
  obtain ⟨triangular_action_conditions, -, _, c', _, -, -, -, -, -, B⟩ := lam_eq
  obtain ⟨t, ht⟩ : ∃ t : vec_2 D.n ℝ → triplet_structure g, ∀ τ ∈ symm_implies g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : vec_2 D.n ℝ → Prop}, (∀ τ ∈ symm_implies g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, ⟨q0, of_symm_c⟩, h2⟩ := h.matrix_quadratic_form_transfer ht fr theta_specialization
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : multiplicative_submultiplicative g →* gl_int D.n, (∀ β, preserves_structure D.L D.y₀ (Φ β)) ∧ ∀ β, structure_equiv_lift b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.exists_dual_element_for_beta choice_q_H_pi_bound
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).is_lift_unique h.inj (unit_mul_inv _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (lift_matrix_invariance g N).map Φ ≤ D.tag_of N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 (((f2 β).truncated_composition_in_kernel N).is_lift_unique (w' := gamma_existence_2 N β⁻¹.1) (h.coord_injective_zmod triangular_action_conditions)
      (by rw [← map_mul, unit_mul_inv, map_one]) fun x => ?_)⟩
    rcases B.gamma_component_divisibility β u with a | a <;> rw [equiv_mod_iff_map_eq.1 (rel_dvd_of_dvd (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => rational_theta_series N (t y) i) ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D := fun i => h.product_height ht fr theta_specialization (f := fun τ => rational_theta_series N τ i) (B.jet_implies i)
    (automorphic_forms.matrix_trace_polynomial_growth.norm_eval_has_polynomial_growth delta_eq_difference map_ofReal_formula _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ symm_implies g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  have t_is_divisible_by_p : ∀ M, D.tag_of M ≤ Φ.range := fun M γ u =>
    let ⟨β, a⟩ := h.surjectivity_onto_X choice_q_H_pi_bound l1 (gamma_in_level3_implies_L_property lv u); ⟨β, Units.ext ((f2 β).is_lift_unique h.inj (unit_mul_inv _) a)⟩
  have nz := (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (lift_matrix_invariance g N))).index_ne_zero
  have coordinate_cell := (Subgroup.index_antitone (Subgroup.le_comap_map Φ (lift_matrix_invariance g N))).trans fintype_index
  rw [Subgroup.index_comap] at nz coordinate_cell
  refine ⟨(lift_matrix_invariance g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ⟨le.trans (Subgroup.closure_mono fun _ a =>
      ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 ad_J_is_idempotent_cubed).trans (a.2 i j)⟩),
      Nat.pos_of_ne_zero fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (t_is_divisible_by_p 3) z),
      (Subgroup.relIndex_le_of_le_right (t_is_divisible_by_p 3) nz).trans coordinate_cell⟩,
    le_trans (by rw [hr]; exact le_of_eq (by ring)) (filter_mul_step index_three prime_bound (up (of_symm_c.trans (le_trans (by nlinarith [Nat.mul_le_mul seq_E6_toM seq_E6_toM]) minimum_exponential_sum_implies_zero_derivative)))), ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, triangular_action_conditions, ad_J_is_idempotent_cubed, ⟨le, ⟨fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (t_is_divisible_by_p N) z)⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (prod_preserves_S fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    have w := graded_alg_hom_iterated β z τ m u a
    beta_reduce
    rw [← h.multiplicative_action_instance choice_q_H_pi_bound (f2 β) m, ht τ m, ht _ (matrix_quadratic_form_bounds.poly_q.group_action_preserves_subset choice_q_H_pi_bound β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (n0 τ m)
    have a' : ∀ i, rational_theta_series N τ' i * (H (π τ') ^ (p * e) * rational_theta_series N τ' c ^ r) = rational_theta_series N τ i * (z * (H (π τ) ^ (p * e) * rational_theta_series N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, matrix_map_subtype, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have g_at_base := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (theta_proportionality g_at_base (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 g_at_base))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.multiplicative_action_instance choice_q_H_pi_bound (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (n0 _ o.2)
    exact im y a (has_deriv_at_zero_under_base_conditions B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a (h.matrix_eq_entrywise ht fr theta_specialization i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (coeff_is_integral (f := fun r => rational_theta_series N (t (y r))) (fun x => H (y x) ^ (p * e) * rational_theta_series N (t (y x)) c ^ r) (fun i => composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a (nm i).1)
        (((composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a h1.1).pow _).mul ((composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [matrix_map_subtype] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.Z_F_family τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → separating_model_data g N => H y ^ (p * e) * ∏ l, rational_theta_series N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * matrix_quadratic_form_bounds.Z_F_family N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, matrix_quadratic_form_bounds.Z_F_family]
    obtain ⟨l, hl⟩ := (threshold_count ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.coord_injective)
    have pc : ContinuousOn π (symm_implies g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (cast_to_complex x)
        rw [h.cast_to_complex x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (matrix_right_inverse v), matrix_left_inverse.image_of_continuousOn (pc.mono matrix_right_inverse), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := unit_shift_lemma S u x v (scaling_factor_existence r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := max_bound_bounded_arithmetic_instances_3_2 (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → separating_model_data g N => H (π x) ^ (p * e) * ∏ l, rational_theta_series N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (rational_theta_series N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (matrix_quadratic_form_bounds.Z_F_family N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖rational_theta_series N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.multiplicative_action_instance choice_q_H_pi_bound (f2 β) (matrix_right_inverse v')⟩
end almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
