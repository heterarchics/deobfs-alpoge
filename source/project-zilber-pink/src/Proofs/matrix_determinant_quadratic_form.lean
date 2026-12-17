import Proofs.siegelberg_symplectic_relations

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (bool_flag_fin4 localized_domain_carrier_is_X equiv_extension_pointwise_iff positive_galois_analytic_approximation zero_mem_V det_conjugation_identity_galois_analytic_approximation digit_weighted_with_piecewise_gamma E iterated_sum_expansion prod_X_sub_C)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x x' y v : vec_2 D.n ℝ} {ξ : vec_2 D.n ℂ}

theorem commutation_with_conjugate_transpose (M : sq_matrix D.n ℂ) : transpose_relation D.L ℂ * digit_weighted_with_piecewise_gamma D M = Mᴴ * transpose_relation D.L ℂ := mul_nonsing_inv_cancel_left _ _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.metric_det_is_unit
theorem determinant_product_formula_diophantine_bounded_representation {b : vec_2 D.n ℝ} (h : b ∈ Lie.ramsey_countable_set_all D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c : Fin s → vec_2 D.n ℝ} (f : Lie.symplectic_change_of_basis D.L D.y₀ b t c)
    (q : ∀ a, 0 < 1 - t a ^ 2) : inner_product_of_Z_up D (Lie.epsilon_lift D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ transpose_relation D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.param_matrix (D := D)
  have e := lie_tower_existence_property _ D.L _ D.mem b h s t c f B hB
  have a := det_conjugation_identity_galois_analytic_approximation hB (digit_weighted_with_piecewise_gamma D (Lie.nat_mul_exp_sub_one_le D.L (Lie.evaluated_family_in_kernel D.L D.y₀ b)) * Lie.nat_mul_exp_sub_one_le D.L (Lie.evaluated_family_in_kernel D.L D.y₀ b))
  rw [Matrix.mul_assoc (digit_weighted_with_piecewise_gamma _ _), ← Matrix.mul_assoc _ (digit_weighted_with_piecewise_gamma _ _), Matrix.mul_assoc _ _ (digit_weighted_with_piecewise_gamma _ _), commutation_with_conjugate_transpose,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [iterated_sum_expansion, E, ((lie_instance D _ zero_mem_V).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (automorphic_forms_lie_algebra.compact_range_matrix_bounds.inner_product_of_Z_up hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem det_of_idempotent_linear_combination {ι κ : Type} [Fintype κ] [DecidableEq κ] (e : ι → Matrix κ κ ℝ) (u : ι → ℝ) (h1 : ∀ a, e a * e a = e a)
    (h2 : ∀ a b, a ≠ b → e a * e b = 0) (s : Finset ι) : (1 - ∑ a ∈ s, u a • e a).det = ∏ a ∈ s, (1 - u a) ^ (e a).trace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have z : e a * ∑ b ∈ s, u b • e b = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b hb => by rw [mul_smul_comm, h2 a b (ne_of_mem_of_not_mem hb ha).symm, smul_zero]
    have i : real_cast_bound_at_level (e a) * real_cast_bound_at_level (e a) = real_cast_bound_at_level (e a) := by rw [← map_mul, h1]
    have t : (e a).trace = (real_cast_bound_at_level (e a)).rank := ofReal_injective (by
      rw [ofReal_natCast, ← automorphic_forms_lie_algebra.compact_range_matrix_bounds.idempotent_real_matrix_trace_bound i]; exact AddMonoidHom.map_trace ofRealHom _)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, t, Real.rpow_natCast,
      show 1 - (u a • e a + ∑ b ∈ s, u b • e b) = (1 - u a • e a) * (1 - ∑ b ∈ s, u b • e b) by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -u a • z, det_mul]
    congr 1
    refine ofReal_injective ((ofRealHom.map_det _).trans ?_)
    push_cast
    rw [← det_one_minus_scalar_times_idempotent i, map_sub, map_one]
    exact congrArg (fun M : Matrix κ κ ℂ => (1 - M).det) (Matrix.ext fun i j => ofReal_mul _ _)
theorem quadratic_form_evaluation_diophantine_bounded_representation (hy : y ∈ D.X) (p : v ∈ D.pp y) : evaluation_norm_bound D y v = v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v := by
  rw [evaluation_norm_bound, show D.real_quadratic_operator y = -(transpose_relation D.L ℝ * left_mult_conjugation D.L y) from rfl, neg_mulVec, ← mulVec_mulVec, (pp_membership_iff (X_mem_domain_of_L hy)).1 p, mulVec_neg, neg_neg]
theorem differentiability_of_matrix_determinant {κ : Type} [Fintype κ] [DecidableEq κ] {A : vec_2 D.n ℝ → Matrix κ κ ℂ} (a : ∀ i j, D.smooth_decay_condition fun x => A x i j) :
    D.smooth_decay_condition fun x => (A x).det := by
  simp only [det_apply']
  exact good_tuple_structure_polynomial_representation_and_determinant_solvers.sum_preserves_S (R := good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D) fun σ _ => mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ (good_tuple_structure_polynomial_representation_and_determinant_solvers.prod_preserves_S fun i _ => a _ _)
theorem differentiability_of_specific_matrix_map (M : sq_matrix D.n ℂ) : D.smooth_decay_condition (D.twisted_determinant M) :=
  (good_tuple_structure_polynomial_representation_and_determinant_solvers.frame_topology_imply_algebra_automorphic_forms_approximation_3 (good_tuple_structure_polynomial_representation_and_determinant_solvers.congruence_lift_step lie_algebra_property_instance lie_instance) (good_tuple_structure_polynomial_representation_and_determinant_solvers.chart_data_nonempty lie_algebra_property_instance lie_instance (good_tuple_structure_polynomial_representation_and_determinant_solvers.congruence_lift_step lie_algebra_property_instance lie_instance)) D).1 M
theorem beta_characterization_via_ring_hom (hy : y ∈ D.X) : 0 < inner_product_of_Z_up D y := positive_galois_analytic_approximation arc_relation_property_instance eventual_algebraicity_holds hy

variable (h : transfer_structure_embedding_tower_proportionality D l r τ B q)
include h
theorem mono_order (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) (b : over_morphism_component_properties l *ᵥ v = v) (p : v ∈ D.pp y) :
    continuous_linear_map_pi_proj r v * cast_to_complex (τ y) = -(cast_to_complex (τ y) * continuous_linear_map_pi_proj r v) ∧ continuous_linear_map_pi_proj r (ad D.L ℝ y *ᵥ v) = cast_to_complex (τ y) * continuous_linear_map_pi_proj r v := by
  have e1 := alpha_adjoint_bilinear h hy b
  have e2 := alpha_adjoint_bilinear h hy (fiber_dim_preservation h hy.2 b)
  have j := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ (reindexed_product_function h hy)).1
  rw [ad_y_squared_neg_one hy.1 p, map_neg] at e2
  generalize cast_to_complex (τ y) = J, continuous_linear_map_pi_proj r v = A, continuous_linear_map_pi_proj r (ad D.L ℝ y *ᵥ v) = R at e1 e2 j
  have a : J * A * J = A := by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (j * A + A * j - (J * e1 - e1 * J + (2 : ℝ) • e2))
  have c : A * J = -(J * A) := by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) j * A * J - J * a
  exact ⟨c, by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (-2⁻¹ : ℝ) • (e1 + c)⟩
theorem existence_of_scaling_factor_rho (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * ‖D.twisted_determinant (proj_second_component D y) x‖ ^ 2 = inner_product_of_Z_up D y * inner_product_of_Z_up D x ∧
    ‖(τ x - conjugate_tau (τ y)).det‖ ^ 2 * ρ ^ (2 * q : ℝ) = 4 ^ g * (((τ y).map im).det * ((τ x).map im).det) := by
  obtain ⟨b, m, e, prime_bound⟩ := jac_times_prod hy.1 hx.1
  have s1 : Lie.Sub D.L (LinearMap.eqLocus (over_morphism_component_properties l).mulVecLin LinearMap.id) := fun u a v b => fiber_dim_preservation h a b
  have fb : over_morphism_component_properties l *ᵥ b = b := (((lie_algebra_property_instance _ D.L y (X_mem_domain_of_L hy.1)).2.2.2.2.2.2 b m).2.2 _ s1 (s1 y hy.2)).1 (e ▸ sub_mem hx.2 hy.2)
  obtain ⟨s, t, c, f, ht, A_factorial_bound⟩ := homogeneous_polynomial_extension_holds _ D.L y (X_mem_domain_of_L hy.1) b m.1
  replace A_factorial_bound : ∀ a, over_morphism_component_properties l *ᵥ c a = c a := A_factorial_bound _ s1 (s1 y hy.2) fb
  have pc : ∀ a, c a ∈ D.pp y := fun a => (lie_instance D y hy.1).2.1.le (f.pos a).2.2.1
  have t1 : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 m i) two_ne_zero)
  have kappa_injective : ∀ a, 0 ≤ c a ⬝ᵥ transpose_relation D.L ℝ *ᵥ c a := fun a =>
    quadratic_form_evaluation_diophantine_bounded_representation hy.1 (pc a) ▸ (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L hy.1)).posSemidef.dotProduct_mulVec_nonneg (c a)
  have to_onnf_abbrev := (congrArg (inner_product_of_Z_up (bool_flag_fin4 hy.1)) e).symm.trans (determinant_product_formula_diophantine_bounded_representation (D := bool_flag_fin4 hy.1) m f t1)
  have g_at_base := beta_characterization_via_ring_hom (D := bool_flag_fin4 hy.1) ((localized_domain_carrier_is_X hy.1).ge hx.1)
  refine ⟨_, g_at_base, to_onnf_abbrev.trans_le (Finset.prod_le_one₀ (fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le) fun a _ =>
    Real.rpow_le_one (t1 a).le (sub_le_self _ (sq_nonneg _)) (kappa_injective a)), equiv_extension_pointwise_iff arc_relation_property_instance eventual_algebraicity_holds hy.1 hx.1, ?_⟩
  have j := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ (reindexed_product_function h hy)).1
  have lie : ∀ u v, over_morphism_component_properties l *ᵥ u = u → over_morphism_component_properties l *ᵥ v = v → continuous_linear_map_pi_proj r (ad D.L ℝ u *ᵥ v) = continuous_linear_map_pi_proj r u * continuous_linear_map_pi_proj r v - continuous_linear_map_pi_proj r v * continuous_linear_map_pi_proj r u :=
    fun u v a b => (h.lie u v a b).2.symm
  have analytic := fun a => (mono_order h hy (A_factorial_bound a) (pc a)).1
  have r1 : ∀ a, continuous_linear_map_pi_proj r (ad D.L ℝ (c a) *ᵥ y) = continuous_linear_map_pi_proj r (c a) * cast_to_complex (τ y) := fun a => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, map_neg, (mono_order h hy (A_factorial_bound a) (pc a)).2, analytic]
  have one_le_I_one : ∀ a a', a ≠ a' → continuous_linear_map_pi_proj r (c a) * continuous_linear_map_pi_proj r (c a') = 0 := fun a a' d => by
    have matrix_right_inverse := lie _ _ (A_factorial_bound a) (A_factorial_bound a')
    have matrix_left_inverse := lie _ _ (A_factorial_bound a) (fiber_dim_preservation h (A_factorial_bound a') hy.2)
    rw [show ad D.L ℝ _ *ᵥ _ = 0 from (f.weight_equiv_negation a a' d).1, map_zero] at matrix_right_inverse
    rw [show ad D.L ℝ _ *ᵥ ad D.L ℝ _ *ᵥ y = 0 from (f.weight_equiv_negation a a' d).2, map_zero, r1] at matrix_left_inverse
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (matrix_left_inverse * cast_to_complex (τ y) - continuous_linear_map_pi_proj r (c a') * analytic a * cast_to_complex (τ y) + matrix_right_inverse * cast_to_complex (τ y) * cast_to_complex (τ y)) +
      continuous_linear_map_pi_proj r (c a) * continuous_linear_map_pi_proj r (c a') * j
  have one_le_two_pow_nat : ∀ a, (4 : ℝ) • continuous_linear_map_pi_proj r (c a) ^ 3 = continuous_linear_map_pi_proj r (c a) := fun a => by
    have k := congrArg (continuous_linear_map_pi_proj r) (f.pos a).2.2.2
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, lie _ _ (A_factorial_bound a) (fiber_dim_preservation h (A_factorial_bound a) (fiber_dim_preservation h (A_factorial_bound a) hy.2)),
      lie _ _ (A_factorial_bound a) (fiber_dim_preservation h (A_factorial_bound a) hy.2), r1] at k
    have := analytic a
    generalize cast_to_complex (τ y) = J, continuous_linear_map_pi_proj r (c a) = A at k j this
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * this) - A * this * A) * J
  obtain ⟨a1, a2⟩ := mono_order h hy fb ((lie_instance D y hy.1).2.1.le m.1)
  have matrix_fderiv : (1 + (2 : ℝ) • continuous_linear_map_pi_proj r b).det ^ 2 = (inner_product_of_Z_up (bool_flag_fin4 hy.1) x ^ (2 * q : ℝ)) ^ 2 := by
    have d0 : (cast_to_complex (τ y)).det ≠ 0 := left_ne_zero_of_mul (by rw [← det_mul, j, det_neg]; simp)
    have d1 : (1 + (2 : ℝ) • continuous_linear_map_pi_proj r b).det = (1 - (2 : ℝ) • continuous_linear_map_pi_proj r b).det := mul_left_cancel₀ d0 (by
      rw [mul_comm _ (det (1 - _)), ← det_mul, ← det_mul]
      exact congrArg det (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • a1))
    have d2 : continuous_linear_map_pi_proj r b * continuous_linear_map_pi_proj r b = ∑ a, t a ^ 2 • continuous_linear_map_pi_proj r (c a) ^ 2 := by
      rw [f.sum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => (Finset.sum_eq_single a (fun a' _ d => ?_) (by simp)).trans ?_ <;>
        simp only [map_smul, smul_mul_smul_comm, sq]
      rw [one_le_I_one _ _ d.symm, smul_zero]
    rw [sq, ← Real.rpow_mul_natCast g_at_base.le, to_onnf_abbrev, ← Real.finsetProd_rpow _ _ fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le]
    nth_rw 1 [d1]
    rw [← det_mul, show (1 - (2 : ℝ) • continuous_linear_map_pi_proj r b) * (1 + (2 : ℝ) • continuous_linear_map_pi_proj r b) = 1 - ∑ a, t a ^ 2 • (4 : ℝ) • continuous_linear_map_pi_proj r (c a) ^ 2 by
      simp only [smul_comm _ (4 : ℝ), ← Finset.smul_sum, ← d2]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module), det_of_idempotent_linear_combination _ _ (fun a => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (one_le_two_pow_nat a * continuous_linear_map_pi_proj r (c a))) fun a a' d => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (16 : ℝ) • (continuous_linear_map_pi_proj r (c a) * one_le_I_one a a' d * continuous_linear_map_pi_proj r (c a'))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Real.rpow_mul (t1 a).le, trace_smul, ← rho_linear_map_apply, (h.main_result_step_one y hy _ (A_factorial_bound a)).1 (pc a), quadratic_form_evaluation_diophantine_bounded_representation hy.1 (pc a), smul_eq_mul]
    congr 1
    push_cast
    ring
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity⟩ := co_exp_ad_eq_xi h hx hy
  have y0_in_domain_X := (reindexed_product_function h hy).2.det_pos
  have x0 := (reindexed_product_function h hx).2.det_pos
  have v := atom_2 (M := 1 + (2 : ℝ) • continuous_linear_map_pi_proj r b) (Eq.trans (by
    rw [prime_bound, Lie.evaluated_family_in_kernel, map_add (int_to_real_add_hom r), map_smul, ← real_to_complex_commutes_with_combination, ← real_to_complex_commutes_with_combination, Lie.commutator_x, a2, ← neg_eq_iff_eq_neg.2 a1, map_add, map_one, scalar_two_commutes_with_map,
      map_neg, map_mul]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, (span_covers_top (reindexed_product_function h hy)).2.1, Matrix.mul_smul, smul_neg,
      smul_smul, I_mul_I]
    module) w_of_EE_identity)
  have n := congrArg (fun M => ‖det M‖) w_of_WEx_identity
  simp only [det_mul, norm_mul, det_tau_minus_conjugate_formula, norm_pow, norm_I, Complex.norm_ofNat, mul_one, norm_real, Real.norm_of_nonneg y0_in_domain_X.le] at n
  rw [← (pow_left_inj₀ (nonneg_of_mul_nonneg_left (v ▸ by positivity) y0_in_domain_X) (by positivity) two_ne_zero).1 matrix_fderiv,
    show (4 : ℝ) ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
  refine mul_right_cancel₀ y0_in_domain_X.ne' ?_
  linear_combination ‖(τ x - conjugate_tau (τ y)).det‖ ^ 2 * v +
    ((τ x).map im).det * (‖(τ x - conjugate_tau (τ y)).det‖ * ‖W.det‖ + 2 ^ g * ((τ y).map im).det) * n
theorem existence_of_differentiable_determinant_function (k : domain_regular_axiom) (σ : triplet_structure g) : ∃ f, D.smooth_decay_condition f ∧ ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), (τ x - σ).det = f x := by
  choose f a b using jet_implies h k
  exact ⟨fun x => (of fun i j => f i j x - σ i j).det, differentiability_of_matrix_determinant fun i j => sub_mem (S := Subring _) (H := good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D) (a i j)
    ⟨_, differentiableOn_const (σ i j), fun _ _ => rfl⟩, fun x hx => congrArg det (Matrix.ext fun i j => congrArg (· - _) (b i j x hx))⟩
omit h in
theorem theta_norm_determinant_power_holds_unconditionally (k : domain_regular_axiom) : theta_norm_determinant_power_relation := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (symplectic_structure D (over_morphism_component_properties l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := existence_of_differentiable_determinant_function h k (conjugate_tau (τ y))
  have kappa_injective := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(inner_product_of_Z_up D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.twisted_determinant (proj_second_component D y) x ^ p,
    matrix_entrywise_analytic_complex_structure_analytic_matrices.P.division_preserves_membership ((good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).pow_mem f1 b)) (differentiability_of_specific_matrix_map _) kappa_injective p, fun x hx => ?_⟩
  obtain ⟨ρ, product_triple_homomorphism, -, n1, shift_two⟩ := existence_of_scaling_factor_rho h hx hy
  have y0_in_domain_X := (reindexed_product_function h hy).2.det_pos
  have g_at_base := beta_characterization_via_ring_hom hy.1
  have matrix_right_inverse := norm_pos_iff.2 (kappa_injective x hx.1)
  replace shift_two := congrArg (· ^ b) shift_two
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast product_triple_homomorphism.le, e, Real.rpow_natCast] at n1 shift_two
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.twisted_determinant (proj_second_component D y) x‖ ^ 2) ^ p * shift_two - (‖(τ x - conjugate_tau (τ y)).det‖ ^ 2) ^ b * n1
variable (k : domain_regular_axiom) {𝒥 : vec_2 D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.smooth_decay_condition 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ‖𝒥 y‖ ^ 2 * inner_product_of_Z_up D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
theorem nonvanishing_of_jacobian (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) : 𝒥 x ≠ 0 := fun z => by
  have := e x hx
  have x0 := (reindexed_product_function h hx).2.det_pos
  rw [z, norm_zero, zero_pow two_ne_zero, zero_mul] at this
  exact absurd this (by positivity)
include k a
theorem to_mvpolynomial (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) :
    𝒥 x * star (𝒥 y) * D.twisted_determinant (proj_second_component D y) x ^ p * ((2 * I) ^ g) ^ b = C * (τ x - conjugate_tau (τ y)).det ^ b := by
  obtain ⟨f, f1, f2⟩ := existence_of_differentiable_determinant_function h k (conjugate_tau (τ y))
  have kappa_injective := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  have y0_in_domain_X := (reindexed_product_function h hy).2.det_pos
  have g_at_base := beta_characterization_via_ring_hom hy.1
  have n : ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), 𝒥 x * D.twisted_determinant (proj_second_component D y) x ^ p ≠ 0 ∧ f x ^ b ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (x = y → ρ = 1) ∧
      ‖𝒥 x * D.twisted_determinant (proj_second_component D y) x ^ p / f x ^ b‖ ^ 2 = C * inner_product_of_Z_up D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b * ρ ^ (2 * q * b - p : ℝ) :=
    fun x hx => by
      obtain ⟨ρ, product_triple_homomorphism, product_triple_le, n1, shift_two⟩ := existence_of_scaling_factor_rho h hx hy
      have d := tau_difference_nonsingular h hx hy
      refine ⟨mul_ne_zero (nonvanishing_of_jacobian h C0 e hx) (pow_ne_zero _ (kappa_injective x hx.1)), f2 x hx ▸ pow_ne_zero _ d, ρ, product_triple_homomorphism, product_triple_le, fun z => ?_, ?_⟩
      · rw [z, show ‖D.twisted_determinant (proj_second_component D y) y‖ = inner_product_of_Z_up D y from rfl, sq] at n1
        exact (mul_eq_right₀ (mul_pos g_at_base g_at_base).ne').1 n1
      replace shift_two := congrArg (· ^ b) shift_two
      replace n1 := congrArg (· ^ p) n1
      have := norm_pos_iff.2 d
      simp only [mul_pow] at n1 shift_two
      rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, Real.rpow_sub product_triple_homomorphism, Real.rpow_mul_natCast product_triple_homomorphism.le, Real.rpow_natCast, mul_pow]
      field_simp
      linear_combination ‖𝒥 x‖ ^ 2 * (4 ^ g) ^ b * ((τ y).map im).det ^ b * n1 +
        inner_product_of_Z_up D y ^ p * (4 ^ g) ^ b * ((τ y).map im).det ^ b * e x hx - C * inner_product_of_Z_up D y ^ p * shift_two
  have a1 : D.smooth_decay_condition fun x => 𝒥 x * D.twisted_determinant (proj_second_component D y) x ^ p := (good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).mul_mem a ((good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).pow_mem (differentiability_of_specific_matrix_map _) p)
  have a2 : D.smooth_decay_condition fun x => f x ^ b := (good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).pow_mem f1 b
  obtain ⟨one_le_y_x, y2, _, -, -, h_zero_set_cover, def_delta_weighted_term⟩ := n y hy
  rw [h_zero_set_cover rfl, Real.one_rpow] at def_delta_weighted_term
  have c : 𝒥 x * D.twisted_determinant (proj_second_component D y) x ^ p / f x ^ b = 𝒥 y * D.twisted_determinant (proj_second_component D y) y ^ p / f y ^ b := by
    obtain z | z := le_total 0 (2 * q * b - p : ℝ)
    · refine ring_hom_agreement_on_vanishing_elements h k hy a1 a2 (fun x hx => ?_) hx
      obtain ⟨-, c0_prime_bound, ρ, product_triple_homomorphism, product_triple_le, -, delta_le_v0_times_two_pow_T⟩ := n x hx
      exact ⟨c0_prime_bound, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (delta_le_v0_times_two_pow_T ▸ def_delta_weighted_term ▸
        mul_le_mul_of_nonneg_left (Real.rpow_le_one product_triple_homomorphism.le product_triple_le z) (by positivity))⟩
    · rw [← inv_div, ← inv_div (f y ^ b)]
      refine congrArg Inv.inv (ring_hom_agreement_on_vanishing_elements h k hy a2 a1 (fun x hx => ?_) hx)
      obtain ⟨x1, -, ρ, product_triple_homomorphism, product_triple_le, -, delta_le_v0_times_two_pow_T⟩ := n x hx
      refine ⟨x1, ?_⟩
      rw [← inv_div, ← inv_div _ (f y ^ b), norm_inv, norm_inv]
      exact inv_anti₀ (norm_pos_iff.2 (div_ne_zero one_le_y_x y2)) (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1
        (delta_le_v0_times_two_pow_T ▸ def_delta_weighted_term ▸ mul_le_mul_of_nonneg_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos product_triple_homomorphism product_triple_le z) (by positivity)))
  have eval_mv_poly_map := congrArg ofReal (e y hy)
  rw [div_eq_div_iff (n x hx).2.1 y2, ← f2 x hx, ← f2 y hy, det_tau_minus_conjugate_formula, (k D y hy.1).2.1, mul_pow] at c
  generalize ((τ y).map im).det = Y at c eval_mv_poly_map y0_in_domain_X
  push_cast at eval_mv_poly_map
  rw [← mul_conj', starRingEnd_apply] at eval_mv_poly_map
  refine mul_right_cancel₀ (pow_ne_zero b (ofReal_ne_zero.2 y0_in_domain_X.ne')) ?_
  linear_combination star (𝒥 y) * c + (τ x - conjugate_tau (τ y)).det ^ b * eval_mv_poly_map

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
