import Proofs.group_action_invariance_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds inverse_representative_determinant_product toR_jacobian_eq up)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V det_conjugation_identity_galois_analytic_approximation digit_weighted_with_piecewise_gamma E prod_X_sub_C)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (special_theta_set)
open W (multiplicative_submultiplicative)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T (poly_eval_comp)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y v : vec_2 D.n ℝ} {ξ : vec_2 D.n ℂ}
  {σ : triplet_structure g} {T : ℝ} {B₀ : period_domain_seminorm_axiom_bundle D.L D.y₀}
abbrev complex_exponential_at_rational {ι : Type} [Fintype ι] [DecidableEq ι] : Matrix ι ι ℤ →+* Matrix ι ι ℂ := matrix_quadratic_form_bounds.torus_fourier_theta_series.map_ofReal_formula

theorem num_den_product_identity (δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) (h : σ ∈ symm_implies g) : complex_exponential_at_rational δ.1 * extract_row_from_torus σ = extract_row_from_torus (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ) * matrix_quadratic_form_bounds.den δ.1 σ := by
  rw [← fromBlocks_toBlocks (complex_exponential_at_rational δ.1), extract_row_from_torus, extract_row_from_torus, fromBlocks_mul_fromRows, fromRows_mul, matrix_quadratic_form_bounds.multiplicative_action_instance,
    nonsing_inv_mul_cancel_right _ _ (((helper_lemma g).2.1 δ).2 σ h).1.isUnit, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  rfl
theorem scaled_vector_norm_identity (h : σ ∈ symm_implies g) : p_minus (I • real_cast_bound_at_level (cast_to_complex σ)) = extract_row_from_torus σ * ((tau_matrix (conjugate_tau σ) * extract_row_from_torus σ)⁻¹ * tau_matrix (conjugate_tau σ)) := by
  obtain ⟨j, -, a, b⟩ := span_covers_top h
  have e : p_minus (I • real_cast_bound_at_level (cast_to_complex σ)) = (2 : ℂ)⁻¹ • (1 - I • real_cast_bound_at_level (cast_to_complex σ)) := by rw [p_minus, smul_mul_smul_comm, j, I_mul_I, neg_smul_neg, one_smul]
  have k := kernel_factorization_diophantine_bounded_representation (τ := σ) (Y := p_minus (I • real_cast_bound_at_level (cast_to_complex σ))) (by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, a, smul_smul, mul_neg, I_mul_I]; simp)
  have k' : tau_matrix (conjugate_tau σ) * p_minus (I • real_cast_bound_at_level (cast_to_complex σ)) = tau_matrix (conjugate_tau σ) := by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, b, smul_smul, I_mul_I, Matrix.mul_one]; module
  rw [k, ← Matrix.mul_assoc] at k'
  nth_rw 2 [← k']
  rwa [nonsing_inv_mul_cancel_left _ _ (dual_map_difference (conjugate_tau σ) σ ▸ det_tau_minus_conjugate_nonzero h).isUnit]
section
variable (hB : matrix_factorization_of_submodule D.L D.y₀ D.y₀ B₀)
include hB
theorem matrix_factorization_existence_diophantine_bounded_representation {M : sq_matrix D.n ℂ} (hx : x ∈ D.X) (a : N.is_good_transform D M) (t : N.is_fixed_point_condition D M x y) :
    ∃ u : Matrix (Fin (W.derivation_as_end D)) (Fin (W.derivation_as_end D)) ℂ, M * special_theta_set D B₀ x = special_theta_set D B₀ y * u ∧ u.det = D.twisted_determinant M x := by
  have s := automorphic_forms_lie_algebra.compact_range_matrix_bounds.equals_gram_projection hB
  have p := automorphic_forms_lie_algebra.compact_range_matrix_bounds.applied_to_eigenvector (D := automorphic_forms_lie_algebra.compact_range_matrix_bounds.map_ofReal_formula _) hB.2.1
  rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.ad_map_eq, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.poly_from_coeffs_expand] at s p
  have e := congrArg (· * of B₀) (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E_diag_sandwich_identity arc_relation_property_instance eventual_algebraicity_holds hx a t)
  simp only [Matrix.mul_assoc, p] at e
  refine ⟨((of B₀)ᴴ * transpose_relation D.L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * transpose_relation D.L ℂ * (M * E D x * of B₀)), e.trans ?_, ?_⟩
  · rw [s]
    simp only [special_theta_set, Matrix.mul_assoc]
  · rw [det_mul, ← det_conjugation_identity_galois_analytic_approximation hB, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.shift_identity_analytic_inverse_branch, mul_left_comm, det_nonsing_inv_mul_det _ (automorphic_forms_lie_algebra.compact_range_matrix_bounds.inner_product_of_Z_up hB).isUnit, mul_one]
theorem pseudo_inverse_decomposition (hy : y ∈ D.X) : ((special_theta_set D B₀ y)ᴴ * transpose_relation D.L ℂ * special_theta_set D B₀ y).det ≠ 0 ∧
    D.filter_add_step y = special_theta_set D B₀ y * (((special_theta_set D B₀ y)ᴴ * transpose_relation D.L ℂ * special_theta_set D B₀ y)⁻¹ * ((special_theta_set D B₀ y)ᴴ * transpose_relation D.L ℂ)) := by
  obtain ⟨b, m, e, e'⟩ := jac_times_prod zero_mem_V hy
  have f := ((lie_algebra_property_instance _ D.L _ D.mem).2.2.2.2.2.2 b m).2.1 B₀ hB
  rw [e, ← e'] at f
  exact ⟨automorphic_forms_lie_algebra.compact_range_matrix_bounds.inner_product_of_Z_up f, good_tuple_structure_polynomial_representation_and_determinant_solvers.orthogonal_projection (good_tuple_structure_polynomial_representation_and_determinant_solvers.at_J0_eq_one lie_algebra_property_instance hy) (X_mem_domain_of_L hy) f.2.1 f.2.2⟩
theorem gram_determinant_scaling (x y : vec_2 D.n ℝ) :
    D.twisted_determinant (proj_second_component D y) x * ((of B₀)ᴴ * transpose_relation D.L ℂ * of B₀).det = ((special_theta_set D B₀ y)ᴴ * transpose_relation D.L ℂ * special_theta_set D B₀ x).det := by
  rw [A.eq_conjugation, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.shift_identity_analytic_inverse_branch, det_conjugation_identity_galois_analytic_approximation hB, special_theta_set, special_theta_set, conjTranspose_mul, Matrix.mul_assoc _ _ (transpose_relation D.L ℂ), ← commutation_with_conjugate_transpose]
  simp only [Matrix.mul_assoc]
end
variable (l τ B₀) in
def hermitian_complex_structure (p b : ℕ) (𝒥 : vec_2 D.n ℝ → ℂ) (C : ℂ) : Prop := C ≠ 0 ∧ ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), 𝒥 x ≠ 0 ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l),
  𝒥 x * star (𝒥 y) * ((special_theta_set D B₀ y)ᴴ * transpose_relation D.L ℂ * special_theta_set D B₀ x).det ^ p = C * (tau_matrix (conjugate_tau (τ y)) * extract_row_from_torus (τ x)).det ^ b
section
variable (h : transfer_structure_embedding_tower_proportionality D l r τ B q) (hB : matrix_factorization_of_submodule D.L D.y₀ D.y₀ B₀) {𝒥 : vec_2 D.n ℝ → ℂ} {p b : ℕ}
include h hB
theorem bounded_ratio_witness (k : domain_regular_axiom) {C : ℝ} (a : D.smooth_decay_condition 𝒥) (C0 : 0 < C) (e : ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ‖𝒥 y‖ ^ 2 * inner_product_of_Z_up D y ^ p = C * ((τ y).map im).det ^ b) :
    ∃ C, hermitian_complex_structure l τ B₀ p b 𝒥 C := by
  refine ⟨C * ((of B₀)ᴴ * transpose_relation D.L ℂ * of B₀).det ^ p / ((2 * I) ^ g) ^ b, by simp [C0.ne', automorphic_forms_lie_algebra.compact_range_matrix_bounds.inner_product_of_Z_up hB],
    fun x hx => ⟨nonvanishing_of_jacobian h C0 e hx, fun y hy => ?_⟩⟩
  rw [← gram_determinant_scaling hB, dual_map_difference, div_mul_eq_mul_div, eq_div_iff (by simp)]
  linear_combination ((of B₀)ᴴ * transpose_relation D.L ℂ * of B₀).det ^ p * to_mvpolynomial h k a C0 e hx hy
theorem hermitian_complex_structure.ext {C : ℂ} (P : hermitian_complex_structure l τ B₀ p b 𝒥 C) (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) (f : cluster_set_def l *ᵥ ξ = ξ) (m : D.pm x *ᵥ ξ = ξ) :
    𝒥 x * star (𝒥 y) * ((special_theta_set D B₀ y)ᴴ * transpose_relation D.L ℂ * (D.e2 ξ * special_theta_set D B₀ x)).det ^ p =
      C * (tau_matrix (conjugate_tau (τ y)) * ((1 + int_to_real_add_hom r ξ) * extract_row_from_torus (τ x))).det ^ b := by
  refine ext1 h hx f m (F := fun ξ => 𝒥 x * star (𝒥 y) * ((special_theta_set D B₀ y)ᴴ * transpose_relation D.L ℂ * (D.e2 ξ * special_theta_set D B₀ x)).det ^ p)
    (G := fun ξ => C * (tau_matrix (conjugate_tau (τ y)) * ((1 + int_to_real_add_hom r ξ) * extract_row_from_torus (τ x))).det ^ b)
    (((differentiable_det_of_matrix_entries fun i j => ?_).pow p).const_mul _) (((differentiable_det_of_matrix_entries fun i j => ?_).pow b).const_mul _) fun z hz => ?_
  · simp only [data_bundle_almost_complex_lattice_automorphic.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  · simp only [int_to_real_add_hom, Fintype.linearCombination_apply, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  obtain ⟨c1, c2, -⟩ := ((arc_relation_property_instance D).1 x hx.1).2 z hz.1
  obtain ⟨u, u1, -⟩ := matrix_factorization_existence_diophantine_bounded_representation hB hx.1 ((eventual_algebraicity_holds D).1 _ (((eventual_algebraicity_holds D).2.2 x hx.1).2.1 _ c1)) c2
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity⟩ := co_exp_ad_eq_xi h hz hx
  obtain ⟨g_at_base, g1⟩ := pseudo_inverse_decomposition hB hx.1
  have double_submodule_via_product : ((special_theta_set D B₀ x)ᴴ * transpose_relation D.L ℂ * special_theta_set D B₀ z).det * u.det = ((special_theta_set D B₀ x)ᴴ * transpose_relation D.L ℂ * special_theta_set D B₀ x).det := by
    rw [← det_mul, Matrix.mul_assoc, ← u1, ← projection_determinant_identity g_at_base g1, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.mul_e2_eq_self hx.1 c1, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter hx.1, add_sub_cancel, det_one, one_mul]
  replace w_of_WEx_identity := congrArg det w_of_WEx_identity
  have a1 := (P.2 z hz).2 x hx
  have a2 := (P.2 x hx).2 x hx
  rw [det_mul, ← dual_map_difference, ← dual_map_difference] at w_of_WEx_identity
  rw [← w_of_WEx_identity, mul_pow, ← mul_assoc, ← a1, ← double_submodule_via_product, mul_pow] at a2
  simp only [u1, w_of_EE_identity, ← Matrix.mul_assoc, det_mul, mul_pow]
  refine mul_right_cancel₀ (mul_ne_zero (star_ne_zero.2 (P.2 x hx).1) (pow_ne_zero p (left_ne_zero_of_mul (double_submodule_via_product ▸ g_at_base)))) ?_
  linear_combination star (𝒥 y) * ((special_theta_set D B₀ y)ᴴ * transpose_relation D.L ℂ * special_theta_set D B₀ z).det ^ p * a2 +
    star (𝒥 x) * ((special_theta_set D B₀ x)ᴴ * transpose_relation D.L ℂ * special_theta_set D B₀ z).det ^ p * W.det ^ b * (P.2 z hz).2 y hy
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem integer_matrix_subring_membership (S : Subring ℂ) (A : Matrix ι ι ℤ) : holomorphic_function S (complex_exponential_at_rational A) := fun _ _ => intCast_mem S _
def theta_function_properties_trace_identities_and_valuation_bounds (T : ℝ) (P P' : Matrix ι ι ℤ) (H : Matrix ι ι ℂ) : Prop := holomorphic_function monotone_sub.toSubring H ∧
  ∃ d : ℕ, 0 < d ∧ d ≤ T ∧ matrix_entry_bound_diophantine_approximation_bounds_7 T 1 ((d : ℂ) • (complex_exponential_at_rational P' * H * complex_exponential_at_rational P))
end
theorem main_existence_bounded_integral (sp : bounded_skew_adjoint_approximation) (n : ℕ) : ∃ c : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (int_matrix_to_real_matrix_quadratic_form_bounds u)ᵀ * Q = -(Q * int_matrix_to_real_matrix_quadratic_form_bounds u)) →
    theta_function_properties_trace_identities_and_valuation_bounds (T ^ c) P P' (I • real_cast_bound_at_level A) := by
  obtain ⟨c₀, sp⟩ := equiv_extension_preserves_injectivity sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : int_matrix_to_real_matrix_quadratic_form_bounds P * int_matrix_to_real_matrix_quadratic_form_bounds P' = 1 := by rw [← determinant_mul_lie_lattice_entry_bounds, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, int_matrix_to_real_matrix_quadratic_form_bounds ((P' * u * P).submatrix ε ε) = (int_matrix_to_real_matrix_quadratic_form_bounds P' * int_matrix_to_real_matrix_quadratic_form_bounds u * int_matrix_to_real_matrix_quadratic_form_bounds P).submatrix ε ε := fun u => by
    rw [← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds]; rfl
  have star_pair_index : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((int_matrix_to_real_matrix_quadratic_form_bounds P)ᴴ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P).submatrix ε ε) ((int_matrix_to_real_matrix_quadratic_form_bounds P' * A * int_matrix_to_real_matrix_quadratic_form_bounds P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine star_pair_index ?_
      linear_combination (norm := noncomm_ring) int_matrix_to_real_matrix_quadratic_form_bounds P' * (hA + A * e' * A * int_matrix_to_real_matrix_quadratic_form_bounds P * int_matrix_to_real_matrix_quadratic_form_bounds P' * A + A * A * e' * A) * int_matrix_to_real_matrix_quadratic_form_bounds P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds P) ∘ₗ
      LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine star_pair_index ?_
        linear_combination (norm := noncomm_ring) (int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * ((hU u m).2.2 + (int_matrix_to_real_matrix_quadratic_form_bounds u)ᵀ * e2 * Q + Q * e' * int_matrix_to_real_matrix_quadratic_form_bounds u) * int_matrix_to_real_matrix_quadratic_form_bounds P)
  have matrix_left_inverse : ∀ i j, (complex_exponential_at_rational P' * I • real_cast_bound_at_level A * complex_exponential_at_rational P) i j = I * (int_matrix_to_real_matrix_quadratic_form_bounds P' * A * int_matrix_to_real_matrix_quadratic_form_bounds P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← matrix_quadratic_form_bounds.torus_fourier_theta_series.ofReal_conj_compatibility, ← matrix_quadratic_form_bounds.torus_fourier_theta_series.ofReal_conj_compatibility,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))), fun i j => ?_⟩
  · convert ((integer_matrix_subring_membership _ P).mul (show holomorphic_function monotone_sub.toSubring _ from fun i j => (matrix_left_inverse i j).symm ▸ imaginary_parts_zero_implies_star_commute (d2 _ _).2)).mul (integer_matrix_subring_membership _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (complex_exponential_at_rational P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, matrix_left_inverse, pow_one]
    exact W.matrix_determinant_and_nullspace.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((poly_eval_comp _ _ t).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))))
theorem restrict_upper (hy : y ∈ D.X) (cs : ∀ v w, (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ w) ^ 2 ≤ evaluation_norm_bound D y v * evaluation_norm_bound D y w) {P : gl_int D.n} (t : 2 ≤ T) (t1 : D.n ≤ T) {k : ℕ}
    (hP : ∀ i, evaluation_norm_bound D y (int_to_real_matrix_map (P.1ᵀ i)) ≤ T ^ k) {w : vec_2 D.n ℤ} (hw : evaluation_norm_bound D y (int_to_real_matrix_map w) ≤ T ^ k) (i : Fin D.n) :
    |((P⁻¹.1 *ᵥ w) i : ℝ)| ≤ T ^ (D.n + k * D.n) := by
  have d0 : (P.1ᵀ * (transpose_relation D.L ℤ * P.1)).det ≠ 0 := by
    have := (isUnit_iff_isUnit_det _).1 P.isUnit |>.ne_zero
    rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero this (mul_ne_zero (fun z => M_nonsingular (R := ℝ) D.mem (((Int.castRingHom ℝ).map_det (transpose_relation D.L ℤ)).symm.trans
      (by rw [z, map_zero]))) this)
  have e := congrFun (cramer_eq_adjugate_mulVec (P.1ᵀ * (transpose_relation D.L ℤ * P.1)) ((P.1ᵀ * (transpose_relation D.L ℤ * P.1)) *ᵥ P⁻¹.1 *ᵥ w)) i
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, Units.mul_inv, mul_one,
    ← mulVec_mulVec, cramer_apply, Pi.smul_apply, smul_eq_mul] at e
  have b := det_le (abv := AbsoluteValue.abs) (x := T ^ k) (A := (((P.1ᵀ * (transpose_relation D.L ℤ * P.1)).updateCol i
    (P.1ᵀ *ᵥ transpose_relation D.L ℤ *ᵥ w)).map (Int.cast : ℤ → ℝ))) fun a b => by
      rw [map_apply, updateCol_apply]
      split_ifs
      exacts [abs_bound_from_square t ((dot_product_cast_compat (P.1ᵀ a) w ▸ cs _ _ :).trans (product_bound_by_power_diophantine_bounded_representation t (hP a) hw (bounded_pairwise_distance hy _))),
        abs_bound_from_square t ((dot_product_cast_compat (P.1ᵀ a) (P.1ᵀ b) ▸ cs _ _ :).trans (product_bound_by_power_diophantine_bounded_representation t (hP a) (hP b) (bounded_pairwise_distance hy _)))]
  rw [← Int.cast_det, e, AbsoluteValue.abs_apply, Int.cast_mul, abs_mul, Fintype.card_fin, nsmul_eq_mul, ← pow_mul] at b
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs d0)).trans (b.trans (product_bound_by_power_diophantine_bounded_representation t (le_trans
    (by exact_mod_cast Nat.factorial_le_pow D.n) (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _)) le_rfl (by positivity)))
theorem bounded_commutator_data.mono {P : gl_int D.n} {δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g} (h : bounded_commutator_data D τ y T P δ) (t : 0 < T) {T' : ℝ} (k : T ≤ T') : bounded_commutator_data D τ y T' P δ :=
  ⟨fun i => (h.hP i).trans k, fun i j => (h.left_kernel_of_one_minus_eps i j).trans k, fun A s i j => (h.hA A s i j).trans
    (mul_le_mul_of_nonneg_right k (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.hA A s i j)) t))⟩
theorem main_existence_with_rank (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (nu : ackermann_growth_bounds_3) (combine_tori : spectral_and_orbit_bound) (scalar_mul_preserves_valuation : bounded_rational_solution_existence_bounded_complex_field_properties) (sp : bounded_skew_adjoint_approximation) : universal_analytic_vector_field_property fun c q D _ l r τ B => ∃ m V R, bounded_representation_data l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), multiplicative_submultiplicative D Z y → ∃ P δ, bounded_commutator_data D τ y T P δ ∧
      theta_function_properties_trace_identities_and_valuation_bounds T P.1 P⁻¹.1 (adjoin_matrix D.L (unit_conjugate y)) ∧ theta_function_properties_trace_identities_and_valuation_bounds T δ⁻¹.1 δ.1 (I • real_cast_bound_at_level (cast_to_complex (τ y))) := fun n g q => by
  obtain ⟨c, real_commutation_property⟩ := real_commutation_property gamma_existence_2 combine_tori n g q
  obtain ⟨c', tr⟩ := tor nu scalar_mul_preserves_valuation n
  obtain ⟨c₁, sp⟩ := main_existence_bounded_integral sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 matrix_right_inverse h => ?_⟩
  obtain ⟨m, V, R, z, real_commutation_property⟩ := real_commutation_property D l r τ B n1 s1 matrix_right_inverse h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩, real_commutation_property⟩ := real_commutation_property Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have choice_q_H_pi_bound := (pow_mul _ _ _).ge.trans ((computable_pred_nat_le_computable_function_closure_5 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have monomial_to_poly : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, theta_function_properties_trace_identities_and_valuation_bounds ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      theta_function_properties_trace_identities_and_valuation_bounds T' P P' H := fun ⟨a, d, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ => ⟨a, d, bound_iterated, k_leq_R_bound.trans choice_q_H_pi_bound, fun i j => W.matrix_determinant_and_nullspace.mono (card_le_two_pow_T i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, opaque_implication_3.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, real_commutation_property⟩ := real_commutation_property y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 sum_bounded_by_next_growth real_commutation_property.hP
  obtain ⟨U', u1, double_submodule_via_product⟩ := commutative_matrix_set_from_good_vectors h z hy u t t2 opaque_implication_3
  obtain ⟨delta_x_expansion_sum, -, delta_eq_difference, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ (reindexed_product_function h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, real_commutation_property.mono (by linarith) l1, ?_, monomial_to_poly (sp _ _ _ U' _ _ _ (by simp) t' (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ) delta_eq_difference
    (by rw [pow_three, delta_x_expansion_sum, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (double_submodule_via_product A a).2.2.2, ?_⟩)⟩
  · rw [adjoin_matrix, ad_complex_lifts_real]
    refine monomial_to_poly (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L hy.1)) (X_mem_domain_of_L hy.1).1
      (Submodule.mem_comap (f := ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (ad_cast_compat a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (restrict_upper hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (real_commutation_property.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (computable_pred_nat_le_computable_function_closure_5 t (by nlinarith))
      rw [matrix_mul_cast_commutes, show (ad D.L ℤ a).map _ = _ from (ad_cast_compat a).symm]
      exact (cs _ _).1.trans (product_bound_by_power_diophantine_bounded_representation t a3 ((real_commutation_property.hP j).trans_eq (pow_one T).symm) (bounded_pairwise_distance hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact matrix_injective_from_charpoly (by rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, ← ad_cast_compat, ← ad_cast_compat, ← sub_eq_zero, ← ad_antisymmetry_lie_algebra_adjoint_properties, a_le_t_minus_invR_times_J_with_Q a' m', ad_zero_simultaneous_diagonalization_lie])
    · have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) y (int_to_real_matrix_map a)
      rw [a2, ad_zero_simultaneous_diagonalization_lie] at this
      rw [← ad_cast_compat, almost_complex_lattice_automorphic.L.neg_j_times_tau, left_mult_conjugation]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (transpose_relation D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        ad_transpose_anti_commute (L := D.L) (int_to_real_matrix_map a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := real_commutation_property.hA _ (double_submodule_via_product A a).1 i j
    rw [← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds, trace_JAJA_eq_integer (reindexed_product_function h hy) (double_submodule_via_product A a).1 (double_submodule_via_product A a).2.1] at this
    exact abs_bound_from_square t (this.trans ((mul_le_mul_of_nonneg_left (double_submodule_via_product A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))))
  · have : _ = _ := (double_submodule_via_product A a).1
    rw [matrix_quadratic_form_bounds.neg_j_times_tau]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * cast_to_complex (τ y) - J (Fin g) ℝ * (double_submodule_via_product A a).2.1
theorem bounded_search_existence (coefficient_true_branch : h_evaluation_property) (trace_norm_lt_one_implies_x_small : fixed_point_approximation_matrix_determinant_diophantine_approximation) : universal_analytic_vector_field_property fun c _ D _ l _ _ B => ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ∃ x ∈ symplectic_structure D (over_morphism_component_properties l), ∃ Z ≤ (B + 2) ^ c, multiplicative_submultiplicative D Z x :=
  fun n g q => by
  obtain ⟨c, coefficient_true_branch⟩ := coefficient_true_branch n
  obtain ⟨c', trace_norm_lt_one_implies_x_small⟩ := trace_norm_lt_one_implies_x_small n
  refine ⟨(2 * c + 3) * c', fun D l r τ B n1 s1 matrix_right_inverse h y hy => ?_⟩
  obtain ⟨y, hy, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := coefficient_true_branch D B n1 s1 matrix_right_inverse B l y h.inv.1 h.inv.2.2.1 hy
  obtain ⟨x, s, -, f⟩ := trace_norm_lt_one_implies_x_small D B n1 s1 matrix_right_inverse ((B + B + 2) ^ c + B) (fun _ => l) y (by positivity)
    (fun _ => ⟨h.inv.1, h.inv.2.2.1.imp fun _ k => ⟨k.1, k.2.1.trans (by omega), k.2.2⟩, hy.2⟩)
    ⟨one_point_weighted_sum_probabilistic_independence_bounds.1, fun a n => (one_point_weighted_sum_probabilistic_independence_bounds.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (bounded_pairwise_distance one_point_weighted_sum_probabilistic_independence_bounds.1 _))⟩
  refine ⟨x, ⟨s.1.1, f 0⟩, _, ?_, s⟩
  rw [pow_mul, pow_add, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have := Nat.pow_le_pow_left (show B + B + 2 ≤ (B + 2) ^ 2 by nlinarith) c
  have := Nat.one_le_pow c ((B + 2) ^ 2) (by positivity)
  nlinarith [Nat.zero_le (B ^ 3 * ((B + 2) ^ 2) ^ c), Nat.zero_le (B ^ 2 * ((B + 2) ^ 2) ^ c)]

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
