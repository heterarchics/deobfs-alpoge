import Proofs.block_diagonal_determinant_2
import Proofs.linear_combination_lift
import Proofs.adjoint_weight_decomp
import Proofs.integral_lifting_symplectic

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.S automorphic_transfer_framework.linear_map_determinant_properties augmented_filter_structure
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over triplet_structure anti_commutes_with_J tau_matrix extract_row_from_torus cast_to_complex)
open theta_series_lie_algebra (submodule_of_sub make_tuple is_product_function neighborhood_structure seminorm_axioms g_inverse_lipschitz real_cast_bound_at_level delta_i)
open automorphic_transfer_framework.ideal_saturation_main_theorems (definable_x matrix_inverse_pair)
open automorphic_transfer_framework.theta_operator_algebra (first_coord_increases lift_preserves_commutator)
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ x y : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) {A : sq_matrix n ℝ}

theorem inv_gamma_mul_eq_one : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem det_norm_identity (l : matrix_quadratic_form_bounds.inverse_sq_list) {τ τ' : triplet_structure g} (t : τ ∈ matrix_quadratic_form_bounds.symm_implies g) (t' : τ' ∈ matrix_quadratic_form_bounds.symm_implies g) {γ : matrix_over g ℝ} (d : γ.det ^ 2 = 1)
    (h : real_cast_bound_at_level γ * real_cast_bound_at_level (cast_to_complex τ') = real_cast_bound_at_level (cast_to_complex τ) * real_cast_bound_at_level γ) :
    ‖(tau_matrix τ * real_cast_bound_at_level γ * fromRows (1 : triplet_structure g) (0 : triplet_structure g)).det‖ ^ 2 * (τ'.map im).det = (τ.map im).det := by
  have c : ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, real_cast_bound_at_level (cast_to_complex τ) * extract_row_from_torus τ = I • extract_row_from_torus τ := fun τ t => (((l g).1 τ t).2.2.2.2 _).2 rfl
  have z : tau_matrix τ * real_cast_bound_at_level γ * extract_row_from_torus τ' = 0 := by
    have := symm_commutation_identity t.1 (antisymmetric_map ofRealHom ((l g).1 τ t).2.1)
    erw [c τ t, transpose_smul, Matrix.smul_mul, ← symm_adjugate_relation t.1] at this
    have k : tau_matrix τ * (real_cast_bound_at_level (cast_to_complex τ) * real_cast_bound_at_level γ) * extract_row_from_torus τ' = I • (tau_matrix τ * real_cast_bound_at_level γ * extract_row_from_torus τ') := by
      rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, c τ' t', Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
    erw [← Matrix.mul_assoc, this, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, neg_eq_iff_add_eq_zero, ← add_smul,
      ← two_mul] at k
    exact (smul_eq_zero.1 k).resolve_left inv_gamma_mul_eq_one
  generalize hm : tau_matrix τ * real_cast_bound_at_level γ * fromRows (1 : triplet_structure g) (0 : triplet_structure g) = m
  have e1 : tau_matrix τ * real_cast_bound_at_level γ = m * tau_matrix τ' := by
    rw [← fromCols_toCols (tau_matrix τ * real_cast_bound_at_level γ)] at z hm ⊢
    rw [extract_row_from_torus, fromCols_mul_fromRows, Matrix.mul_one] at z
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hm
    rw [tau_matrix.eq_1 τ', mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← hm, eq_neg_of_add_eq_zero_right z]
  have o : ∀ τ : triplet_structure g, (tau_matrix τ).map (starRingEnd ℂ) = tau_matrix (τ.map (starRingEnd ℂ)) := fun τ => by
    ext i (j | j) <;> simp [tau_matrix, one_apply]
  have e2 := congrArg (·.map (starRingEnd ℂ)) e1
  simp only [Matrix.map_mul, o, show (real_cast_bound_at_level γ).map (starRingEnd ℂ) = real_cast_bound_at_level γ from Matrix.ext fun _ _ => conj_ofReal _] at e2
  have dt : ∀ τ : triplet_structure g, (fromRows (tau_matrix τ) (tau_matrix (τ.map (starRingEnd ℂ)))).det = (2 * I) ^ g * (τ.map im).det := fun τ => by
    rw [tau_matrix, tau_matrix, fromRows_fromCols_eq_fromBlocks, det_fromBlocks_one₁₁, show _ - _ = (2 * I) • real_cast_bound_at_level (τ.map im) from
      Matrix.ext fun i j => by simp [real_cast_bound_at_level, Complex.ext_iff, ← two_mul], det_smul, Fintype.card_fin]
    exact congrArg _ (ofRealHom.map_det _).symm
  have g_inverse_lipschitz : fromRows (tau_matrix τ) (tau_matrix (τ.map (starRingEnd ℂ))) * real_cast_bound_at_level γ =
      fromBlocks m 0 0 (m.map (starRingEnd ℂ)) * fromRows (tau_matrix τ') (tau_matrix (τ'.map (starRingEnd ℂ))) := by
    rw [fromRows_mul, e1, e2, fromBlocks_mul_fromRows]; simp
  have eventually_property_c_at_top := congrArg (fun X => ‖det X‖) g_inverse_lipschitz
  simp only [det_mul, dt, det_fromBlocks_zero₂₁, norm_mul, norm_real, Real.norm_of_nonneg t.2.det_pos.le,
    Real.norm_of_nonneg t'.2.det_pos.le, show (real_cast_bound_at_level γ).det = γ.det from (ofRealHom.map_det _).symm,
    show (m.map (starRingEnd ℂ)).det = starRingEnd ℂ m.det from ((starRingEnd ℂ).map_det _).symm, norm_conj,
    show ‖γ.det‖ = 1 from (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, d, norm_one])] at eventually_property_c_at_top
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 (pow_ne_zero g inv_gamma_mul_eq_one)) (by linarith)

theorem matrix_star_commute {m : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : real_cast_bound_at_level X *ᵥ star x = star (real_cast_bound_at_level X *ᵥ x) := by ext; simp [real_cast_bound_at_level, mulVec, dotProduct]
theorem star_sum_identity (m : μ ∈ affine_set D μ₀) : poly_p D ℂ *ᵥ (μ + star μ) = -bounded_of_le ℂ D.w := by
  obtain ⟨y, v, s, h, boolean_component_weight, hs, o⟩ := connectedComponentIn_subset _ _ m
  have := (transform_action_identities h boolean_component_weight hs).1
  rw [← show μ = iterated_twist D y v s from o, ← map_idempotent_special_eigenspace_transform_2 ofRealHom] at this
  erw [mulVec_add, ← map_idempotent_special_eigenspace_transform_2 ofRealHom, matrix_star_commute, this]
  ext; simp [unit_conjugate, automorphic_transfer_framework.bounded_of_le]; ring
theorem kernel_preservation_bounded_height_polynomials_and_eigenform_existence (h₀ : μ₀ ∈ special_mu_set D) (h : preserves_structure D μ₀ A) (o : poly_p D ℂ *ᵥ y = 0) : poly_p D ℂ *ᵥ real_cast_bound_at_level A *ᵥ y = 0 := by
  have p := star_sum_identity (mem_connectedComponentIn h₀)
  have p' := star_sum_identity (stability_implies_eigenspace_preservation h (mem_connectedComponentIn h₀))
  rw [← matrix_star_commute, ← mulVec_add] at p'
  generalize μ₀ + star μ₀ = x at p p'
  have k : ∀ x z, poly_p D ℂ *ᵥ x = -bounded_of_le ℂ D.w → poly_p D ℂ *ᵥ ad D.L ℂ x *ᵥ z = 0 := fun x z p => by
    rw [(commutator_span x z).1, p, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, show ad D.L ℂ (bounded_of_le ℂ D.w) *ᵥ _ = _ from zero_ring_subsingleton z]; simp
  have d := c_vertex_element (D := D) (ad D.L ℂ x *ᵥ poly_q D ℂ *ᵥ y)
  rw [k _ _ p, (commutator_span x _).2.1, p, (e_operators_on_grade_one (identity_map_ofReal y)).1, (e_operators_on_grade_one (identity_map_ofReal y)).2.1, ad_negation_simultaneous_diagonalization_lie, neg_mulVec,
    show ad D.L ℂ (bounded_of_le ℂ D.w) *ᵥ _ = _ from identity_map_ofReal y, mulVec_zero] at d
  have s := add_mem (double_poly_map (D := D) (ad D.L ℂ x *ᵥ poly_q D ℂ *ᵥ y)) (double_poly_map y)
  rw [show y = lie_adjoint_and_bilinear_forms D ℂ *ᵥ ad D.L ℂ x *ᵥ poly_q D ℂ *ᵥ y + lie_adjoint_and_bilinear_forms D ℂ *ᵥ y - ad D.L ℂ x *ᵥ poly_q D ℂ *ᵥ y by
    linear_combination (norm := module) o - d - c_vertex_element (D := D) y, mulVec_sub, S.fixes_extends_to_complex h.2.2.1 s, (is_nilpotent_iff_complexified.1 h.2.1).commutator_x, mulVec_sub, k _ _ p',
      (e_operators_on_grade_two s).1, sub_zero]
theorem ring_hom_continuous : map_int_poly_to_rat ℂ e.α *ᵥ x = 0 ↔ poly_p D ℂ * ad D.L ℂ x = 0 :=
  ⟨fun h => matrix_eq_of_map_linear_eq fun φ => by
    rw [← base_change_from_Q_special_eigenspace_transform_2, map_mul_coe_commute, S.ad_map_linear_eq, (ideal_saturation_main_theorems.alpha_kernel_eq_projection_kernel e).1 (by rw [← map_mulVec_rational_matrix, h]; exact funext fun _ => map_zero φ), Matrix.map_zero _ (map_zero φ)],
  fun h => vec_eq_of_map_linear_eq_zero fun φ => by rw [map_mulVec_rational_matrix, ideal_saturation_main_theorems.alpha_kernel_eq_projection_kernel, ← S.ad_map_linear_eq, ← map_mul_coe_commute, base_change_from_Q_special_eigenspace_transform_2, h, Matrix.map_zero _ (map_zero φ)]⟩
theorem operator_factorization (x : vec_2 n ℂ) : map_int_poly_to_rat ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (map_int_poly_to_rat ℂ e.α *ᵥ x) * map_int_poly_to_rat ℂ e.α :=
  eigenvector_separation fun y => by simpa only [mulVec_mulVec] using theta_operator_algebra.scaled_commutator_identity e x y
theorem invertible_diagonalization (h₀ : μ₀ ∈ special_mu_set D) (h : preserves_structure D μ₀ A) : ∃ δ δ' : sq_matrix B.D.n ℂ, map_int_poly_to_rat ℂ e.α * real_cast_bound_at_level A = δ * map_int_poly_to_rat ℂ e.α ∧ δ * δ' = 1 ∧ parabolic_automorphism_structure B.D.L δ ∧ δᴴ = δᵀ := by
  obtain ⟨s, hs⟩ := ideal_saturation_main_theorems.main_result e
  replace hs : map_int_poly_to_rat ℂ e.α * map_int_poly_to_rat ℂ s = 1 := by rw [← matrix_map_rat_cast_mul, hs, matrix_map_rat_cast_one]
  obtain ⟨hm, i⟩ : parabolic_automorphism_structure D.L (real_cast_bound_at_level A) ∧ real_cast_bound_at_level A * real_cast_bound_at_level A⁻¹ = 1 := theta_operator_algebra.unitary_inverse_product h
  have al : map_int_poly_to_rat ℂ e.α * real_cast_bound_at_level A = map_int_poly_to_rat ℂ e.α * real_cast_bound_at_level A * map_int_poly_to_rat ℂ s * map_int_poly_to_rat ℂ e.α := eigenvector_separation fun v => by
    have := (ring_hom_continuous e).1 (show map_int_poly_to_rat ℂ e.α *ᵥ (v - map_int_poly_to_rat ℂ s *ᵥ map_int_poly_to_rat ℂ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, ring_hom_continuous, hm.ad_linear_expansion i]
    exact eigenvector_separation fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact kernel_preservation_bounded_height_polynomials_and_eigenform_existence h₀ h (by rw [mulVec_mulVec, this, zero_mulVec])
  refine ⟨_, map_int_poly_to_rat ℂ e.α * (real_cast_bound_at_level A⁻¹ * map_int_poly_to_rat ℂ s), al, ?_, fun y => ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← al, Matrix.mul_assoc, ← Matrix.mul_assoc (real_cast_bound_at_level A), i, Matrix.one_mul, hs]
  · have := operator_factorization e (map_int_poly_to_rat ℂ s *ᵥ y)
    rw [mulVec_mulVec, hs, one_mulVec] at this
    rw [← Matrix.mul_one (_ * ad _ _ y), ← hs, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ad _ _ y), ← this, ← Matrix.mul_assoc, ← al,
      Matrix.mul_assoc _ (real_cast_bound_at_level A), hm, ← Matrix.mul_assoc, operator_factorization]
    simp only [Matrix.mul_assoc, mulVec_mulVec]
  · ext; simp [mul_apply, map_int_poly_to_rat, real_cast_bound_at_level]

def orbit_embedding (x : vec_2 n ℂ) : is_product_function g r ℂ := of fun i j => (map_int_poly_to_rat ℂ (definable_x e j) *ᵥ x) i
theorem matrix_construction_matches {c a v S} (h : first_coord_increases e ℂ x = submodule_of_sub c a v S) : orbit_embedding e x = v := matrix_eq_of_map_linear_eq fun φ => Matrix.ext fun i j => by
  have := congrFun (map_mulVec_rational_matrix φ (definable_x e j) x) i
  rw [ideal_saturation_main_theorems.col_extract_matvec] at this
  exact this.trans ((congrFun₂ ((theta_operator_algebra.lift_commutes_with_additive_map e φ.toAddMonoidHom x).trans (theta_operator_algebra.lift_agrees_with_rho_on_rationals e _)) _ _).symm.trans (congrArg φ ((congrFun₂ h _ _).trans (linear_map_determinant_properties.inl_inr_extraction ..))))
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (regular_p_divisibility_factorization : ∀ {x}, poly_p D ℂ *ᵥ x = 0 → ∃ S, first_coord_increases e ℂ x = submodule_of_sub 0 0 (orbit_embedding e x) S)
include a regular_p_divisibility_factorization
theorem action_decomposition (m : μ ∈ affine_set D μ₀) (o : poly_p D ℂ *ᵥ x = 0) (j) :
    real_cast_bound_at_level (cast_to_complex (delta_i (e.σ μ).1)) *ᵥ map_int_poly_to_rat ℂ (definable_x e j) *ᵥ x = map_int_poly_to_rat ℂ (definable_x e j) *ᵥ ((2 * I) • ad D.L ℂ μ *ᵥ x + I • x) := by
  obtain ⟨S, h⟩ := regular_p_divisibility_factorization o
  have := (lift_preserves_commutator e ((2 * I) • μ) x).symm
  rw [map_smul, ← (theta_operator_algebra.scaled_y0 e m).2.2.2, (a.l.complex_conjugation_axioms_2 g r _ (theta_operator_algebra.scaled_y0 e m).1).2.2.1, h, ((a.l.seminorm_axioms_2 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2
    (show anti_commutes_with_J (real_cast_bound_at_level (cast_to_complex (delta_i (e.σ μ).1))) from antisymmetric_map ofRealHom ((a.G.f.complexification_tensor_lift g).1 _ (theta_operator_algebra.scaled_y0 e m).1.2).2.1) zero_is_symplectic, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec] at this
  funext i
  have := congrFun₂ (matrix_construction_matches e this.symm) i j
  simp only [Matrix.zero_mul, sub_zero, zero_smul, add_zero, Matrix.sub_apply, Matrix.smul_apply, orbit_embedding, of_apply, eq_sub_iff_add_eq] at this
  rw [mulVec_add, mulVec_smul _ I]
  exact this.symm
theorem inner_product_identity (o : poly_p D ℂ *ᵥ x = 0) (o' : poly_p D ℂ *ᵥ y = 0) (j) : (map_int_poly_to_rat ℂ (definable_x e j) *ᵥ x) ⬝ᵥ (-J (Fin g) ℂ) *ᵥ map_int_poly_to_rat ℂ (definable_x e j) *ᵥ y =
    2⁻¹ * first_coord_increases e ℂ (ad D.L ℂ x *ᵥ y) (g_inverse_lipschitz g r (.inr (.inl j))) (g_inverse_lipschitz g r (.inr (.inr j))) := by
  obtain ⟨S, h⟩ := regular_p_divisibility_factorization o
  obtain ⟨S', h'⟩ := regular_p_divisibility_factorization o'
  rw [lift_preserves_commutator, h, h', ((a.l.seminorm_axioms_2 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 zero_is_symplectic zero_is_symplectic, show submodule_of_sub _ _ _ _ _ _ = make_tuple (orbit_embedding e x) (orbit_embedding e y) j j by simp [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2],
    make_tuple, Matrix.sub_apply, ← transpose_apply ((orbit_embedding e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, Matrix.neg_apply]
  exact (show ∀ t : ℂ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _
theorem indicator_nnreal_module_map_teichmuller (h₀ : μ₀ ∈ special_mu_set D) (h : preserves_structure D μ₀ A) : ∃ γ : matrix_over g ℝ, γ.det ^ 2 = 1 ∧ (∀ x, poly_p D ℂ *ᵥ x = 0 → orbit_embedding e (real_cast_bound_at_level A *ᵥ x) = real_cast_bound_at_level γ * orbit_embedding e x) ∧
    ∀ μ ∈ affine_set D μ₀, real_cast_bound_at_level γ * real_cast_bound_at_level (cast_to_complex (delta_i (e.σ μ).1)) = real_cast_bound_at_level (cast_to_complex (delta_i (e.σ (real_cast_bound_at_level A *ᵥ μ)).1)) * real_cast_bound_at_level γ := by
  obtain ⟨F, hF⟩ := ideal_saturation_main_theorems.mul_inv_cancel_2 e a
  obtain ⟨γ, eγ⟩ : ∃ γ : matrix_over g ℝ, real_cast_bound_at_level γ = ∑ j, map_int_poly_to_rat ℂ (definable_x e j) * real_cast_bound_at_level A * map_int_poly_to_rat ℂ (F j) :=
    ⟨∑ j, map_int_poly_to_rat ℝ (definable_x e j) * A * map_int_poly_to_rat ℝ (F j), by ext; simp [real_cast_bound_at_level, map_int_poly_to_rat, mul_apply, Matrix.sum_apply]⟩
  have f1 : ∑ j, map_int_poly_to_rat ℂ (definable_x e j) * map_int_poly_to_rat ℂ (F j) = 1 := by
    simp only [← matrix_map_rat_cast_mul]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])
  have f2 : ∀ i j, map_int_poly_to_rat ℂ (F i) * map_int_poly_to_rat ℂ (definable_x e j) = if i = j then poly_q D ℂ else 0 := fun i j => by
    rw [← matrix_map_rat_cast_mul, hF.2.2]
    split_ifs
    exacts [base_change_from_Q_special_eigenspace_transform_3, Matrix.map_zero _ Rat.cast_zero]
  have l_fixes_vector_c : ∀ j v, map_int_poly_to_rat ℂ (F j) *ᵥ v ∈ G D ℂ 1 := fun j v => by
    rw [show F j = poly_q D ℚ * F j from eigenvector_separation fun v => by rw [← mulVec_mulVec, (e_operators_on_grade_one (hF.2.1 j v)).2.1], matrix_map_rat_cast_mul, base_change_from_Q_special_eigenspace_transform_3, ← mulVec_mulVec]
    exact identity_map_ofReal _
  have bracket_mul_vec_commute_phi : ∀ j, map_int_poly_to_rat ℂ (definable_x e j) * poly_q D ℂ = map_int_poly_to_rat ℂ (definable_x e j) := fun j => by rw [← base_change_from_Q_special_eigenspace_transform_3, ← matrix_map_rat_cast_mul, ideal_saturation_main_theorems.coordinate_projection_idempotent e a]
  have gc : ∀ j x, poly_p D ℂ *ᵥ x = 0 → real_cast_bound_at_level γ *ᵥ map_int_poly_to_rat ℂ (definable_x e j) *ᵥ x = map_int_poly_to_rat ℂ (definable_x e j) *ᵥ real_cast_bound_at_level A *ᵥ x := fun j x o => by
    conv_rhs => rw [← c_vertex_element (D := D) x, o, zero_add, mulVec_add, S.fixes_extends_to_complex h.2.2.1 (double_poly_map x), mulVec_add]
    rw [← bracket_mul_vec_commute_phi, ← mulVec_mulVec (lie_adjoint_and_bilinear_forms D ℂ *ᵥ x), (e_operators_on_grade_two (double_poly_map x)).2.1, mulVec_zero, add_zero, bracket_mul_vec_commute_phi, eγ, mulVec_mulVec, Matrix.sum_mul]
    rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, f2]
    exacts [by rw [if_pos rfl, mulVec_mulVec, mulVec_mulVec], by simp [o]]
  refine ⟨γ, ?_, fun x o => Matrix.ext fun i j => (congrFun (gc j x o) i).symm, fun μ m => eigenvector_separation fun v => ?_⟩
  swap
  · rw [← one_mulVec v, ← f1, sum_mulVec, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have o := (e_operators_on_grade_one (l_fixes_vector_c j v)).1
    simp only [← mulVec_mulVec]
    rw [action_decomposition e a regular_p_divisibility_factorization m o, gc _ _ o, action_decomposition e a regular_p_divisibility_factorization (stability_implies_eigenspace_preservation h m) (kernel_preservation_bounded_height_polynomials_and_eigenform_existence h₀ h o), gc _ _ (by
      rw [mulVec_add, mulVec_smul, mulVec_smul, (commutator_span _ _).1, o]; simp), mulVec_add (real_cast_bound_at_level A), mulVec_smul, mulVec_smul, (is_nilpotent_iff_complexified.1 h.2.1).commutator_x]
  have m := mem_connectedComponentIn h₀
  generalize hK : ∑ j, (definable_x e j * F j)ᵀ * -J (Fin g) ℚ * (definable_x e j * F j) = K
  have pd : (map_int_poly_to_rat ℝ K * cast_to_complex (delta_i (e.σ μ₀).1)).PosDef := by
    convert ideal_saturation_main_theorems.sum_congruence_posdef (ideal_saturation_main_theorems.neg_j_times_operator_posdef e a m) (E := fun j => map_int_poly_to_rat ℝ (definable_x e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show map_int_poly_to_rat ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change map_int_poly_to_rat ℝ _ * _ = _
    rw [matrix_map_rat_cast_mul _ (definable_x e j * F j), matrix_map_rat_cast_mul _ (-J _ ℚ), ideal_saturation_main_theorems.pseudo_inverse_transpose, mul_assoc, hF.realification_commutation_with_basis a h₀ m]
    simp only [mul_assoc]
  have kappa_injective : (map_int_poly_to_rat ℂ K).det ≠ 0 := by
    rw [← rational_matrix_map_compat ofRealHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ofReal_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ _).symm.trans_ne pd.det_pos.ne'))
  have matrix_right_inverse : (real_cast_bound_at_level γ)ᵀ * map_int_poly_to_rat ℂ K * real_cast_bound_at_level γ = map_int_poly_to_rat ℂ K := by
    rw [← hK, show map_int_poly_to_rat ℂ _ = _ from map_sum (Rat.castHom ℂ).mapMatrix _ _, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => matrix_bilinear_form_injective fun x y => ?_
    have o := fun x => (e_operators_on_grade_one (l_fixes_vector_c j x)).1
    have u : map_int_poly_to_rat ℂ (definable_x e j) * map_int_poly_to_rat ℂ (F j) * real_cast_bound_at_level γ = map_int_poly_to_rat ℂ (definable_x e j) * real_cast_bound_at_level A * map_int_poly_to_rat ℂ (F j) := by
      rw [eγ, Matrix.mul_assoc, Matrix.mul_sum]
      rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> simp only [← Matrix.mul_assoc (map_int_poly_to_rat ℂ (F j)), f2]
      exacts [by rw [if_pos trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, bracket_mul_vec_commute_phi], by simp [o.symm]]
    change _ ⬝ᵥ (_ * map_int_poly_to_rat ℂ _ * _) *ᵥ _ = _ ⬝ᵥ map_int_poly_to_rat ℂ _ *ᵥ _
    rw [matrix_map_rat_cast_mul _ (definable_x e j * F j), matrix_map_rat_cast_mul _ (-J _ ℚ), ideal_saturation_main_theorems.pseudo_inverse_transpose, show map_int_poly_to_rat ℂ (-J (Fin g) ℚ) = -map_int_poly_to_rat ℂ (J (Fin g) ℚ) from
      Matrix.ext fun _ _ => Rat.cast_neg _, ideal_saturation_main_theorems.J_scalar_extension, matrix_map_rat_cast_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (real_cast_bound_at_level γ), u]
    simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
    rw [inner_product_identity e a regular_p_divisibility_factorization (o _) (o _), inner_product_identity e a regular_p_divisibility_factorization (kernel_preservation_bounded_height_polynomials_and_eigenform_existence h₀ h (o _)) (kernel_preservation_bounded_height_polynomials_and_eigenform_existence h₀ h (o _)), ← (is_nilpotent_iff_complexified.1 h.2.1).commutator_x, S.fixes_extends_to_complex h.2.2.1 (ad_level_one_maps_to_level_two (l_fixes_vector_c j x) (l_fixes_vector_c j y))]
  replace matrix_right_inverse := congrArg det matrix_right_inverse
  rw [det_mul, det_mul, det_transpose, show (real_cast_bound_at_level γ).det = γ.det from (ofRealHom.map_det _).symm] at matrix_right_inverse
  exact_mod_cast mul_left_cancel₀ kappa_injective (show _ * (γ.det ^ 2 : ℂ) = _ * 1 by linear_combination matrix_right_inverse)
end diophantine_approximation_bounds_7.direct_sum_decomposition
