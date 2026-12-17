import Proofs.height_growth_bounded
import Proofs.orbit_map_structural_axioms
import Proofs.relatively_compact_range

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open Matrix Complex automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.compact_range_matrix_bounds
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition arc_relation_property structural_axioms)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {P Q M N A W g g' : Matrix κ κ ℂ}
theorem matrix_mul_right_cancel (h : A * P = Q) (X : Matrix κ κ ℂ) : A * (P * X) = Q * X := by rw [← mul_assoc, h]
def prod_X_sub_C (P M : Matrix κ κ ℂ) : Matrix κ κ ℂ := P * M * P + (1 - P)
theorem block_diagonal_map_mul (h : P * P = P) (M N : Matrix κ κ ℂ) : prod_X_sub_C P (M * P * N) = prod_X_sub_C P M * prod_X_sub_C P N := by
  simp only [prod_X_sub_C, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h, matrix_mul_right_cancel h, mul_one, one_mul]
  abel
theorem projector_transform_congruence (h : P * M * P = P * N * P) : prod_X_sub_C P M = prod_X_sub_C P N := by rw [prod_X_sub_C, h, prod_X_sub_C]
theorem projector_transform_identity (h : P * M * P = P) : prod_X_sub_C P M = 1 := by rw [prod_X_sub_C, h, add_sub_cancel]
theorem map_complement (h : A ^ 3 = -A) (e : A * W = (2 * I) • W ∨ W * A = (2 * I) • W) : W = 0 := by
  have : (2 * I) • (2 * I) • (2 * I) • W = -((2 * I) • W) := by
    rcases e with e | e
    · simpa only [pow_three, mul_assoc, e, Matrix.mul_smul, neg_mul] using congrArg (· * W) h
    · simpa only [pow_three, ← mul_assoc, e, Matrix.smul_mul, mul_neg] using congrArg (W * ·) h
  rw [smul_smul, smul_smul, eq_neg_iff_add_eq_zero, ← add_smul,
    show 2 * I * (2 * I) * (2 * I) + 2 * I = -6 * I by linear_combination 8 * I * I_mul_I] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
structure projector_pair_structure (P Q g : Matrix κ κ ℂ) : Prop where
  u : IsUnit g.det
  p : P * P = P
  q : Q * Q = Q
  a : Q * (g * P) = g * P
  b : P * (g⁻¹ * Q) = g⁻¹ * Q
theorem projector_pair_structure.det (h : projector_pair_structure P Q g) (e : P * g' * Q = P * g') (M : Matrix κ κ ℂ) :
    (prod_X_sub_C P (g' * M * g)).det = (prod_X_sub_C P (g' * g)).det * (prod_X_sub_C Q M).det := by
  have i := mul_nonsing_inv_cancel_left _ Q h.u
  have e1 : prod_X_sub_C P (g⁻¹ * Q * M * g) = 1 + g⁻¹ * Q * (Q * (M - 1) * (g * P)) := by
    simp only [prod_X_sub_C, mul_sub, sub_mul, ← mul_assoc, mul_one]
    rw [mul_assoc P g⁻¹, h.b, mul_assoc g⁻¹ Q Q, h.q, mul_assoc (g⁻¹ * Q) g P, mul_assoc g⁻¹ Q (g * P), h.a,
      nonsing_inv_mul_cancel_left _ _ h.u]
    abel
  have e2 : prod_X_sub_C Q M = 1 + Q * (M - 1) * (g * P) * (g⁻¹ * Q) := by
    rw [mul_assoc, mul_assoc g, h.b, i, prod_X_sub_C, mul_sub, sub_mul, mul_one, h.q]
    abel
  rw [e2, det_one_add_mul_comm, ← e1, ← det_mul, ← block_diagonal_map_mul h.p]
  refine congrArg _ (projector_transform_congruence ?_)
  rw [← mul_assoc (g' * g * P), ← mul_assoc (g' * g * P), mul_assoc (g' * g), h.b, mul_assoc g' g, i]
  simp only [← mul_assoc, e]
theorem projector_pair_structure.action_preserves_membership (h : projector_pair_structure P Q g) (e : P * g' * Q = P * g') : prod_X_sub_C P (g' * g) * (g⁻¹ * Q) = P * g' := by
  rw [prod_X_sub_C, add_mul, sub_mul, mul_assoc, h.b, one_mul, sub_self, add_zero, mul_assoc, mul_assoc,
    mul_nonsing_inv_cancel_left _ Q h.u, ← mul_assoc, e]
theorem projector_pair_structure.val_adjugate (h : projector_pair_structure P Q g) (e : P * g' * Q = P * g') :
    (prod_X_sub_C P (g' * g)).det • Q = g * (adjugate (prod_X_sub_C P (g' * g)) * (P * g')) := by
  have := h.action_preserves_membership e
  generalize prod_X_sub_C P (g' * g) = G at this ⊢
  rw [← this, ← mul_assoc G.adjugate, adjugate_mul, Matrix.smul_mul, one_mul, Matrix.mul_smul,
    mul_nonsing_inv_cancel_left _ Q h.u]
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {x y y' : vec_2 D.n ℝ} {g g' : sq_matrix D.n ℂ}

theorem ad_map_eq (y : vec_2 D.n ℝ) : D.embed_right_real y = map_ofReal_formula (ad D.L ℝ y) := by
  ext p q; simp [data_bundle_almost_complex_lattice_automorphic.embed_right_real, unit_conjugate, ad, Matrix.sum_apply]
theorem poly_from_coeffs_expand (y : vec_2 D.n ℝ) : D.filter_add_step y = probability_x (D.embed_right_real y) := by rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, probability_x, sq]; module
theorem scaled_y0 (h : y ∈ D.X) : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ h
theorem zero_mem_V : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem tuple_x (h : y ∈ D.X) : D.embed_right_real y ^ 3 = -D.embed_right_real y := by rw [ad_map_eq]; exact uniform_ball (scaled_y0 h)
theorem mul_eq_I_smul_galois_analytic_approximation_2 (h : y ∈ D.X) : D.embed_right_real y * D.filter_add_step y = I • D.filter_add_step y := by rw [poly_from_coeffs_expand]; exact left_inverse_when_cubic (tuple_x h)
theorem mul_eq_I_smul_galois_analytic_approximation_3 (h : y ∈ D.X) : D.filter_add_step y * D.embed_right_real y = I • D.filter_add_step y := by
  rw [← mul_eq_I_smul_galois_analytic_approximation_2 h, poly_from_coeffs_expand, probability_x]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
theorem eigenvector_action {W : sq_matrix D.n ℂ} (e : D.embed_right_real y * W = I • W) : D.filter_add_step y * W = W := by rw [poly_from_coeffs_expand]; exact applied_to_eigenvector e
theorem p_composition_eq_inter (h : y ∈ D.X) : D.filter_add_step y * D.filter_add_step y = D.filter_add_step y := eigenvector_action (mul_eq_I_smul_galois_analytic_approximation_2 h)
theorem ad_orthogonality (h : y ∈ D.X) {w : vec_2 D.n ℂ} (e : D.embed_right_real y *ᵥ w = I • w) : ad D.L ℂ w * D.filter_add_step y = 0 := map_complement (tuple_x h) (Or.inl (by
  have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (unit_conjugate y) w
  rw [← data_bundle_almost_complex_lattice_automorphic.embed_right_real, e, ad_eq_linear_map, map_smul, ← ad_eq_linear_map] at this
  rw [← mul_assoc, eq_add_of_sub_eq this.symm, add_mul, mul_assoc, mul_eq_I_smul_galois_analytic_approximation_2 h, Matrix.mul_smul, Matrix.smul_mul]
  module))
theorem mul_e2_eq_self (h : y ∈ D.X) {w : vec_2 D.n ℂ} (e : D.pm y *ᵥ w = w) : D.filter_add_step y * D.e2 w = D.filter_add_step y := by
  have c := tuple_x h
  rw [pow_three] at c
  have a : D.embed_right_real y * D.pm y = -I • D.pm y := by
    simp only [data_bundle_almost_complex_lattice_automorphic.pm, sq, Matrix.mul_smul, mul_sub, c]
    match_scalars
    · ring
    · linear_combination (2 : ℂ)⁻¹ * I_mul_I
  have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (unit_conjugate y) w
  rw [← data_bundle_almost_complex_lattice_automorphic.embed_right_real, show D.embed_right_real y *ᵥ w = -I • w by rw [← e, mulVec_mulVec, a, smul_mulVec], ad_eq_linear_map, map_smul, ← ad_eq_linear_map] at this
  have z : D.filter_add_step y * ad D.L ℂ w = 0 := map_complement (tuple_x h) (Or.inr (by
    rw [mul_assoc, eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 this), mul_sub, ← mul_assoc, mul_eq_I_smul_galois_analytic_approximation_3 h, Matrix.mul_smul,
      Matrix.smul_mul]
    module))
  rw [data_bundle_almost_complex_lattice_automorphic.e2, mul_add, mul_add, mul_one, sq, Matrix.mul_smul, ← mul_assoc, z, zero_mul, smul_zero, add_zero, add_zero]

theorem map_submodule_by_linear (hx : x ∈ D.X) (a : is_good_transform D g) (t : is_fixed_point_condition D g x y) : projector_pair_structure (D.filter_add_step x) (D.filter_add_step y) g := by
  obtain ⟨hy, e⟩ := t
  have s : D.embed_right_real y = ad D.L ℂ (unit_conjugate y - g *ᵥ unit_conjugate x) + ad D.L ℂ (g *ᵥ unit_conjugate x) := by
    rw [ad_eq_linear_map, ad_eq_linear_map, ← map_add, sub_add_cancel]; rfl
  generalize unit_conjugate y - g *ᵥ unit_conjugate x = w at e s
  have z := ad_orthogonality hy (w := w) (by rw [← e, mulVec_mulVec, mul_eq_I_smul_galois_analytic_approximation_2 hy, smul_mulVec])
  have b : D.embed_right_real x * (g⁻¹ * D.filter_add_step y) = I • (g⁻¹ * D.filter_add_step y) := by
    rw [← Matrix.mul_smul, ← mul_eq_I_smul_galois_analytic_approximation_2 hy, s, add_mul, z, zero_add, ← nonsing_inv_mul_cancel_left g (D.embed_right_real x * _) a.1,
      ← mul_assoc g, data_bundle_almost_complex_lattice_automorphic.embed_right_real, a.2, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1]
  have z' := ad_orthogonality hx (w := g⁻¹ *ᵥ w) (by rw [← e, mulVec_mulVec w g⁻¹, mulVec_mulVec, b, smul_mulVec])
  have c := a.2 (g⁻¹ *ᵥ w)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at c
  refine ⟨a.1, p_composition_eq_inter hx, p_composition_eq_inter hy, eigenvector_action ?_, eigenvector_action b⟩
  rw [← mul_assoc, s, add_mul, ← c, ← a.2, add_mul, mul_assoc, z', mul_zero, zero_add, mul_assoc, ← data_bundle_almost_complex_lattice_automorphic.embed_right_real, mul_eq_I_smul_galois_analytic_approximation_2 hx,
    Matrix.mul_smul]

variable (D) in
def digit_weighted_with_piecewise_gamma (M : sq_matrix D.n ℂ) : sq_matrix D.n ℂ := (transpose_relation D.L ℂ)⁻¹ * (Mᴴ * transpose_relation D.L ℂ)
theorem metric_det_is_unit : IsUnit (transpose_relation D.L ℂ).det := (M_nonsingular D.mem).isUnit
theorem mul_reverses_order (M N : sq_matrix D.n ℂ) : digit_weighted_with_piecewise_gamma D (M * N) = digit_weighted_with_piecewise_gamma D N * digit_weighted_with_piecewise_gamma D M := by
  simp only [digit_weighted_with_piecewise_gamma, conjTranspose_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ metric_det_is_unit]
theorem additive_zmod_telemetry_and_teichmuller_units (M N : sq_matrix D.n ℂ) : digit_weighted_with_piecewise_gamma D (M + N) = digit_weighted_with_piecewise_gamma D M + digit_weighted_with_piecewise_gamma D N := by simp only [digit_weighted_with_piecewise_gamma, conjTranspose_add, mul_add, add_mul]
theorem scaling_commutes_with_operator (c : ℂ) (M : sq_matrix D.n ℂ) : digit_weighted_with_piecewise_gamma D (c • M) = star c • digit_weighted_with_piecewise_gamma D M := by
  simp only [digit_weighted_with_piecewise_gamma, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
theorem neg_galois_analytic_approximation (M : sq_matrix D.n ℂ) : digit_weighted_with_piecewise_gamma D (-M) = -digit_weighted_with_piecewise_gamma D M := by simp only [digit_weighted_with_piecewise_gamma, conjTranspose_neg, mul_neg, neg_mul]
theorem conj_one_eq_one : digit_weighted_with_piecewise_gamma D 1 = 1 := by rw [digit_weighted_with_piecewise_gamma, conjTranspose_one, one_mul, nonsing_inv_mul _ metric_det_is_unit]
theorem conj_det_norm_eq (M : sq_matrix D.n ℂ) : ‖(digit_weighted_with_piecewise_gamma D M).det‖ = ‖M.det‖ := by
  rw [digit_weighted_with_piecewise_gamma, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ metric_det_is_unit, mul_one, det_conjTranspose, norm_star]
theorem conj_ad_eq_ad_neg_star (Z : vec_2 D.n ℂ) : digit_weighted_with_piecewise_gamma D (ad D.L ℂ Z) = ad D.L ℂ (-star Z) := by
  have e : (ad D.L ℂ Z)ᴴ = (ad D.L ℂ (star Z))ᵀ := by ext p q; simp [ad, Matrix.sum_apply]
  rw [digit_weighted_with_piecewise_gamma, e, eq_neg_of_add_eq_zero_left (ad_antisymmetry_simultaneous_diagonalization_lie (L := D.L) (star Z)), mul_neg, nonsing_inv_mul_cancel_left _ _ metric_det_is_unit, ad_eq_linear_map, ad_eq_linear_map, map_neg]
theorem star_eq_self_x (y : vec_2 D.n ℝ) : star (unit_conjugate y) = unit_conjugate y := funext fun _ => conj_ofReal _
theorem conj_diag_real_eq_self (y : vec_2 D.n ℝ) : digit_weighted_with_piecewise_gamma D (D.filter_add_step y) = D.filter_add_step y := by
  have e : digit_weighted_with_piecewise_gamma D (D.embed_right_real y) = -D.embed_right_real y := by rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, conj_ad_eq_ad_neg_star, star_eq_self_x, ad_eq_linear_map, map_neg, ad_eq_linear_map]
  simp [data_bundle_almost_complex_lattice_automorphic.filter_add_step, sq, neg_galois_analytic_approximation, scaling_commutes_with_operator, additive_zmod_telemetry_and_teichmuller_units, mul_reverses_order, e]
theorem conj_e2_equals_e2_neg_star (Z : vec_2 D.n ℂ) : digit_weighted_with_piecewise_gamma D (D.e2 Z) = D.e2 (-star Z) := by
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, sq, additive_zmod_telemetry_and_teichmuller_units, scaling_commutes_with_operator, mul_reverses_order, conj_one_eq_one, conj_ad_eq_ad_neg_star, star_inv₀, star_ofNat]
theorem det_norm_conj_diag_product (y : vec_2 D.n ℝ) (M : sq_matrix D.n ℂ) : ‖(prod_X_sub_C (D.filter_add_step y) (digit_weighted_with_piecewise_gamma D M)).det‖ = ‖(prod_X_sub_C (D.filter_add_step y) M).det‖ := by
  rw [← conj_det_norm_eq (prod_X_sub_C _ M)]
  simp only [prod_X_sub_C, sub_eq_add_neg, additive_zmod_telemetry_and_teichmuller_units, mul_reverses_order, neg_galois_analytic_approximation, conj_one_eq_one, conj_diag_real_eq_self, mul_assoc]
theorem projector_pair_structure.digit_weighted_with_piecewise_gamma (h : projector_pair_structure (D.filter_add_step x) (D.filter_add_step y) g) : D.filter_add_step x * digit_weighted_with_piecewise_gamma D g * D.filter_add_step y = D.filter_add_step x * digit_weighted_with_piecewise_gamma D g := by
  simpa only [mul_reverses_order, conj_diag_real_eq_self] using congrArg (P.digit_weighted_with_piecewise_gamma D) h.a

variable (D) in
abbrev E (y : vec_2 D.n ℝ) : sq_matrix D.n ℂ := D.e2 (D.co D.y₀ y)
theorem shift_identity_analytic_inverse_branch (g : sq_matrix D.n ℂ) (y : vec_2 D.n ℝ) : D.twisted_determinant g y = (prod_X_sub_C (D.filter_add_step D.y₀) (g * E D y)).det := by
  rw [prod_X_sub_C, ← mul_assoc]; rfl
theorem iterated_sum_expansion (y : vec_2 D.n ℝ) : inner_product_of_Z_up D y = ‖(prod_X_sub_C (D.filter_add_step D.y₀) (digit_weighted_with_piecewise_gamma D (E D y) * E D y)).det‖ := by
  rw [← shift_identity_analytic_inverse_branch, conj_e2_equals_e2_neg_star]; rfl
theorem gamma_decomposition_galois_analytic_approximation {γ : gl_int D.n} (h : preserves_structure D.L D.y₀ γ) : is_good_transform D (integer_cast_bound_at_level D γ) ∧ digit_weighted_with_piecewise_gamma D (integer_cast_bound_at_level D γ) * integer_cast_bound_at_level D γ = 1 ∧
    ∀ y ∈ D.X, is_fixed_point_condition D (integer_cast_bound_at_level D γ) y (multiplicative_action_instance γ y) := by
  refine ⟨⟨isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv γ).1, ad_int_equivariance h⟩, ?_, fun y hy => ⟨h.2.subset ⟨y, hy, rfl⟩, ?_⟩⟩
  · rw [digit_weighted_with_piecewise_gamma, show (integer_cast_bound_at_level D γ)ᴴ = (gl_int_to_matrix_R ℂ γ)ᵀ from Matrix.ext fun _ _ => star_intCast _, mul_assoc]
    exact (congrArg _ (M_invariant_under_int_symplectic h)).trans (nonsing_inv_mul _ metric_det_is_unit)
  · rw [show unit_conjugate (multiplicative_action_instance γ y) = integer_cast_bound_at_level D γ *ᵥ unit_conjugate y from funext fun i => by simp [unit_conjugate, multiplicative_action_instance, integer_cast_bound_at_level, mulVec, dotProduct], sub_self,
      mulVec_zero]

variable (ch : arc_relation_property) (property_N : structural_axioms)
include ch property_N
theorem p_adic_lift_bound (hy : y ∈ D.X) : is_good_transform D (E D y) ∧ is_fixed_point_condition D (E D y) D.y₀ y ∧ D.filter_add_step D.y₀ * E D y = D.filter_add_step D.y₀ :=
  have h := ((ch D).1 _ zero_mem_V).2 y hy
  ⟨(property_N D).1 _ (((property_N D).2.2 _ zero_mem_V).2.1 _ h.1), h.2.1, mul_e2_eq_self zero_mem_V h.1⟩
theorem E_relates_diag_y0_diag_y (hy : y ∈ D.X) : projector_pair_structure (D.filter_add_step D.y₀) (D.filter_add_step y) (E D y) := map_submodule_by_linear zero_mem_V (p_adic_lift_bound ch property_N hy).1 (p_adic_lift_bound ch property_N hy).2.1
theorem of_symm_c (hy : y ∈ D.X) : D.filter_add_step D.y₀ * D.filter_add_step y = (E D y)⁻¹ * D.filter_add_step y := by
  rw [← (E_relates_diag_y0_diag_y ch property_N hy).b, ← matrix_mul_right_cancel (p_adic_lift_bound ch property_N hy).2.2 (_ * _), mul_nonsing_inv_cancel_left _ _ (E_relates_diag_y0_diag_y ch property_N hy).u]
theorem E_diag_sandwich_identity (hy : y ∈ D.X) (a : is_good_transform D g) (t : is_fixed_point_condition D g y y') :
    g * E D y * D.filter_add_step D.y₀ = E D y' * D.filter_add_step D.y₀ * (g * E D y) * D.filter_add_step D.y₀ := by
  have e : D.filter_add_step y' * (g * E D y * D.filter_add_step D.y₀) = g * E D y * D.filter_add_step D.y₀ := by
    rw [mul_assoc, ← (E_relates_diag_y0_diag_y ch property_N hy).a, ← mul_assoc g, matrix_mul_right_cancel (map_submodule_by_linear hy a t).a]
  rw [mul_assoc _ (g * E D y), ← e, ← mul_assoc (_ * D.filter_add_step D.y₀), mul_assoc (E D y'), of_symm_c ch property_N t.1,
    mul_nonsing_inv_cancel_left _ _ (E_relates_diag_y0_diag_y ch property_N t.1).u]
theorem cocycle_multiplicativity (hy : y ∈ D.X) (a : is_good_transform D g) (t : is_fixed_point_condition D g y y') (g' : sq_matrix D.n ℂ) :
    D.twisted_determinant (g' * g) y = D.twisted_determinant g' y' * D.twisted_determinant g y := by
  rw [shift_identity_analytic_inverse_branch, shift_identity_analytic_inverse_branch, shift_identity_analytic_inverse_branch, ← det_mul, ← block_diagonal_map_mul (p_composition_eq_inter zero_mem_V)]
  refine congrArg _ (projector_transform_congruence ?_)
  simpa only [mul_assoc] using congrArg (D.filter_add_step D.y₀ * g' * ·) (E_diag_sandwich_identity ch property_N hy a t)
theorem norm_differential_composition_bound (hy : y ∈ D.X) (a : is_good_transform D g) (t : is_fixed_point_condition D g y y') :
    ‖D.twisted_determinant (digit_weighted_with_piecewise_gamma D (E D y) * digit_weighted_with_piecewise_gamma D g * g) y‖ = inner_product_of_Z_up D y' * ‖D.twisted_determinant g y‖ ^ 2 := by
  have e := congrArg (digit_weighted_with_piecewise_gamma D) (E_diag_sandwich_identity ch property_N hy a t)
  rw [mul_reverses_order _ (D.filter_add_step _), mul_reverses_order _ (D.filter_add_step _), mul_reverses_order (_ * D.filter_add_step _), mul_reverses_order _ (D.filter_add_step _), conj_diag_real_eq_self] at e
  rw [cocycle_multiplicativity ch property_N hy a t, norm_mul, sq, ← mul_assoc, iterated_sum_expansion, shift_identity_analytic_inverse_branch g y, shift_identity_analytic_inverse_branch, ← mul_reverses_order]
  congr 1
  rw [← det_norm_conj_diag_product _ (g * E D y), mul_comm, ← norm_mul, ← det_mul, ← block_diagonal_map_mul (p_composition_eq_inter zero_mem_V)]
  refine congrArg _ (congrArg _ (projector_transform_congruence ?_))
  simpa only [mul_assoc] using congrArg (· * E D y' * D.filter_add_step D.y₀) e
theorem jacobian_determinant_norm_one (hy : y ∈ D.X) : inner_product_of_Z_up D y * ‖(prod_X_sub_C (D.filter_add_step D.y₀) (D.filter_add_step y)).det‖ = 1 := by
  have e := congrArg (digit_weighted_with_piecewise_gamma D) (p_adic_lift_bound ch property_N hy).2.2
  have i := (E_relates_diag_y0_diag_y ch property_N hy).action_preserves_membership (E_relates_diag_y0_diag_y ch property_N hy).digit_weighted_with_piecewise_gamma
  rw [mul_reverses_order, conj_diag_real_eq_self] at e
  rw [← of_symm_c ch property_N hy, prod_X_sub_C, add_mul, sub_mul, matrix_mul_right_cancel (p_composition_eq_inter zero_mem_V), one_mul, sub_self, add_zero, mul_assoc, matrix_mul_right_cancel (p_composition_eq_inter zero_mem_V)] at i
  rw [iterated_sum_expansion, ← norm_mul, ← det_mul, ← block_diagonal_map_mul (p_composition_eq_inter zero_mem_V), projector_transform_identity, det_one, norm_one]
  rw [mul_assoc (_ * E D y), ← mul_assoc (D.filter_add_step _), i, mul_assoc, e, p_composition_eq_inter zero_mem_V]
theorem positive_galois_analytic_approximation (hy : y ∈ D.X) : 0 < inner_product_of_Z_up D y :=
  (norm_nonneg _).lt_of_ne' (left_ne_zero_of_mul ((jacobian_determinant_norm_one ch property_N hy).trans_ne one_ne_zero))
theorem GL_action_preserves_gram_matrix {γ : gl_int D.n} (h : preserves_structure D.L D.y₀ γ) (hy : y ∈ D.X) :
    inner_product_of_Z_up D (multiplicative_action_instance γ y) * ‖D.twisted_determinant (integer_cast_bound_at_level D γ) y‖ ^ 2 = inner_product_of_Z_up D y := by
  rw [← norm_differential_composition_bound ch property_N hy (gamma_decomposition_galois_analytic_approximation h).1 ((gamma_decomposition_galois_analytic_approximation h).2.2 y hy), mul_assoc, (gamma_decomposition_galois_analytic_approximation h).2.1, mul_one, shift_identity_analytic_inverse_branch, iterated_sum_expansion]

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
