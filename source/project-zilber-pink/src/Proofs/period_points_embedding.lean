import Proofs.automorphic_forms_approximation
import Proofs.relatively_compact_range
import Proofs.analytic_matrix_ops
import Proofs.analytic_separate_diff

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open Matrix Complex Set Filter Topology automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.gram_matrix_invariance
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level shift_le_out)
open automorphic_forms_lie_algebra.compact_range_matrix_bounds (probability_x map_ofReal_formula left_inverse_when_cubic applied_to_eigenvector adjoint_invariance_under equals_gram_projection ad_L_anticommutes_with uniform_ball is_hermitian det_nonzero_one_point)
open automorphic_forms_lie_algebra.complex_structure_analytic_matrices (matrix_entrywise_analytic_complex_structure_analytic_matrices independent_evaluations_bound eigenvector_separation two_I_squared_is_neg_four)
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {ξ : vec_2 D.n ℂ}

theorem scaled_y0 (h : y ∈ D.X) : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ h
theorem lift_to_extended_index (D : data_bundle_almost_complex_lattice_automorphic) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem ad_map_eq (y : vec_2 D.n ℝ) : map_ofReal_formula (ad D.L ℝ y) = D.embed_right_real y := ad_map_ofReal_compat y
theorem poly_from_coeffs_expand (y : vec_2 D.n ℝ) : D.filter_add_step y = probability_x (D.embed_right_real y) := by
  rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, probability_x, sq]
  module
theorem mulVec_2 (y b : vec_2 D.n ℝ) : D.embed_right_real y *ᵥ unit_conjugate b = unit_conjugate (ad D.L ℝ y *ᵥ b) := funext fun i => by
  rw [← ad_map_eq]
  simp [unit_conjugate, mulVec, dotProduct]
theorem orthogonal_projection {k : ℕ} (hk : k = good_dim D.L y) (h : y ∈ special_mu_set D.L) {B : Matrix (Fin D.n) (Fin k) ℂ} (e : map_ofReal_formula (ad D.L ℝ y) * B = I • B)
    (r : B.rank = k) : D.filter_add_step y = B * ((Bᴴ * transpose_relation D.L ℂ * B)⁻¹ * (Bᴴ * transpose_relation D.L ℂ)) := by
  subst hk
  rw [poly_from_coeffs_expand, ← ad_map_eq]
  exact equals_gram_projection (B := B) ⟨mem_connectedComponentIn h, e, r⟩
theorem at_J0_eq_one (hc : Lie.main_structural_properties) (h : y ∈ D.X) : good_dim D.L D.y₀ = good_dim D.L y := by
  obtain ⟨Y, -, ⟨u, a⟩, e⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y h
  have u' := (isUnit_iff_isUnit_det _).1 u
  rw [good_dim, good_dim, ← rank_mul_eq_right_of_isUnit_det _ _ u', a, ← e, rank_mul_eq_left_of_isUnit_det _ _ u']
theorem eigenvector_pp {b : vec_2 D.n ℝ} (h : b ∈ Lie.pp D.L y) : D.embed_right_real y *ᵥ Lie.evaluated_family_in_kernel D.L y b = -I • Lie.evaluated_family_in_kernel D.L y b := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := h
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  rw [Lie.evaluated_family_in_kernel, Lie.commutator_x, mulVec_add, mulVec_smul, mulVec_2, mulVec_2, e, show unit_conjugate (-b) = -unit_conjugate b from funext fun _ => ofReal_neg _]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem metric_adjoint_anticommutation (x v : vec_2 D.n ℂ) : v ᵥ* transpose_relation D.L ℂ ᵥ* ad D.L ℂ x = -((ad D.L ℂ x *ᵥ v) ᵥ* transpose_relation D.L ℂ) := by
  rw [vecMul_vecMul, eq_neg_of_add_eq_zero_right (ad_antisymmetry_simultaneous_diagonalization_lie x), vecMul_neg, ← vecMul_vecMul, vecMul_transpose]
theorem e2_hermitian_conjugate (ξ : vec_2 D.n ℂ) : (D.e2 ξ)ᴴ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * D.e2 (-star ξ) := by
  have a : (ad D.L ℂ ξ)ᴴ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * ad D.L ℂ (-star ξ) := by
    rw [show (ad D.L ℂ ξ)ᴴ = -(ad D.L ℂ (-star ξ))ᵀ from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply], neg_mul]
    exact neg_eq_of_add_eq_zero_right (ad_antisymmetry_simultaneous_diagonalization_lie _)
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, sq, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, add_mul, mul_add,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, a, star_inv₀, star_ofNat]
  rw [← mul_assoc, a, mul_assoc]
theorem analytic_matrix_coefficient (ξ : vec_2 D.n ℂ) : matrix_entrywise_analytic_complex_structure_analytic_matrices D.e2 ξ := by
  have a : matrix_entrywise_analytic_complex_structure_analytic_matrices (ad D.L ℂ) ξ := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).analyticAt ξ).mul analyticAt_const
  unfold data_bundle_almost_complex_lattice_automorphic.e2
  simpa only [← sq] using ((matrix_entrywise_analytic_complex_structure_analytic_matrices.const 1).add a).add (matrix_entrywise_analytic_complex_structure_analytic_matrices.smul 2⁻¹ (a.mul a))
theorem hom_decomposition_identity {k : Type} {B : Matrix (Fin D.n) k ℂ} (w : D.embed_right_real y *ᵥ ξ = -I • ξ) (e : D.embed_right_real y * B = I • B) :
    D.filter_add_step y * (D.e2 ξ * B) = B ∧ unit_conjugate y ᵥ* transpose_relation D.L ℂ ᵥ* (D.e2 ξ * B) = -I • ξ ᵥ* transpose_relation D.L ℂ ᵥ* B := by
  have c : D.embed_right_real y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.embed_right_real y + -I • ad D.L ℂ ξ := by
    rw [← sub_eq_iff_eq_add', data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← ad_antisymmetry_lie_algebra_adjoint_properties, ← data_bundle_almost_complex_lattice_automorphic.embed_right_real, w, ad_eq_linear_map, map_smul, ad_eq_linear_map]
  have c1 : D.embed_right_real y * (ad D.L ℂ ξ * B) = 0 := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul]
    module
  have c2 : D.embed_right_real y * (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) = -I • (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, c1, Matrix.mul_zero, zero_add, Matrix.smul_mul]
  have r : unit_conjugate y ᵥ* transpose_relation D.L ℂ ᵥ* D.embed_right_real y = 0 := by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, metric_adjoint_anticommutation, show ad D.L ℂ (unit_conjugate y) *ᵥ unit_conjugate y = 0 from funext fun i =>
      CharZero.eq_neg_self_iff.1 (congrFun (ad_antisymmetric_simultaneous_diagonalization_lie (unit_conjugate y) (unit_conjugate y)) i), zero_vecMul, neg_zero]
  have z : ∀ (Z : Matrix (Fin D.n) k ℂ) (s : ℂ), s ≠ 0 → D.embed_right_real y * Z = s • Z → unit_conjugate y ᵥ* transpose_relation D.L ℂ ᵥ* Z = 0 :=
    fun Z s s0 h => (smul_eq_zero_iff_right s0).1 (by rw [← vecMul_smul, ← h, ← vecMul_vecMul, r, zero_vecMul])
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  constructor
  · simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, sq, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, e, c1, c2, Matrix.mul_zero]
    match_scalars
    · linear_combination -I_mul_I
    · ring
  · rw [vecMul_add, vecMul_add, vecMul_smul, z _ _ I_ne_zero e, z _ _ (neg_ne_zero.2 I_ne_zero) c2, smul_zero, add_zero,
      zero_add, ← vecMul_vecMul, metric_adjoint_anticommutation, ad_antisymmetric_simultaneous_diagonalization_lie, neg_vecMul, neg_vecMul, neg_vecMul, neg_neg, ← data_bundle_almost_complex_lattice_automorphic.embed_right_real, w,
      smul_vecMul, smul_vecMul]

theorem congruence_lift_step : lie_hypotheses_imply_frame := fun hc co D => by
  obtain ⟨B, C₀, tuple_x, hB⟩ := independent_evaluations_bound D.mem
  have e0 : D.embed_right_real D.y₀ * B = I • B := eigenvector_separation fun v => by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hB _).2 ⟨v, rfl⟩
  have f_i_nonzero : matrix_factorization_of_submodule D.L D.y₀ D.y₀ B := ⟨lift_to_extended_index D, (congrArg (· * B) (ad_map_eq _)).trans e0, le_antisymm (rank_le_width B)
    (le_trans (by rw [tuple_x, rank_one, Fintype.card_fin]) (rank_mul_le_right C₀ B))⟩
  have g_at_base : (Bᴴ * transpose_relation D.L ℂ * B).det ≠ 0 := automorphic_forms_lie_algebra.compact_range_matrix_bounds.inner_product_of_Z_up f_i_nonzero
  have s0 := orthogonal_projection rfl D.mem (B := B) f_i_nonzero.2.1 f_i_nonzero.2.2
  have i0 := mul_nonsing_inv_cancel_left _ (Bᴴ * transpose_relation D.L ℂ) g_at_base.isUnit
  have i_two_ge_one := nonsing_inv_mul _ g_at_base.isUnit
  have s1 : D.filter_add_step D.y₀ = B * ((Bᴴ * transpose_relation D.L ℂ * B)⁻¹ * Bᴴ) * transpose_relation D.L ℂ := by simp only [s0, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc] at i_two_ge_one
  generalize (Bᴴ * transpose_relation D.L ℂ * B)⁻¹ * (Bᴴ * transpose_relation D.L ℂ) = C at s0 i0 i_two_ge_one
  generalize (Bᴴ * transpose_relation D.L ℂ * B)⁻¹ * Bᴴ = H at s1
  have algebraic_extension_formally_etale : ∀ y, special_theta_set D B y = D.e2 (D.co D.y₀ y) * B := fun _ => rfl
  have twisted_determinant : ∀ (g : sq_matrix D.n ℂ) y, (C * (g * special_theta_set D B y)).det = D.twisted_determinant g y := fun g y => by
    have := det_one_add_mul_comm B ((C * (g * special_theta_set D B y) - 1) * C)
    rw [Matrix.mul_assoc _ C, i_two_ge_one, Matrix.mul_one, add_sub_cancel] at this
    rw [← this, data_bundle_almost_complex_lattice_automorphic.twisted_determinant, s0, algebraic_extension_formally_etale]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    congr 1
    abel
  refine ⟨B, fun F => I • unit_conjugate D.y₀ ᵥ* transpose_relation D.L ℂ ᵥ* (of F * (C * of F)⁻¹ * H), fun F => (C * of F).det, _,
    norm_pos_iff.2 g_at_base, fun F => ?_, ⟨C, fun _ => rfl⟩, fun y hy => ?_⟩
  · have a := (matrix_entrywise_analytic_complex_structure_analytic_matrices.const C).mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.identity_is_polynomial_growth F)
    exact ⟨a.det, fun d => AnalyticAt.pi fun i => analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      (analyticAt_const (v := (unit_conjugate D.y₀ ᵥ* transpose_relation D.L ℂ) k)).mul ((((matrix_entrywise_analytic_complex_structure_analytic_matrices.identity_is_polynomial_growth F).mul (a.action_preserves_membership d)).mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.const H)) k i))⟩
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  have c1 := ((co D _ (lift_to_extended_index D)).2.2 b hb).1
  have w := eigenvector_pp hb.1
  have f1 := ((hc _ D.L _ D.mem).2.2.2.2.2.2 b hb).2.1 B f_i_nonzero
  rw [← c1] at w f1
  generalize Lie.epsilon_lift D.L D.y₀ b = y at hy w f1
  clear hb c1 hB tuple_x
  replace f1 : matrix_factorization_of_submodule D.L D.y₀ y (special_theta_set D B y) := f1
  obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := hom_decomposition_identity w e0
  have c2 : C * special_theta_set D B y = 1 := by
    have := congrArg (C * ·) w_of_EE_identity
    simp only [s0, ← Matrix.mul_assoc C, i_two_ge_one, Matrix.one_mul] at this
    rw [algebraic_extension_formally_etale, ← Matrix.mul_assoc]
    exact this
  have g1 : ((special_theta_set D B y)ᴴ * transpose_relation D.L ℂ * special_theta_set D B y).det ≠ 0 := automorphic_forms_lie_algebra.compact_range_matrix_bounds.inner_product_of_Z_up f1
  have s2 := orthogonal_projection (at_J0_eq_one hc hy) (scaled_y0 hy) (B := special_theta_set D B y) f1.2.1 f1.2.2
  have k : ∀ F : Matrix (Fin D.n) (Fin (good_dim D.L D.y₀)) ℂ, D.filter_add_step y * F = special_theta_set D B y * (C * (D.filter_add_step y * F)) := fun F => by
    obtain ⟨Z, z⟩ : ∃ Z, D.filter_add_step y * F = special_theta_set D B y * Z := ⟨_, (congrArg (· * F) s2).trans (Matrix.mul_assoc _ _ _)⟩
    rw [z, ← Matrix.mul_assoc C, c2, Matrix.one_mul]
  have g2 : ((special_theta_set D B y)ᴴ * transpose_relation D.L ℂ * special_theta_set D B y).det = (Bᴴ * transpose_relation D.L ℂ * B).det * D.twisted_determinant (D.e2 (-star (D.co D.y₀ y))) y := by
    rw [← twisted_determinant, ← det_mul, ← Matrix.mul_assoc _ C, i0, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ, ← e2_hermitian_conjugate, ← Matrix.mul_assoc,
      ← conjTranspose_mul]
    rfl
  have eta2_over_eta3_cubed : ((special_theta_set D B y)ᴴ * transpose_relation D.L ℂ * special_theta_set D B y).det * (C * (D.filter_add_step y * B)).det = star (Bᴴ * transpose_relation D.L ℂ * B).det := by
    rw [← det_mul, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc, poly_from_coeffs_expand, ← ad_map_eq, adjoint_invariance_under (B := special_theta_set D B y) (ad_L_anticommutes_with y) f1.2.1,
      ← det_conjTranspose,
      ← Matrix.mul_one (Bᴴ * _ * B), ← c2, ← Matrix.mul_assoc, i0]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, is_hermitian, Matrix.mul_assoc]
  refine ⟨f1, (congrArg (matrix_factorization_of_submodule D.L D.y₀ y) (k B)).mpr (invertible_matrix_preserves_form f1 (right_ne_zero_of_mul
    (eta2_over_eta3_cubed.trans_ne (star_ne_zero.2 g_at_base)))), ?_, (congrArg _ g2).trans (norm_mul _ _), fun g => twisted_determinant g y, fun F f => ?_⟩
  · have := congrArg norm eta2_over_eta3_cubed
    rw [g2, norm_mul, norm_mul, norm_star, mul_assoc, mul_eq_left₀ (norm_ne_zero_iff.2 g_at_base), mul_comm] at this
    exact this
  have matrix_right_inverse := k (of F)
  rw [poly_from_coeffs_expand, ← ad_map_eq, applied_to_eigenvector (D := map_ofReal_formula _) f.2.1] at matrix_right_inverse
  clear k g1 g2 eta2_over_eta3_cubed s2 c2 w_of_EE_identity twisted_determinant i0 i_two_ge_one s0 g_at_base f_i_nonzero e0 f1
  have d : (C * of F).det ≠ 0 := det_nonzero_one_point (le_antisymm (rank_le_card_width _) (by
    rw [Fintype.card_fin]
    exact (f.2.2.symm.trans (congrArg rank matrix_right_inverse)).trans_le (rank_mul_le_right _ _)))
  refine ⟨?_, _, d, matrix_right_inverse, rfl⟩
  have matrix_left_inverse : of F * (C * of F)⁻¹ = D.e2 (D.co D.y₀ y) * B := (congrArg (· * _) matrix_right_inverse).trans
    (mul_nonsing_inv_cancel_right _ _ d.isUnit)
  have unit_shift_lemma : D.co D.y₀ y ᵥ* transpose_relation D.L ℂ ᵥ* D.embed_right_real D.y₀ = I • D.co D.y₀ y ᵥ* transpose_relation D.L ℂ := by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, metric_adjoint_anticommutation, ← data_bundle_almost_complex_lattice_automorphic.embed_right_real, w, smul_vecMul, neg_smul, neg_neg]
  refine vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (M_nonsingular (R := ℂ) D.mem).isUnit) ?_
  simp only [matrix_left_inverse]
  rw [← vecMul_vecMul _ _ H, w_of_WEx_identity, smul_vecMul (-I), smul_smul, mul_neg, I_mul_I, neg_neg, one_smul,
    vecMul_vecMul _ B, vecMul_vecMul _ (B * H), ← s1, data_bundle_almost_complex_lattice_automorphic.filter_add_step, sq, vecMul_neg, vecMul_smul, vecMul_add, vecMul_smul,
    ← vecMul_vecMul _ (D.embed_right_real _), unit_shift_lemma, smul_vecMul, unit_shift_lemma]
  match_scalars
  linear_combination -I_mul_I

theorem pm_range_iff_eigenvalue (h : y ∈ special_mu_set D.L) : (ξ ∈ LinearMap.range (D.pm y).mulVecLin ↔ D.embed_right_real y *ᵥ ξ = -I • ξ) ∧
    (D.embed_right_real y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ) := by
  have a : D.embed_right_real y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ := fun w => by
    simp only [data_bundle_almost_complex_lattice_automorphic.pm, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, w, mulVec_smul]
    match_scalars
    linear_combination -I_mul_I
  refine ⟨⟨?_, fun w => ⟨ξ, a w⟩⟩, a⟩
  rintro ⟨v, rfl⟩
  have c := uniform_ball h
  rw [ad_map_eq, pow_three] at c
  rw [mulVecLin_apply, mulVec_mulVec, ← smul_mulVec]
  congr 1
  simp only [data_bundle_almost_complex_lattice_automorphic.pm, sq, mul_smul_comm, mul_sub, c]
  match_scalars
  · ring
  · linear_combination (2 : ℂ)⁻¹ * I_mul_I
theorem real_part_in_pp (w : D.embed_right_real y *ᵥ ξ = -I • ξ) : (fun i => (ξ i).re) ∈ Lie.pp D.L y ∧ Lie.evaluated_family_in_kernel D.L y (fun i => (ξ i).re) = ξ := by
  rw [← ad_map_eq] at w
  have a : ad D.L ℝ y *ᵥ (fun i => (ξ i).re) = fun i => (ξ i).im := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg re (congrFun w i)
  have b : ad D.L ℝ y *ᵥ (fun i => (ξ i).im) = -fun i => (ξ i).re := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg im (congrFun w i)
  refine ⟨show (1 + ad D.L ℝ y ^ 2) *ᵥ _ = 0 by rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec, a, b, add_neg_cancel],
    funext fun i => ?_⟩
  rw [Lie.evaluated_family_in_kernel, Lie.commutator_x, a]
  exact Complex.ext (by simp [unit_conjugate]) (by simp [unit_conjugate])
theorem Lie_real_part_identity (y b : vec_2 D.n ℝ) : (fun i => (Lie.evaluated_family_in_kernel D.L y b i).re) = b := funext fun i => by simp [Lie.evaluated_family_in_kernel, unit_conjugate]
theorem hermitian_property_pp (h : y ∈ special_mu_set D.L) {b : vec_2 D.n ℝ} (hb : b ∈ Lie.pp D.L y) :
    (Lie.neg_j_times_tau D.L y * (1 - ad D.L ℝ b ^ 2)).IsHermitian := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := hb
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  have c1 := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) y b
  have c2 := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) y (ad D.L ℝ y *ᵥ b)
  have abs_le_one_cases := h.1
  have main_result_step_three := ad_antisymmetry_simultaneous_diagonalization_lie (L := D.L) b
  have q : (Lie.neg_j_times_tau D.L y)ᵀ = Lie.neg_j_times_tau D.L y := h.2.1.eq
  rw [e, ad_eq_linear_map (-b), map_neg, ← ad_eq_linear_map, c1] at c2
  have t : Lie.neg_j_times_tau D.L y * ad D.L ℝ b = (ad D.L ℝ b)ᵀ * Lie.neg_j_times_tau D.L y := by
    rw [Lie.neg_j_times_tau, two_smul]
    generalize (ad D.L ℝ b)ᵀ = N' at main_result_step_three
    generalize ad D.L ℝ b = N at c2 main_result_step_three
    generalize ad D.L ℝ y = A at c2 abs_le_one_cases
    have z0 : A * A * N * (A * A) + A * A * N * (A * A) = -(A * N * A) := by
      linear_combination (norm := noncomm_ring) A * c2 * A + abs_le_one_cases * N * A + A * N * abs_le_one_cases
    have integer_matrix_one : A * N * A + A * N * A = -(A * A * N * (A * A)) := by
      linear_combination (norm := noncomm_ring) A * z0 * A - abs_le_one_cases * N * (A * A * A + A * A * A) + A * N * abs_le_one_cases + A * N * abs_le_one_cases
    have z : A * N * A = 0 := smul_right_injective _ (three_ne_zero' ℝ) (by
      show (3 : ℝ) • _ = (3 : ℝ) • _
      linear_combination (norm := module) integer_matrix_one + integer_matrix_one - z0)
    have total_scale : N + A * A * N + N * (A * A) = 0 := by linear_combination (norm := noncomm_ring) z + z - c2
    linear_combination (norm := noncomm_ring) main_result_step_three * (1 + (A ^ 2 + A ^ 2)) - transpose_relation D.L ℝ * (total_scale + total_scale)
  refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
  rw [mul_sub, mul_one, sq, ← mul_assoc, t, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, q,
    mul_assoc]
theorem continuous_ad_D_L_R {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] : Continuous (ad D.L R) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem operator_D_continuity : Continuous D.filter_add_step := by
  have a : Continuous D.embed_right_real := continuous_ad_D_L_R.comp (continuous_pi fun i => continuous_ofReal.comp (continuous_apply i))
  exact (((a.const_smul I).add (a.pow 2)).const_smul (2 : ℂ)⁻¹).neg

theorem chart_data_nonempty : main_implication_to_good_charts := fun hc co fr D => by
  obtain ⟨B, T, d, _, -, analytic, -, h⟩ := fr D
  obtain ⟨commutator_maps_B_to_L, -, extract_witness_from_existential_bounded_field_degree_framework, cl, -⟩ := hc _ D.L _ D.mem
  have c1 := fun b hb => ((co D _ (lift_to_extended_index D)).2.2 b hb).1
  have im : D.co D.y₀ '' D.X = Lie.evaluated_family_in_kernel D.L D.y₀ '' Lie.ramsey_countable_set_all D.L D.y₀ := by
    rw [data_bundle_almost_complex_lattice_automorphic.X, ← commutator_maps_B_to_L.image_eq, image_image]
    exact image_congr c1
  have cr : Continuous fun (ξ : vec_2 D.n ℂ) i => (ξ i).re := by fun_prop
  have action_preserves_C := (continuous_ad_D_L_R (D := D) (R := ℝ)).comp cr
  refine ⟨ContinuousOn.congr (f := fun y => T (D.filter_add_step y * of B :)) (fun y hy => ?_)
    fun y hy => ((h y hy).2.2.2.2.2 _ (h y hy).2.1).1.symm, ?_, cl, ⟨{ξ | ∀ v ∈ Metric.sphere (0 : vec_2 D.n ℝ) 1,
      0 < v ⬝ᵥ (Lie.neg_j_times_tau D.L D.y₀ * (1 - ad D.L ℝ (fun i => (ξ i).re) ^ 2)) *ᵥ v}, ?_, ?_⟩,
    fun ξ => Lie.epsilon_lift D.L D.y₀ fun i => (ξ i).re, ?_, fun y hy => ?_⟩
  · exact (ContinuousAt.comp (f := fun y => (D.filter_add_step y * of B : Matrix _ _ ℂ)) ((analytic _).2 (norm_ne_zero_iff.1
      (left_ne_zero_of_mul_eq_one (h y hy).2.2.1))).continuousAt
        (operator_D_continuity.matrix_mul continuous_const).continuousAt).continuousWithinAt
  · rw [im]
    refine (extract_witness_from_existential_bounded_field_degree_framework.isCompact_closure.image ?_).isBounded.subset (image_mono subset_closure)
    unfold Lie.evaluated_family_in_kernel Lie.commutator_x unit_conjugate mulVec dotProduct
    fun_prop
  · have := continuous_snd.dotProduct (((continuous_const (y := Lie.neg_j_times_tau D.L D.y₀)).mul ((continuous_const (y := 1)).sub
      ((action_preserves_C.comp (continuous_fst (Y := vec_2 D.n ℝ))).pow 2))).matrix_mulVec continuous_snd)
    exact isOpen_iff_eventually.2 fun ξ u => (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      fun v boolean_component_weight => (this.tendsto (ξ, v)).eventually_const_lt (u v boolean_component_weight)
  · rw [im]
    refine Subset.antisymm (forall_mem_image.2 fun b hb => ⟨fun v boolean_component_weight => ?_, (pm_range_iff_eigenvalue D.mem).1.2 (eigenvector_pp hb.1)⟩)
      fun ξ ⟨u, w⟩ => ?_
    · rw [Lie_real_part_identity]
      exact hb.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, boolean_component_weight⟩)
    obtain ⟨a, e⟩ := real_part_in_pp ((pm_range_iff_eigenvalue D.mem).1.1 w)
    refine ⟨_, ⟨a, PosDef.of_dotProduct_mulVec_pos (hermitian_property_pp D.mem a) fun v boolean_component_weight => ?_⟩, e⟩
    have n := norm_pos_iff.2 boolean_component_weight
    have := u (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
  · have c2 := (continuous_const (y := (1 : sq_matrix D.n ℝ))).sub action_preserves_C
    simp only [Lie.epsilon_lift, Matrix.inv_def, Ring.inverse_eq_inv', smul_mul_assoc, smul_mulVec]
    refine (c2.matrix_det.continuousOn.inv₀ ?_).smul
      ((c2.matrix_adjugate.mul (continuous_const.add action_preserves_C)).matrix_mulVec continuous_const).continuousOn
    rw [im]
    rintro _ ⟨b, hb, rfl⟩
    have := hb.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, ← mul_assoc, det_mul] at this
    exact (congrArg (fun b => (1 - ad D.L ℝ b).det) (Lie_real_part_identity _ b)).trans_ne (right_ne_zero_of_mul this)
  · obtain ⟨b, hb, rfl⟩ := commutator_maps_B_to_L.surjOn hy
    simp only [c1 b hb, Lie_real_part_identity]

theorem frame_topology_imply_algebra_automorphic_forms_approximation_3 : frame_topology_imply_algebra_automorphic_forms_approximation_2 := fun fr ch D => by
  obtain ⟨B, T, d, _, -, analytic, -, h⟩ := fr D
  obtain ⟨c1, -, -, ⟨O, o, e⟩, ψ, c2, abs_le_one_cases⟩ := ch D
  have p : Differentiable ℂ fun ξ => D.pm D.y₀ *ᵥ ξ := (D.pm D.y₀).mulVecLin.toContinuousLinearMap.differentiable
  have fx : ∀ ξ ∈ D.co D.y₀ '' D.X, D.pm D.y₀ *ᵥ ξ = ξ := fun ξ u => (pm_range_iff_eigenvalue D.mem).2 ((pm_range_iff_eigenvalue D.mem).1.1 (e.le u).2)
  have nb : ∀ ξ ∈ D.co D.y₀ '' D.X, (fun ξ => D.pm D.y₀ *ᵥ ξ) ⁻¹' (D.co D.y₀ '' D.X) ∈ 𝓝 ξ := fun ξ u =>
    mem_of_superset ((o.preimage p.continuous).mem_nhds (mem_of_eq_of_mem (s := O) (fx ξ u) (e.le u).1))
      fun x v => e.ge ⟨v, x, rfl⟩
  refine ⟨fun g => ⟨_, fun ξ _ => ((((matrix_entrywise_analytic_complex_structure_analytic_matrices.const (D.filter_add_step D.y₀ * g)).mul (analytic_matrix_coefficient ξ)).mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.const (D.filter_add_step D.y₀))).add
    (matrix_entrywise_analytic_complex_structure_analytic_matrices.const (1 - D.filter_add_step D.y₀))).det.differentiableAt.differentiableWithinAt, fun _ _ => rfl⟩,
    fun f ⟨φ, f1, f2⟩ => ⟨(f1.continuousOn.comp c1 (mapsTo_image _ _)).congr f2,
      ⟨_, fun ξ u => automorphic_forms_lie_algebra.analyticity_from_differentiability.analytic (f1.comp p.differentiableOn (mapsTo_preimage _ _)) (nb ξ u),
        fun y hy => (f2 y hy).trans (congrArg φ (fx _ ⟨y, hy, rfl⟩).symm)⟩, fun γ a => ?_⟩, fun ι f f1 f2 => ?_⟩
  · have k := fun y hy => (h _ (a.2.le ⟨y, hy, rfl⟩)).2.2.2.2.2 _ (GL_action_preserves_form a (h y hy).1)
    refine ⟨_, f1.comp (f := fun ξ => T (gl_int_to_matrix_R ℂ γ * (D.e2 ξ * of B) :)) (forall_mem_image.2 fun y hy => ?_)
      (forall_mem_image.2 fun y hy => ⟨_, a.2.le ⟨y, hy, rfl⟩, (k y hy).1.symm⟩),
      fun y hy => (f2 _ (a.2.le ⟨y, hy, rfl⟩)).trans (congrArg φ (k y hy).1.symm)⟩
    obtain ⟨u, u0, -, u1⟩ := (k y hy).2
    exact (AnalyticAt.comp (f := fun ξ i j => (gl_int_to_matrix_R ℂ γ * (D.e2 ξ * of B)) i j) ((analytic _).2 (u1.trans_ne u0))
      ((matrix_entrywise_analytic_complex_structure_analytic_matrices.const _).mul ((analytic_matrix_coefficient _).mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.const _))).iInf_mem_x).differentiableAt.differentiableWithinAt
  · choose φ f1 l_fixes_vector_c using f1
    refine ⟨fun ξ => ∑' i, φ i (D.pm D.y₀ *ᵥ ξ), fun ξ u => ?_, fun y hy => tsum_congr fun i =>
      (l_fixes_vector_c i y hy).trans (congrArg _ (fx _ ⟨y, hy, rfl⟩).symm)⟩
    obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := f2 (1 + (‖ψ (D.pm D.y₀ *ᵥ ξ)‖ + 1))
    refine (automorphic_forms_lie_algebra.analyticity_from_differentiability.analytic_sum_finite (fun i => ((f1 i).comp p.differentiableOn (mapsTo_preimage _ _)).mono inter_subset_left)
      (inter_mem (nb ξ u) (((c2.comp p.continuous.continuousOn (mapsTo_preimage _ _)).continuousAt
        (nb ξ u)).norm.eventually_le_const (lt_add_one _))) w_of_EE_identity ?_).differentiableAt.differentiableWithinAt
    rintro i x ⟨⟨y, hy, v⟩, b⟩
    refine (congrArg norm ((l_fixes_vector_c i y hy).trans (congrArg _ v)).symm).trans_le (w_of_WEx_identity i y hy (add_le_add_right ?_ _))
    exact (congrArg norm ((abs_le_one_cases y hy).symm.trans (congrArg ψ v))).trans_le b

end almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
