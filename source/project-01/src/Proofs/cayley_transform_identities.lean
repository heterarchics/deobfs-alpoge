import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma conjugate_minus_transpose_identity (t u : valuation_ring_structure g) : tau_matrix t * extract_row_from_torus u = u - t := by
  simp [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows, sub_eq_add_neg]

private lemma conjugate_transpose_cross_product_equals_one (u D : valuation_ring_structure g) (h₁ : D * D⁻¹ = 1) (h₂ : D⁻¹ * D = 1) :
    extract_row_from_torus (u + D) * D⁻¹ * tau_matrix u - extract_row_from_torus u * D⁻¹ * tau_matrix (u + D) = 1 := by
  have hl : ∀ X : valuation_ring_structure g, D * (D⁻¹ * X) = X := fun X => by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  simp only [extract_row_from_torus, tau_matrix]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_fromCols D⁻¹, mul_fromCols D⁻¹, fromRows_mul_fromCols,
    fromRows_mul_fromCols, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, h₁, h₂, hl]
    abel

private lemma cayley_transform_left_identity (u D W s : valuation_ring_structure g) (hD : D⁻¹ * D = 1) (hW : W * (D⁻¹ + s) = 1) :
    (1 + extract_row_from_torus u * s * tau_matrix u) * extract_row_from_torus (u + D) = extract_row_from_torus (u + W) * (1 + s * D) := by
  have h_intro_49 : W + W * s * D = D := by
    calc W + W * s * D = W * (D⁻¹ + s) * D := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc W D⁻¹ D, hD, Matrix.mul_one]
      _ = D := by rw [hW, Matrix.one_mul]
  have v_le_bound_expr : (u + W) * (1 + s * D) = u + D + u * s * D := by
    have h : (u + W) * (1 + s * D) = u + u * s * D + (W + W * s * D) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, h_intro_49]; abel
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (extract_row_from_torus u * s), conjugate_minus_transpose_identity, add_sub_cancel_left]
  simp only [extract_row_from_torus, fromRows_mul, v_le_bound_expr, Matrix.one_mul]
  ext (i | i) j <;> simp [add_assoc]

private lemma cayley_transform_right_identity (u D W s : valuation_ring_structure g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    tau_matrix (u + D) * (1 - extract_row_from_torus u * s * tau_matrix u) = (1 + D * s) * tau_matrix (u + W) := by
  have h_bound_14 : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have v_le_bound_expr : (1 + D * s) * (-(u + W)) = -(u + D) + D * s * (-u) := by
    have h : (1 + D * s) * (-(u + W)) = -(u + D * s * u) - (W + D * s * W) := by
      simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [h, h_bound_14, Matrix.mul_neg]; abel
  have h1 : tau_matrix (u + D) * (extract_row_from_torus u * s * tau_matrix u) = -(D * s * tau_matrix u) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, conjugate_minus_transpose_identity, sub_add_cancel_left, Matrix.neg_mul,
      Matrix.neg_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_neg_eq_add]
  simp only [tau_matrix, mul_fromCols, v_le_bound_expr, Matrix.mul_one]
  ext i (j | j) <;> simp

private lemma cayley_transform_symmetric_identity (u D W s : valuation_ring_structure g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    (1 - extract_row_from_torus u * s * tau_matrix u) * extract_row_from_torus (u + W) = extract_row_from_torus (u + D) * (1 - s * W) := by
  have h_bound_14 : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have v_le_bound_expr : (u + D) * (1 - s * W) = u + W - u * s * W := by
    have h : (u + D) * (1 - s * W) = u - u * s * W + (D - D * s * W) := by
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, sub_eq_of_eq_add h_bound_14.symm]; abel
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (extract_row_from_torus u * s), conjugate_minus_transpose_identity, add_sub_cancel_left]
  simp only [extract_row_from_torus, fromRows_mul, v_le_bound_expr, Matrix.one_mul]
  ext (i | i) j <;> simp [sub_eq_add_neg]

private lemma nilpotent_element_squared_is_zero (τ₀ s : valuation_ring_structure g) : exists_measurable τ₀ s * exists_measurable τ₀ s = 0 := by
  simp only [exists_measurable, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (tau_matrix (d_minus τ₀)) (extract_row_from_torus (d_minus τ₀)), conjugate_minus_transpose_identity, sub_self]
  simp

private lemma eigenvalue_action_on_eigenvector (τ : valuation_ring_structure g) (hτ : (τ.map im).PosDef) (c : ℂ) (hc : c * c = -1) (z : valuation_ring_structure g)
    (hz : z = (τ.map re).map ofReal + c • (τ.map im).map ofReal) :
    toC (cast_to_complex τ) * extract_row_from_torus z = c • extract_row_from_torus z ∧ tau_matrix z * toC (cast_to_complex τ) = -c • tau_matrix z := by
  set F : Matrix (Fin g) (Fin g) ℝ →+* valuation_ring_structure g := (ofRealHom : ℝ →+* ℂ).mapMatrix
  have hF : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ofReal = F A := fun _ => rfl
  have det_bound_divisibility : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.isUnit
  have h₁ : F (τ.map im) * F (τ.map im)⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ det_bound_divisibility, map_one]
  have h₂ : F (τ.map im)⁻¹ * F (τ.map im) = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ det_bound_divisibility, map_one]
  have h₁' : ∀ M : valuation_ring_structure g, F (τ.map im) * (F (τ.map im)⁻¹ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have h₂' : ∀ M : valuation_ring_structure g, F (τ.map im)⁻¹ * (F (τ.map im) * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have hcx : toC (cast_to_complex τ) = fromBlocks (F (τ.map re) * F (τ.map im)⁻¹)
      (-(F (τ.map im) + F (τ.map re) * F (τ.map im)⁻¹ * F (τ.map re))) (F (τ.map im)⁻¹)
      (-(F (τ.map im)⁻¹ * F (τ.map re))) := by
    rw [toC, cast_to_complex, fromBlocks_map]
    simp only [hF, map_mul, map_add, map_neg]
  rw [hF, hF] at hz
  subst hz
  have hr : ∀ (A B : valuation_ring_structure g), c • fromRows A B = fromRows (c • A) (c • B) := fun A B => by
    ext (i | i) j <;> simp
  have hl : ∀ (A B : valuation_ring_structure g), -c • fromCols A B = fromCols (-c • A) (-c • B) := fun A B => by
    ext i (j | j) <;> simp
  refine ⟨?_, ?_⟩
  · rw [hcx, extract_row_from_torus, fromBlocks_mul_fromRows, hr]
    congr 1
    · simp only [mul_add, Matrix.mul_smul, Matrix.mul_assoc, h₂, Matrix.mul_one, smul_add, smul_smul,
        hc, neg_one_smul, neg_add]
      abel
    · simp only [mul_add, Matrix.mul_smul, h₂, Matrix.mul_one]
      abel
  · rw [hcx, tau_matrix, fromCols_mul_fromBlocks, hl]
    congr 1
    · simp only [Matrix.one_mul, Matrix.neg_mul, add_mul, Matrix.smul_mul, h₁, neg_add, neg_smul]
      abel
    · simp only [Matrix.one_mul, Matrix.mul_neg, add_mul, Matrix.smul_mul, Matrix.mul_assoc,
        h₁', neg_neg, smul_add, smul_neg, smul_smul, hc, neg_smul, one_smul, neg_add, neg_mul]
      abel

private lemma decompose_into_real_imaginary_parts (τ : valuation_ring_structure g) : τ = (τ.map re).map ofReal + I • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp

private lemma conjugate_tau_formula (τ : valuation_ring_structure g) : d_minus τ = (τ.map re).map ofReal + (-I) • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp [d_minus]

private lemma involution_fixes_element {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) : sigma_fst_U τ * extract_row_from_torus τ = extract_row_from_torus τ := by
  rw [sigma_fst_U, Matrix.smul_mul, (eigenvalue_action_on_eigenvector τ hτ.2 I I_mul_I τ (decompose_into_real_imaginary_parts τ)).1, smul_smul]
  simp

private lemma involution_negates_conjugate {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) : sigma_fst_U τ * extract_row_from_torus (d_minus τ) = -extract_row_from_torus (d_minus τ) := by
  rw [sigma_fst_U, Matrix.smul_mul, (eigenvalue_action_on_eigenvector τ hτ.2 (-I) (by simp) (d_minus τ) (conjugate_tau_formula τ)).1, smul_smul]
  simp

private lemma involution_fixes_conjugate_transpose {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) : tau_matrix (d_minus τ) * sigma_fst_U τ = tau_matrix (d_minus τ) := by
  rw [sigma_fst_U, Matrix.mul_smul, (eigenvalue_action_on_eigenvector τ hτ.2 (-I) (by simp) (d_minus τ) (conjugate_tau_formula τ)).2, smul_smul]
  simp

private lemma involution_action_on_nilpotent {τ₀ : valuation_ring_structure g} (h_tau0_nonneg : τ₀ ∈ symm_implies g) (s : valuation_ring_structure g) :
    exists_measurable τ₀ s * sigma_fst_U τ₀ = exists_measurable τ₀ s ∧ sigma_fst_U τ₀ * exists_measurable τ₀ s = -exists_measurable τ₀ s := by
  refine ⟨?_, ?_⟩
  · rw [exists_measurable, Matrix.mul_assoc, involution_fixes_conjugate_transpose h_tau0_nonneg]
  · simp only [exists_measurable, ← Matrix.mul_assoc, involution_negates_conjugate h_tau0_nonneg, Matrix.neg_mul]

private lemma vanishing_product_identity {τ₀ : valuation_ring_structure g} (h_tau0_nonneg : τ₀ ∈ symm_implies g) (hD : IsUnit (τ₀ - d_minus τ₀).det)
    (s : valuation_ring_structure g) (hs : IsUnit ((τ₀ - d_minus τ₀)⁻¹ + s).det) (w : indexed_function g ℂ) (hw : good_matrix_predicate w (inverse_cayley_shift τ₀ s)) :
    tau_matrix τ₀ * (1 - exists_measurable τ₀ s) * primrec_fst_of_tuple w (sigma_fst_U τ₀ + (2 : ℂ) • exists_measurable τ₀ s) * (1 + exists_measurable τ₀ s) * extract_row_from_torus τ₀ = 0 := by
  have hD1 : (τ₀ - d_minus τ₀) * (τ₀ - d_minus τ₀)⁻¹ = 1 := mul_nonsing_inv _ hD
  have local_cont_diff_congruence : (τ₀ - d_minus τ₀)⁻¹ * (τ₀ - d_minus τ₀) = 1 := nonsing_inv_mul _ hD
  have implies_sum_bounds : ((τ₀ - d_minus τ₀)⁻¹ + s) * ((τ₀ - d_minus τ₀)⁻¹ + s)⁻¹ = 1 := mul_nonsing_inv _ hs
  have inv_decomp_hypotheses : ((τ₀ - d_minus τ₀)⁻¹ + s)⁻¹ * ((τ₀ - d_minus τ₀)⁻¹ + s) = 1 := nonsing_inv_mul _ hs
  have h_siegel_height_bound_2 : d_minus τ₀ + (τ₀ - d_minus τ₀) = τ₀ := add_sub_cancel _ _
  have hξ : exists_measurable τ₀ s = extract_row_from_torus (d_minus τ₀) * s * tau_matrix (d_minus τ₀) := rfl
  have hτ : inverse_cayley_shift τ₀ s = d_minus τ₀ + ((τ₀ - d_minus τ₀)⁻¹ + s)⁻¹ := rfl
  have hR := cayley_transform_left_identity (d_minus τ₀) (τ₀ - d_minus τ₀) _ s local_cont_diff_congruence inv_decomp_hypotheses
  have hL := cayley_transform_right_identity (d_minus τ₀) (τ₀ - d_minus τ₀) _ s hD1 implies_sum_bounds
  have hR' := cayley_transform_symmetric_identity (d_minus τ₀) (τ₀ - d_minus τ₀) _ s hD1 implies_sum_bounds
  rw [h_siegel_height_bound_2, ← hξ, ← hτ] at hR hL hR'
  have morphism_evaluation_at_points : sigma_fst_U τ₀ + (2 : ℂ) • exists_measurable τ₀ s = (1 + exists_measurable τ₀ s) * sigma_fst_U τ₀ * (1 - exists_measurable τ₀ s) := by
    obtain ⟨h₁, h₂⟩ := involution_action_on_nilpotent h_tau0_nonneg s
    rw [add_mul, Matrix.one_mul, h₁, mul_sub, Matrix.mul_one, add_mul, h₂, nilpotent_element_squared_is_zero, add_zero, two_smul]
    abel
  have hk : tau_matrix (inverse_cayley_shift τ₀ s) * (sigma_fst_U τ₀ + (2 : ℂ) • exists_measurable τ₀ s) * extract_row_from_torus (inverse_cayley_shift τ₀ s) = 0 := by
    rw [morphism_evaluation_at_points]
    simp only [Matrix.mul_assoc]
    rw [hR', ← Matrix.mul_assoc (sigma_fst_U τ₀), involution_fixes_element h_tau0_nonneg, ← Matrix.mul_assoc (1 + exists_measurable τ₀ s), hR]
    simp only [← Matrix.mul_assoc, conjugate_minus_transpose_identity, sub_self, Matrix.zero_mul]
  have hk' := (hw _).1 hk
  rw [Matrix.mul_assoc _ (1 + exists_measurable τ₀ s), hR, hL]
  calc _ = (1 + (τ₀ - d_minus τ₀) * s) * (tau_matrix (inverse_cayley_shift τ₀ s) * primrec_fst_of_tuple w (sigma_fst_U τ₀ + (2 : ℂ) • exists_measurable τ₀ s) *
        extract_row_from_torus (inverse_cayley_shift τ₀ s)) * (1 + s * (τ₀ - d_minus τ₀)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hk', Matrix.mul_zero, Matrix.zero_mul]

private lemma list_append_stream_beyond_length (v : indexed_function g ℂ) (Y Z : real_matrix g ℂ) : primrec_fst_of_tuple v (Y + Z) = primrec_fst_of_tuple v Y + primrec_fst_of_tuple v Z := by
  ext i j
  simp [primrec_fst_of_tuple, mul_add, Finset.sum_add_distrib]

private lemma lin_map_smul (v : indexed_function g ℂ) (c : ℂ) (Y : real_matrix g ℂ) : primrec_fst_of_tuple v (c • Y) = c • primrec_fst_of_tuple v Y := by
  ext i j
  simp [primrec_fst_of_tuple, Finset.mul_sum, mul_left_comm]

private lemma lin_map_sub (v : indexed_function g ℂ) (Y Z : real_matrix g ℂ) : primrec_fst_of_tuple v (Y - Z) = primrec_fst_of_tuple v Y - primrec_fst_of_tuple v Z := by
  ext i j
  simp [primrec_fst_of_tuple, mul_sub, Finset.sum_sub_distrib]

private lemma eval_int_to_complex_commute (v : indexed_function g ℤ) (Y : real_matrix g ℝ) :
    primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (toC Y) = toC (primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) Y) := by
  ext i j
  simp [primrec_fst_of_tuple, toC]

private lemma toC_mul_real_matrices (A B : real_matrix g ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma toC_sub_real_matrices (A B : real_matrix g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j
  simp [toC]

private lemma toC_smul (r : ℝ) (A : real_matrix g ℝ) : toC (r • A) = (r : ℂ) • toC A := by
  ext i j
  simp [toC]

private lemma complex_decomposition_matrix_quadratic_form_bounds (Y : real_matrix g ℂ) : Y = toC (Y.map re) + I • toC (Y.map im) := by
  ext i j
  simp [toC, Complex.ext_iff]

private lemma q_zero_under_involution {μ Q : real_matrix g ℂ} {a b : Matrix (fin_g_coproduct g) (Fin g) ℂ} {a' b' : Matrix (Fin g) (fin_g_coproduct g) ℂ}
    {E : valuation_ring_structure g} (hμ : μ * μ = 1) (hQ : μ * Q - Q * μ = -((2 : ℂ) • Q)) (hb : μ * b = -b) (hb' : b' * μ = b')
    (h1 : a * E * b' - b * E * a' = 1) (ha : a' * Q * a = 0) : Q = 0 := by
  have h_mu_comm : μ * Q = Q * μ - (2 : ℂ) • Q := by rw [← sub_eq_zero, ← sub_add, hQ]; simp
  have q_pow_mu_nonneg : Q * μ = μ * Q + (2 : ℂ) • Q := by rw [h_mu_comm]; abel
  have e1 : μ * (Q * b) = (-3 : ℂ) • (Q * b) := by
    rw [← Matrix.mul_assoc, h_mu_comm, Matrix.sub_mul, Matrix.mul_assoc, hb, Matrix.smul_mul, Matrix.mul_neg]
    module
  have hQb : Q * b = 0 := by
    have h_sub_ne_zero : Q * b = (9 : ℂ) • (Q * b) := by
      calc Q * b = (μ * μ) * (Q * b) := by rw [hμ, Matrix.one_mul]
        _ = (9 : ℂ) • (Q * b) := by
          rw [Matrix.mul_assoc, e1, Matrix.mul_smul, e1, smul_smul]; norm_num
    have z_sub_x_ne_zero : (8 : ℂ) • (Q * b) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← h_sub_ne_zero, one_smul, sub_self]
    exact (smul_eq_zero.1 z_sub_x_ne_zero).resolve_left (by norm_num)
  have e2 : b' * Q * μ = (3 : ℂ) • (b' * Q) := by
    rw [Matrix.mul_assoc, q_pow_mu_nonneg, Matrix.mul_add, ← Matrix.mul_assoc, hb', Matrix.mul_smul]
    module
  have h_b_ne_zero_2 : b' * Q = 0 := by
    have h_sub_ne_zero : b' * Q = (9 : ℂ) • (b' * Q) := by
      calc b' * Q = b' * Q * (μ * μ) := by rw [hμ, Matrix.mul_one]
        _ = (9 : ℂ) • (b' * Q) := by
          rw [← Matrix.mul_assoc, e2, Matrix.smul_mul, e2, smul_smul]; norm_num
    have z_sub_x_ne_zero : (8 : ℂ) • (b' * Q) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← h_sub_ne_zero, one_smul, sub_self]
    exact (smul_eq_zero.1 z_sub_x_ne_zero).resolve_left (by norm_num)
  have nat_index_eq : ∀ X : real_matrix g ℂ, b' * (Q * X) = 0 := fun X => by rw [← Matrix.mul_assoc, h_b_ne_zero_2, Matrix.zero_mul]
  have pair_two_eq_add : ∀ X : Matrix (Fin g) (fin_g_coproduct g) ℂ, Q * (b * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hQb, Matrix.zero_mul]
  have pair_three_eq_mul : ∀ X : Matrix (Fin g) (fin_g_coproduct g) ℂ, a' * (Q * (a * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.zero_mul]
  calc Q = (a * E * b' - b * E * a') * Q * (a * E * b' - b * E * a') := by
        rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, nat_index_eq, pair_two_eq_add, pair_three_eq_mul, Matrix.mul_zero,
        sub_self]

private lemma eigenvalue_and_slice_membership (h1 : inverse_sq_list) (h3 : pade_approximation_main) (h5 : gram_matrix_determinant) (h7 : field_extension_approximation) {τ₀ : valuation_ring_structure g}
    (h_tau0_nonneg : τ₀ ∈ symm_implies g) (hD : IsUnit (τ₀ - d_minus τ₀).det) {𝔥 : Lie g} {N : ℕ} {v : indexed_function g ℤ}
    (hN : compatible_tau_lie 𝔥 τ₀) (hA : good_sequence_properties 𝔥 τ₀) (hP : projection_structure_step_filtration_projection 𝔥 N v) :
    primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (sigma_fst_U τ₀) = (N : ℂ) • sigma_fst_U τ₀ ∧ ∀ s : valuation_ring_structure g, s.IsSymm →
      tau_matrix τ₀ * (primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (exists_measurable τ₀ s) - (N : ℂ) • exists_measurable τ₀ s) * extract_row_from_torus τ₀ = 0 →
        s ∈ slice 𝔥 τ₀ := by
  obtain ⟨-, -, -, -, -, h_vf_bound⟩ := h5 g 𝔥 τ₀ hN
  obtain ⟨heR, heN, -, h_extra_bound_5⟩ := h_vf_bound N v hP
  have hK : ∀ A : real_matrix g ℝ, primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (toC (cast_to_complex τ₀) * toC A - toC A * toC (cast_to_complex τ₀)) =
      toC (cast_to_complex τ₀) * primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (toC A) -
        primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (toC A) * toC (cast_to_complex τ₀) := by
    intro A
    rw [← toC_mul_real_matrices, ← toC_mul_real_matrices, ← toC_sub_real_matrices, eval_int_to_complex_commute, h_extra_bound_5, eval_int_to_complex_commute, toC_sub_real_matrices, toC_mul_real_matrices, toC_mul_real_matrices]
  have directed_by_r : ∀ Y : real_matrix g ℂ, primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (sigma_fst_U τ₀ * Y - Y * sigma_fst_U τ₀) =
      sigma_fst_U τ₀ * primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) Y - primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) Y * sigma_fst_U τ₀ := by
    intro Y
    have hY := complex_decomposition_matrix_quadratic_form_bounds Y
    have key : toC (cast_to_complex τ₀) * Y - Y * toC (cast_to_complex τ₀) =
        (toC (cast_to_complex τ₀) * toC (Y.map re) - toC (Y.map re) * toC (cast_to_complex τ₀)) +
          I • (toC (cast_to_complex τ₀) * toC (Y.map im) - toC (Y.map im) * toC (cast_to_complex τ₀)) := by
      conv_lhs => rw [hY]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    have h_canonical_choice : primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (toC (cast_to_complex τ₀) * Y - Y * toC (cast_to_complex τ₀)) =
        toC (cast_to_complex τ₀) * primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) Y - primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) Y * toC (cast_to_complex τ₀) := by
      rw [key, list_append_stream_beyond_length, lin_map_smul, hK, hK]
      conv_rhs => rw [hY, list_append_stream_beyond_length, lin_map_smul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    simp only [sigma_fst_U, Matrix.smul_mul, Matrix.mul_smul]
    rw [← smul_sub, lin_map_smul, h_canonical_choice, smul_sub]
  have h_mu_bound_2 : primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (sigma_fst_U τ₀) = (N : ℂ) • sigma_fst_U τ₀ := by
    rw [sigma_fst_U, lin_map_smul, eval_int_to_complex_commute, heN _ hA.2.2, toC_smul, smul_comm, Complex.ofReal_natCast]
  refine ⟨h_mu_bound_2, fun s hs h => ?_⟩
  have h_exp_bound_4 : sigma_fst_U τ₀ * sigma_fst_U τ₀ = 1 := by
    have hm1 : toC (-1 : real_matrix g ℝ) = -1 := by ext i j; simp [toC, Matrix.one_apply, apply_ite]
    rw [sigma_fst_U, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← toC_mul_real_matrices, ((h1 g).1 τ₀ h_tau0_nonneg).1, hm1]
    simp
  obtain ⟨hξμ, involution_action⟩ := involution_action_on_nilpotent h_tau0_nonneg s
  have matrix_det_norm_lower_bound : sigma_fst_U τ₀ * exists_measurable τ₀ s - exists_measurable τ₀ s * sigma_fst_U τ₀ = (-2 : ℂ) • exists_measurable τ₀ s := by
    rw [involution_action, hξμ]; module
  have h_commutes : sigma_fst_U τ₀ * primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (exists_measurable τ₀ s) - primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (exists_measurable τ₀ s) * sigma_fst_U τ₀ =
      (-2 : ℂ) • primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (exists_measurable τ₀ s) := by
    rw [← directed_by_r, matrix_det_norm_lower_bound, lin_map_smul]
  have hQ : sigma_fst_U τ₀ * (primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (exists_measurable τ₀ s) - (N : ℂ) • exists_measurable τ₀ s) -
      (primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (exists_measurable τ₀ s) - (N : ℂ) • exists_measurable τ₀ s) * sigma_fst_U τ₀ =
        -((2 : ℂ) • (primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (exists_measurable τ₀ s) - (N : ℂ) • exists_measurable τ₀ s)) := by
    have e : sigma_fst_U τ₀ * (primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (exists_measurable τ₀ s) - (N : ℂ) • exists_measurable τ₀ s) -
        (primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (exists_measurable τ₀ s) - (N : ℂ) • exists_measurable τ₀ s) * sigma_fst_U τ₀ =
        (sigma_fst_U τ₀ * primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (exists_measurable τ₀ s) - primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (exists_measurable τ₀ s) * sigma_fst_U τ₀) -
          (N : ℂ) • (sigma_fst_U τ₀ * exists_measurable τ₀ s - exists_measurable τ₀ s * sigma_fst_U τ₀) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [e, h_commutes, matrix_det_norm_lower_bound]
    module
  have hsplit : extract_row_from_torus τ₀ * (τ₀ - d_minus τ₀)⁻¹ * tau_matrix (d_minus τ₀) - extract_row_from_torus (d_minus τ₀) * (τ₀ - d_minus τ₀)⁻¹ * tau_matrix τ₀ = 1 := by
    have := conjugate_transpose_cross_product_equals_one (d_minus τ₀) (τ₀ - d_minus τ₀) (Matrix.mul_nonsing_inv _ hD) (Matrix.nonsing_inv_mul _ hD)
    have hb : d_minus τ₀ + (τ₀ - d_minus τ₀) = τ₀ := by abel
    rwa [hb] at this
  have canonical_eq_scalar : primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (exists_measurable τ₀ s) = (N : ℂ) • exists_measurable τ₀ s :=
    sub_eq_zero.1 (q_zero_under_involution h_exp_bound_4 hQ (involution_negates_conjugate h_tau0_nonneg) (involution_fixes_conjugate_transpose h_tau0_nonneg) hsplit h)
  have happ : primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℂ)) (exists_measurable τ₀ s) =
      toC (primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) ((exists_measurable τ₀ s).map re)) +
        I • toC (primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) ((exists_measurable τ₀ s).map im)) := by
    conv_lhs => rw [complex_decomposition_matrix_quadratic_form_bounds (exists_measurable τ₀ s)]
    rw [list_append_stream_beyond_length, lin_map_smul, eval_int_to_complex_commute, eval_int_to_complex_commute]
  have h_p_divides : ∀ i j, primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) ((exists_measurable τ₀ s).map re) i j = N * (exists_measurable τ₀ s).map re i j ∧
      primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) ((exists_measurable τ₀ s).map im) i j = N * (exists_measurable τ₀ s).map im i j := by
    intro i j
    have := congrFun (congrFun (happ.symm.trans canonical_eq_scalar) i) j
    simp only [toC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ext_iff] at this
    simpa using this
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
  have hmem : ∀ X : real_matrix g ℝ, (∀ i j, primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) X i j = N * X i j) → X ∈ real_span_lie 𝔥 := by
    intro X hX
    have hX' : X = (N : ℝ)⁻¹ • primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) X := by
      ext i j
      rw [Matrix.smul_apply, hX, smul_eq_mul, inv_mul_cancel_left₀ hpos]
    rw [hX']
    exact Submodule.smul_mem _ _ (heR X)
  have hcs : exists_measurable τ₀ s ∈ cons_bit 𝔥 := by
    rw [complex_decomposition_matrix_quadratic_form_bounds (exists_measurable τ₀ s)]
    exact (((h3 g).2.2 𝔥).1 _ _).2 ⟨hmem _ fun i j => (h_p_divides i j).1, hmem _ fun i j => (h_p_divides i j).2⟩
  exact (((h7 g τ₀ h_tau0_nonneg).2.2.2 𝔥 hN).2.1 s).2 ⟨hs, hcs⟩


theorem group_action_height_bounds.main_implication_chain_matrix_quadratic_form_bounds : inverse_sq_list → pade_approximation_main → gram_matrix_determinant → block_matrix_decomposition_2 → field_extension_approximation → axiom_dimension_formula → lie_element_eigenvalue_condition := by
  intro h1 h3 h5 reduction_coordinate_height_dichotomy h7 hd_one_one g τ₀ h_tau0_nonneg
  obtain ⟨co_intertwining, h_intertwining_2, h_intertwining_4, -⟩ := reduction_coordinate_height_dichotomy g τ₀ h_tau0_nonneg
  have hD : IsUnit (τ₀ - d_minus τ₀).det := by
    have h0 : (0 : valuation_ring_structure g) ∈ field_sum_sq_bound τ₀ := by rw [← h_intertwining_4]; exact (co_intertwining τ₀ h_tau0_nonneg).1
    have h := (h_intertwining_2 0 h0).2.2
    rw [add_zero] at h
    exact isUnit_nonsing_inv_det_iff.1 (isUnit_iff_ne_zero.2 h)
  refine ⟨involution_action_on_nilpotent h_tau0_nonneg, fun s hs w hw =>
    vanishing_product_identity h_tau0_nonneg hD s (isUnit_iff_ne_zero.2 (h_intertwining_2 s hs).2.2) w hw, ?_⟩
  intro 𝔥 N v hA hP
  exact eigenvalue_and_slice_membership h1 h3 h5 h7 h_tau0_nonneg hD ((hd_one_one g τ₀).2.1 𝔥 hA).1 hA hP

end matrix_quadratic_form_bounds
