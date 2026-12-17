import Mathlib
import Proofs.holomorphic_domain_equivalence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix

theorem posSemidef_has_matrix_square_root {j : ℕ} (T : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosSemidef) :
    ∃ F : Matrix (Fin j) (Fin j) ℝ, Fᵀ * F = T := by
  classical
  have hspec := hT.1.spectral_theorem
  set U : Matrix (Fin j) (Fin j) ℝ := (hT.1.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  set Dg : Matrix (Fin j) (Fin j) ℝ := diagonal (fun i => √(hT.1.eigenvalues i)) with h_valuation_bound_5
  have hst : (star U)ᵀ = U := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  have h_d_mul_d_inv : Dg * Dg = diagonal (RCLike.ofReal ∘ hT.1.eigenvalues) := by
    rw [h_valuation_bound_5, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Real.mul_self_sqrt (hT.eigenvalues_nonneg i)]
  refine ⟨Dg * star U, ?_⟩
  conv_rhs => rw [hspec]
  rw [Unitary.conjStarAlgAut_apply, transpose_mul, hst, h_valuation_bound_5, diagonal_transpose, ← h_valuation_bound_5]
  rw [← h_d_mul_d_inv]
  simp only [Matrix.mul_assoc]
  rfl

theorem det_one_plus_posSemidef_bound {j : ℕ} (W : Matrix (Fin j) (Fin j) ℝ) (hW : W.PosSemidef) :
    1 ≤ (1 + W).det ∧ ((1 + W).det ≤ 1 → W = 0) := by
  classical
  have hH : (1 + W).IsHermitian := (PosSemidef.one.add hW).isHermitian
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix (Fin j) (Fin j) ℝ := (hH.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  have u_le_u_sq : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set L : Fin j → ℝ := hH.eigenvalues with hL
  have hD : star U * (1 + W) * U = diagonal (RCLike.ofReal ∘ L) := by
    rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [u_le_u_sq, Matrix.mul_one, ← Matrix.mul_assoc, u_le_u_sq, Matrix.one_mul]
  have h_bound_15 : star U * W * U = diagonal (RCLike.ofReal ∘ L) - 1 := by
    rw [← hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, u_le_u_sq]
    abel
  have quadratic_form_nonneg : (diagonal (RCLike.ofReal ∘ L) - 1 : Matrix (Fin j) (Fin j) ℝ).PosSemidef := by
    rw [← h_bound_15]
    have h1 := hW.conjTranspose_mul_mul_same U
    rwa [conjTranspose_eq_transpose_of_trivial, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose] at h1
  have n0_le_l : ∀ i, 1 ≤ L i := fun i => by
    have h1 := quadratic_form_nonneg.diag_nonneg (i := i)
    simp [diagonal, one_apply] at h1
    linarith
  have differentiability_of_matrix_determinant : (1 + W).det = ∏ i, L i := by
    rw [hH.det_eq_prod_eigenvalues]
    simp [hL]
  constructor
  · rw [differentiability_of_matrix_determinant]
    calc (1 : ℝ) = ∏ _i : Fin j, (1 : ℝ) := by simp
      _ ≤ ∏ i, L i := by
        first
        | exact Finset.prod_le_prod₀ (fun i _ => zero_le_one) (fun i _ => n0_le_l i)
        | (gcongr with i _; exact n0_le_l i)
  · intro hle
    rw [differentiability_of_matrix_determinant] at hle
    have cubic_diophantine_bound_for_helper_fn : ∀ i, L i = 1 := by
      intro i
      have h1 : L i * ∏ k ∈ Finset.univ.erase i, L k = ∏ k, L k := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
      have h2 : (1 : ℝ) ≤ ∏ k ∈ Finset.univ.erase i, L k := by
        calc (1 : ℝ) = ∏ _k ∈ Finset.univ.erase i, (1 : ℝ) := by simp
          _ ≤ ∏ k ∈ Finset.univ.erase i, L k := by
            first
            | exact Finset.prod_le_prod₀ (fun k _ => zero_le_one) (fun k _ => n0_le_l k)
            | (gcongr with k _; exact n0_le_l k)
      have h3 := n0_le_l i
      nlinarith
    have hdiag : diagonal (RCLike.ofReal ∘ L) = (1 : Matrix (Fin j) (Fin j) ℝ) := by
      rw [← diagonal_one]
      congr 1
      funext i
      simp [cubic_diophantine_bound_for_helper_fn i]
    have h0 : star U * W * U = 0 := by rw [h_bound_15, hdiag, sub_self]
    calc W = U * (star U * W * U) * star U := by
          simp only [Matrix.mul_assoc]
          rw [hUU', Matrix.mul_one, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

theorem det_monotone_posDef_plus_posSemidef {j : ℕ} (T Z : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosDef) (one_point_weighted_sum_probabilistic_independence_bounds : Z.PosSemidef) :
    T.det ≤ (T + Z).det ∧ ((T + Z).det ≤ T.det → Z = 0) := by
  classical
  obtain ⟨F, hF⟩ := posSemidef_has_matrix_square_root T hT.posSemidef
  have h_t_pos_2 : 0 < T.det := hT.det_pos
  have h_det_ne_zero_9 : F.det ≠ 0 := by
    intro h
    have h1 : T.det = 0 := by rw [← hF, det_mul, det_transpose, h, mul_zero]
    linarith
  have h_im_pos_2 : IsUnit F.det := isUnit_iff_ne_zero.2 h_det_ne_zero_9
  have hW : ((F⁻¹)ᵀ * Z * F⁻¹).PosSemidef := by
    have h1 := one_point_weighted_sum_probabilistic_independence_bounds.conjTranspose_mul_mul_same F⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hZ' : Z = Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [show Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F = (Fᵀ * (F⁻¹)ᵀ) * Z * (F⁻¹ * F) by simp only [Matrix.mul_assoc]]
    rw [← transpose_mul, Matrix.nonsing_inv_mul _ h_im_pos_2, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have h_torus : T + Z = Fᵀ * (1 + (F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hF, ← hZ']
  have differentiability_of_matrix_determinant : (T + Z).det = T.det * (1 + (F⁻¹)ᵀ * Z * F⁻¹).det := by
    rw [h_torus, det_mul, det_mul, ← hF, det_mul, det_transpose]
    ring
  obtain ⟨h1, h2⟩ := det_one_plus_posSemidef_bound _ hW
  constructor
  · rw [differentiability_of_matrix_determinant]
    nlinarith
  · intro hle
    rw [differentiability_of_matrix_determinant] at hle
    have h3 : (1 + (F⁻¹)ᵀ * Z * F⁻¹).det ≤ 1 := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      nlinarith
    rw [hZ', h2 h3, Matrix.mul_zero, Matrix.zero_mul]

theorem full_column_rank_implies_injective_mulVec {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (hB : B.rank = j) : Function.Injective B.mulVec := by
  have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have h2 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = j := hB
  rw [h2, Module.finrank_fin_fun] at h1
  have h3 : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 0 := by omega
  have h4 : LinearMap.ker B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h3
  have h5 := LinearMap.ker_eq_bot.1 h4
  exact h5

theorem gram_determinant_inequality_holds_matrix_determinant_diophantine_approximation : analytic_disc_continuation := by
  classical
  intro n j Q S B hQ hP hB
  have h_mul_vec_injective := full_column_rank_implies_injective_mulVec B hB
  have h_matrix_eq_4 : Qᵀ = Q := by
    have h1 := hQ.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have h_bound_61 : (Q * S)ᵀ = Q * S := by
    have h1 := hP.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have q_rewrite : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have surj_witness_2 : IsUnit (Q * S).det := (Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit
  have hPi : (Q * S)⁻¹.PosDef := hP.inv
  have h_inv_transpose_2 : ((Q * S)⁻¹)ᵀ = (Q * S)⁻¹ := by rw [transpose_nonsing_inv, h_bound_61]
  have hX : (Bᵀ * (Q * S) * B).PosDef := by
    have h1 := hP.conjTranspose_mul_mul_same h_mul_vec_injective
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hM : (Bᵀ * Q * B).PosDef := by
    have h1 := hQ.conjTranspose_mul_mul_same h_mul_vec_injective
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have fderiv_input : (Bᵀ * (Q * S) * B)ᵀ = Bᵀ * (Q * S) * B := by
    have h1 := hX.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have m_eq_n_mul_two_t : (Bᵀ * Q * B)ᵀ = Bᵀ * Q * B := by
    have h1 := hM.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have h_det_unit : IsUnit (Bᵀ * (Q * S) * B).det := (Matrix.isUnit_iff_isUnit_det _).1 hX.isUnit
  have h_mul_vec_zero : IsUnit (Bᵀ * Q * B).det := (Matrix.isUnit_iff_isUnit_det _).1 hM.isUnit
  have h_not_in_ideal_4 : (Bᵀ * (Q * S) * B)⁻¹.PosDef := hX.inv
  have h_inv_symm : ((Bᵀ * (Q * S) * B)⁻¹)ᵀ = (Bᵀ * (Q * S) * B)⁻¹ := by rw [transpose_nonsing_inv, fderiv_input]
  have m_injective : Function.Injective (Bᵀ * Q * B).mulVec := Matrix.mulVec_injective_iff_isUnit.2 hM.isUnit
  have h_q_lt_two_pow : Q * S⁻¹ = Q * (Q * S)⁻¹ * Q := by
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ q_rewrite, Matrix.mul_one]
  set P := Q * S with h_p_def_2
  set X := Bᵀ * P * B with h_ratio_quantity_eq
  set M := Bᵀ * Q * B with matrix_def_proof
  set D := Q * B - P * B * X⁻¹ * M with hD
  have h_diff_det : Dᵀ = Bᵀ * Q - M * (X⁻¹ * (Bᵀ * P)) := by
    rw [hD]
    simp only [transpose_sub, transpose_mul, m_eq_n_mul_two_t, h_inv_symm, h_bound_61, h_matrix_eq_4, transpose_transpose, Matrix.mul_assoc]
  have effective_field_structure_holds : ∀ K : Matrix (Fin j) (Fin j) ℝ, Bᵀ * (P * (B * K)) = X * K := by
    intro K; rw [h_ratio_quantity_eq]; simp only [Matrix.mul_assoc]
  have kt_bound : ∀ K : Matrix (Fin j) (Fin j) ℝ, Bᵀ * (Q * (B * K)) = M * K := by
    intro K; rw [matrix_def_proof]; simp only [Matrix.mul_assoc]
  have omega1_relation : Bᵀ * (Q * B) = M := by rw [matrix_def_proof, Matrix.mul_assoc]
  have hY : Bᵀ * (Q * S⁻¹) * B = M * X⁻¹ * M + Dᵀ * P⁻¹ * D := by
    rw [h_q_lt_two_pow, h_diff_det, hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ surj_witness_2, Matrix.mul_nonsing_inv_cancel_left _ _ surj_witness_2]
    rw [effective_field_structure_holds, kt_bound, omega1_relation, Matrix.nonsing_inv_mul_cancel_left _ _ h_det_unit]
    abel
  have h_pos_def_3 : (M * X⁻¹ * M).PosDef := by
    have h1 := h_not_in_ideal_4.conjTranspose_mul_mul_same m_injective
    rwa [conjTranspose_eq_transpose_of_trivial, m_eq_n_mul_two_t] at h1
  have pos_semidef : (Dᵀ * P⁻¹ * D).PosSemidef := by
    have h1 := hPi.posSemidef.conjTranspose_mul_mul_same D
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  obtain ⟨moller_column_decomposition, modular_difference_expression_derivative⟩ := det_monotone_posDef_plus_posSemidef _ _ h_pos_def_3 pos_semidef
  have h_idempotent_eq : X⁻¹.det * X.det = 1 := by rw [← det_mul, Matrix.nonsing_inv_mul _ h_det_unit, det_one]
  have h_nu_det_bounded : (M * X⁻¹ * M).det * X.det = M.det ^ 2 := by
    rw [det_mul, det_mul]
    calc M.det * X⁻¹.det * M.det * X.det = M.det ^ 2 * (X⁻¹.det * X.det) := by ring
      _ = M.det ^ 2 := by rw [h_idempotent_eq, mul_one]
  have h_pos_x : 0 < X.det := hX.det_pos
  unfold h_mu_property
  rw [hY]
  constructor
  · calc M.det ^ 2 = X.det * (M * X⁻¹ * M).det := by rw [← h_nu_det_bounded]; ring
      _ ≤ X.det * (M * X⁻¹ * M + Dᵀ * P⁻¹ * D).det := mul_le_mul_of_nonneg_left moller_column_decomposition h_pos_x.le
  · intro hle
    have h1 : (M * X⁻¹ * M + Dᵀ * P⁻¹ * D).det ≤ (M * X⁻¹ * M).det := by
      have h2 : X.det * (M * X⁻¹ * M + Dᵀ * P⁻¹ * D).det ≤ X.det * (M * X⁻¹ * M).det := by
        rw [mul_comm X.det (M * X⁻¹ * M).det, h_nu_det_bounded]
        exact hle
      exact le_of_mul_le_mul_left h2 h_pos_x
    have h_z_nonneg := modular_difference_expression_derivative h1
    have boolean_component_weight : ∀ v, D *ᵥ v = 0 := by
      intro v
      by_contra kernel_nonzero
      have hpos := hPi.dotProduct_mulVec_pos kernel_nonzero
      have h3 : star (D *ᵥ v) ⬝ᵥ (P⁻¹ *ᵥ (D *ᵥ v)) = v ⬝ᵥ ((Dᵀ * P⁻¹ * D) *ᵥ v) := by
        rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v Dᵀ, vecMul_transpose]
      rw [h3, h_z_nonneg, zero_mulVec, dotProduct_zero] at hpos
      exact lt_irrefl _ hpos
    have hD0 : D = 0 := by
      ext i k
      have h4 := congrFun (boolean_component_weight (Pi.single k 1)) i
      simpa [mulVec, dotProduct, Pi.single_apply] using h4
    have h_complexity_eq : Q * B = P * B * X⁻¹ * M := by
      rw [hD, sub_eq_zero] at hD0
      exact hD0
    have hB' : B = S * B * (X⁻¹ * M) := by
      have h5 : Q⁻¹ * (Q * B) = Q⁻¹ * (P * B * X⁻¹ * M) := by rw [h_complexity_eq]
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ q_rewrite, h_p_def_2] at h5
      calc B = Q⁻¹ * (Q * S * B * X⁻¹ * M) := h5
        _ = S * B * (X⁻¹ * M) := by
          simp only [Matrix.mul_assoc]
          rw [Matrix.nonsing_inv_mul_cancel_left _ _ q_rewrite]
    have hKu : IsUnit (X⁻¹ * M).det := by
      rw [det_mul]
      exact (Matrix.isUnit_nonsing_inv_det _ h_det_unit).mul h_mul_vec_zero
    refine ⟨(X⁻¹ * M)⁻¹, ?_⟩
    calc S * B = S * B * ((X⁻¹ * M) * (X⁻¹ * M)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hKu, Matrix.mul_one]
      _ = (S * B * (X⁻¹ * M)) * (X⁻¹ * M)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B * (X⁻¹ * M)⁻¹ := by rw [← hB']

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
