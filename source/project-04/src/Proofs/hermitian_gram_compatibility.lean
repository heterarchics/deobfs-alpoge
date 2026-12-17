import Proofs.density_matrix_constructions
import Proofs.hermitian_quadratic_forms_2

noncomputable section

open Matrix

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.smooth_approximation_tools_2.hermitian_matrix_identities.linear_map_quadratic_form_extension

open bounded_height_framework.main_multivariable_approximation
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.density_matrix_constructions
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.hermitian_quadratic_form_identities

private theorem linear_map_extension_from_relation {N P R : ℕ} {s : Fin R → complex_vector_main_multivariable_approximation N} {w : Fin R → complex_vector_main_multivariable_approximation P}
    (existence_of_differentiable_determinant_function : ∀ d : complex_vector_main_multivariable_approximation R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0) :
    ∃ G : complex_vector_main_multivariable_approximation P →ₗ[ℂ] complex_vector_main_multivariable_approximation N, ∀ d : complex_vector_main_multivariable_approximation R, G (∑ i, d i • w i) = ∑ i, d i • s i := by
  set W := Fintype.linearCombination ℂ w with hW
  set F := Fintype.linearCombination ℂ s with hF
  have hle : LinearMap.ker W ≤ LinearMap.ker F := fun d hd => by
    simp only [LinearMap.mem_ker, hW, hF, Fintype.linearCombination_apply] at hd ⊢
    exact existence_of_differentiable_determinant_function d hd
  obtain ⟨G, hG⟩ := LinearMap.exists_extend ((LinearMap.ker W).liftQ F hle ∘ₗ W.quotKerEquivRange.symm.toLinearMap)
  refine ⟨G, fun d => ?_⟩
  have h1 := LinearMap.congr_fun hG ⟨W d, LinearMap.mem_range_self W d⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply] at h1
  simpa only [hW, hF, Fintype.linearCombination_apply] using h1

private theorem quadratic_form_matrix_factorization {N P : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin P) ℂ) (v : complex_vector_main_multivariable_approximation P) : product_upper_set (Gᴴ * H * G) v = product_upper_set H (G *ᵥ v) := by
  unfold product_upper_set
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem gram_matrix_compatibility {N P R : ℕ} (G : Matrix (Fin N) (Fin P) ℂ) (w : Fin R → complex_vector_main_multivariable_approximation P)
    (h : Matrix (Fin R) (Fin R) ℂ) : G * density_matrix_from_vectors w h * Gᴴ = density_matrix_from_vectors (fun i => G *ᵥ w i) h := by
  unfold density_matrix_from_vectors
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

theorem hermitian_trace_identity {N P R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    {h : Matrix (Fin R) (Fin R) ℂ} {u : complex_vector_main_multivariable_approximation P} {s : Fin R → complex_vector_main_multivariable_approximation N} {w : Fin R → complex_vector_main_multivariable_approximation P}
    {c : Fin n → complex_vector_main_multivariable_approximation R} (hu : squared_norm_sum_main_multivariable_approximation u = 1) (hH : H.IsHermitian) (hh : h.IsHermitian)
    (existence_of_differentiable_determinant_function : ∀ d : complex_vector_main_multivariable_approximation R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0)
    (hu0 : ∃ d : complex_vector_main_multivariable_approximation R, ∑ i, d i • w i = u ∧ H *ᵥ ∑ i, d i • s i = 0)
    (hb : ∀ ξ : complex_vector_main_multivariable_approximation P, ξ ⬝ᵥ u = 0 → squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ ∑ i, c j i • w i) = product_upper_set h fun i => ξ ⬝ᵥ w i) :
    ∑ j, product_upper_set H (∑ i, c j i • s i) = (H * density_matrix_from_vectors s h).trace.re := by
  classical
  obtain ⟨G, hG⟩ := linear_map_extension_from_relation existence_of_differentiable_determinant_function
  set type_g := LinearMap.toMatrix' G with measurable_g
  have h_group : ∀ v, type_g *ᵥ v = G v := fun v => LinearMap.toMatrix'_mulVec G v
  have h_poly_weight_bounded : ∀ i, type_g *ᵥ w i = s i := fun i => by
    have := hG (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [h_group, this]
  obtain ⟨d, hdu, d_le_h⟩ := hu0
  have h_apply_9 : (type_gᴴ * H * type_g).IsHermitian := isHermitian_conjTranspose_mul_mul type_g hH
  have h_intertwining_zero : (type_gᴴ * H * type_g) *ᵥ u = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h_group, ← hdu, hG, d_le_h, Matrix.mulVec_zero]
  have key := hermitian_quadratic_form_identity hu h_apply_9 h_intertwining_zero hh hb
  have hL : ∀ j, product_upper_set (type_gᴴ * H * type_g) (∑ i, c j i • w i) = product_upper_set H (∑ i, c j i • s i) := fun j => by
    rw [quadratic_form_matrix_factorization, h_group, hG]
  simp only [hL] at key
  rw [key, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    gram_matrix_compatibility]
  simp only [h_poly_weight_bounded]

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.smooth_approximation_tools_2.hermitian_matrix_identities.linear_map_quadratic_form_extension
