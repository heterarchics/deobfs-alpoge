import Proofs.integral_adjoint_diagonalization
import Proofs.bounded_field_degree_2
import Proofs.bounded_integer_encoding
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix Polynomial almost_complex_lattice_automorphic.L
section
variable {n : ℕ} {Lt : structure_alt_jac n} {F : Type} [Field F] [CharZero F] {h : vec_2 n F}
theorem bounded_linear_form_preservation (n : ℕ) : fast_growing_bounds_algebraic.Y.root_system_parameters (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ w : Fin n → ℤ, ∃ w' : Fin n → ℤ, (∀ a, |w' a| ≤ c) ∧ ∀ a b d, w a + w b = w d ↔ w' a + w' b = w' d :=
  ⟨8 ^ 4 ^ n, fast_growing_bounds_algebraic.evaluation_dense_subset.lattice_vector_bound n⟩
theorem bounded_eigenvector_preservation (n : ℕ) : fast_growing_bounds_algebraic.Y.root_system_parameters (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ (Lt : structure_alt_jac n) (F : Type) [Field F] [CharZero F] h, (transpose_relation Lt ℚ).det ≠ 0 → is_algebraic_int Lt h → ∃ h', is_algebraic_int Lt h' ∧
    (∀ (i : ℤ) x, x ≠ 0 → ad Lt F h' *ᵥ x = (i : F) • x → |i| ≤ c) ∧ ∀ x, ad Lt F h *ᵥ x = 0 ↔ ad Lt F h' *ᵥ x = 0 := by
  obtain ⟨c, hc⟩ := bounded_linear_form_preservation n
  refine ⟨c, fun Lt F _ _ h u z => ?_⟩
  obtain ⟨P, w, h_gaussian_step, e⟩ := z.independent_evaluations_bound
  obtain ⟨w', b, k⟩ := hc w
  obtain ⟨δ, e1⟩ : ∃ δ, δ * P = P * diagonal fun a => (w' a : F) := ⟨_ * P⁻¹, by rw [Matrix.mul_assoc, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 h_gaussian_step).2, Matrix.mul_one]⟩
  have e2 : ∀ a, δ *ᵥ P.col a = (w' a : F) • P.col a := fun a => funext fun i =>
    (congrFun (congrFun e1 i) a).trans (by rw [mul_diagonal, mul_comm]; rfl)
  have g_inverse_lipschitz : ∀ a, ad Lt F (δ *ᵥ P.col a) = δ * ad Lt F (P.col a) - ad Lt F (P.col a) * δ := fun a => mat_eq_from_col_agreement h_gaussian_step fun a' => by
    have := (eigenvalue_from_conjugated_diagonal h_gaussian_step e1 (w' a + w' a') _).2 fun d m => ((k a a' d).1 ((eigenvalue_from_conjugated_diagonal h_gaussian_step (eigenvector_matrix_diagonal_product e) (w a + w a')
      (ad Lt F (P.col a) *ᵥ P.col a')).1 (by
        rw [L.twisted_discriminant, e, e, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]) d m).symm).symm
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, e2, e2, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, Int.cast_add, add_smul,
      add_sub_cancel_right]
  obtain ⟨h', rfl⟩ := algebraic_group_decomposition.to_real_block_matrix.ad_surjective (L := Lt) (det_nonzero_over_Q_implies_K u) (δ := δ) fun x => by
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 h_gaussian_step x
    rw [show P *ᵥ x = ∑ a, x a • P.col a from funext fun i => by simp [mulVec, dotProduct, mul_comm]]
    simp only [mulVec_sum, mulVec_smul, ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, g_inverse_lipschitz, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      Finset.sum_sub_distrib]
  refine ⟨h', ⟨Finset.univ.image w', mat_eq_from_col_agreement h_gaussian_step fun a => ?_⟩, fun i x x0 a => ?_, fun x => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_image_of_mem w' (Finset.mem_univ a)), map_mul, ← mulVec_mulVec, aeval_linear_subtract_scalar, e2, sub_self,
      mulVec_zero, zero_mulVec]
  · obtain ⟨d, m⟩ := Function.ne_iff.1 (show P⁻¹ *ᵥ x ≠ 0 from fun f => x0 (by
      rw [← one_mulVec x, ← (unit_mul_inv_eq_one_p_adic_valuation_galois_2 h_gaussian_step).1, ← mulVec_mulVec, f, mulVec_zero]))
    exact (eigenvalue_from_conjugated_diagonal h_gaussian_step e1 i x).1 a d m ▸ b d
  · have t1 := eigenvalue_from_conjugated_diagonal h_gaussian_step (eigenvector_matrix_diagonal_product e) 0 x
    have t2 := eigenvalue_from_conjugated_diagonal h_gaussian_step e1 0 x
    rw [Int.cast_zero, zero_smul] at t1 t2
    rw [t1, t2]
    exact forall₂_congr fun a _ => by have := k a a a; omega
end
section
variable {n l : ℕ} [hl : Fact l.Prime] {Lt : structure_alt_jac n} {h : vec_2 n ℚ_[l]}
variable {e : Fin n → ℤ} {v : vec_2 n ℚ_[l]} {κ κ' : sq_matrix n ℚ_[l]}
end
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
