import Proofs.homogeneous_variety_dim
import Proofs.polynomial_growth_subring

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure.eigenvalue_lattice_bounds
open Matrix Complex Set automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.gram_matrix_invariance almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)

theorem from_a : property_transfer_with_conjunction := fun lv fr ho D => by
  obtain ⟨B, T, d, c, c0, analytic, ⟨E, e⟩, h⟩ := fr D
  have good_dim : ∀ (F : Matrix (Fin D.n) (Fin (almost_complex_lattice_automorphic.good_dim D.L D.y₀)) ℂ) (u : sq_matrix (almost_complex_lattice_automorphic.good_dim D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  refine ⟨fun y => special_theta_set D B y, fun y u => (h y u).1, fun y F b => ?_, fun Γ le k => ⟨fun f a => ?_, fun f a l ⟨C, hC⟩ => ?_⟩⟩
  · obtain ⟨w, w_is_grade_zero, w_of_EE_identity, -⟩ := ((h y b.1).2.2.2.2.2 F b).2
    refine ⟨w.det⁻¹, inv_ne_zero w_is_grade_zero, fun Γ k f a => (congrArg f w_of_EE_identity).trans ?_⟩
    rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k w_is_grade_zero), mul_comm]
    exact a.wt _ _ (h y b.1).1 w w_is_grade_zero
  · obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((analytic_matrix_coefficient ξ).mul (automorphic_forms_lie_algebra.complex_structure_analytic_matrices.matrix_entrywise_analytic_complex_structure_analytic_matrices.const _)).iInf_mem_x.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩
    · have u' := group_action_preserves_subset lv (le v) u
      obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := ((h _ u').2.2.2.2.2 _ (GL_action_preserves_form (gamma_in_level3_implies_L_property lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w w_is_grade_zero).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (w_of_WEx_identity.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f w_of_EE_identity.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
  · obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((analytic F).2 (v y F b).2)).div ((analytic F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (invertible_matrix_preserves_form b u0)).1, (v y F b).1, good_dim, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, w_of_EE_identity, w_of_WEx_identity⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (GL_action_preserves_form (gamma_in_level3_implies_L_property lv (le t)) b)
      have a3 : d (gl_int_to_matrix_R ℂ γ * of F :) = D.twisted_determinant (integer_cast_bound_at_level D γ) y * d F :=
        (congrArg d ((congrArg (gl_int_to_matrix_R ℂ γ * ·) w_of_EE_identity).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((good_dim _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) w_of_WEx_identity.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 w_is_grade_zero
      have g : ‖((of F)ᴴ * transpose_relation D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (almost_complex_lattice_automorphic.good_dim D.L D.y₀)) ℂ => ‖(Gᴴ * transpose_relation D.L ℂ * G).det‖) w_of_EE_identity).trans
          ((automorphic_forms_lie_algebra.gram_matrix_invariance.inner_product_of_Z_up (special_theta_set D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * transpose_relation D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, w_of_WEx_identity, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := ((h y u).2.2.2.2.2 _ (h y u).1).2
      have o := mul_left_cancel₀ (v y _ (h y u).1).2 (((good_dim _ w).symm.trans (congrArg d w_of_EE_identity.symm)).trans (mul_one _).symm)
      show φ (T (special_theta_set D B y)) / d (special_theta_set D B y) ^ k = _
      rw [(v y _ (h y u).1).1, w_of_WEx_identity.trans o, one_pow, div_one]

end almost_complex_lattice_automorphic.derivation_basis_structure.eigenvalue_lattice_bounds
