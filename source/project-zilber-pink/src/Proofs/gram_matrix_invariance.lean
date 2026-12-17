import Proofs.adjoint_lie_algebra_2

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra.gram_matrix_invariance
open Matrix Complex automorphic_forms automorphic_forms.sl2_triple_structure_analytic_structural_axioms automorphic_forms_lie_algebra.B
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie fin_g_coproduct multiplicative_action_instance den is_eigenvalue_condition h_omega_set symm_implies cast_to_complex toR omega_is_good good_sequence_properties product_height real_span_lie mono_order anti_commutes_with_J inverse_sq_list symplectic_action_axiom pade_approximation_main analytic_coordinate_subalgebra neg_j_times_tau compatible_tau_lie shifted_set)
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation special_mu_set affine_set good_dim period_domain_seminorm_axiom_bundle matrix_factorization_of_submodule preserves_structure galois_scheme_definitions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ}

theorem ad_map_ofReal_compat (x : Fin n → ℝ) : (ad L ℝ x).map ofReal = ad L ℂ fun i => x i := by
  ext p q; simp [ad, Matrix.sum_apply]

theorem GL_action_preserves_form {γ : GL (Fin n) ℤ} (h : preserves_structure L J₀ γ) {x : Fin n → ℝ} {F : period_domain_seminorm_axiom_bundle L J₀} (f : matrix_factorization_of_submodule L J₀ x F) :
    matrix_factorization_of_submodule L J₀ (almost_complex_lattice_automorphic.multiplicative_action_instance γ x) (gl_int_to_matrix_R ℂ γ * of F :) := by
  refine ⟨h.2.subset ⟨x, f.1, rfl⟩, ?_, (rank_mul_eq_right_of_isUnit_det (gl_int_to_matrix_R ℂ γ) (of F)
    (isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv γ).1)).trans f.2.2⟩
  show (ad L ℝ (almost_complex_lattice_automorphic.multiplicative_action_instance γ x)).map ofReal * (gl_int_to_matrix_R ℂ γ * of F) = I • (gl_int_to_matrix_R ℂ γ * of F)
  rw [ad_map_ofReal_compat, show (fun i => ((almost_complex_lattice_automorphic.multiplicative_action_instance γ x i : ℝ) : ℂ)) = gl_int_to_matrix_R ℂ γ *ᵥ fun i => (x i : ℂ) from
    funext fun i => by simp [almost_complex_lattice_automorphic.multiplicative_action_instance, mulVec, dotProduct], ← Matrix.mul_assoc, ← ad_int_equivariance h, Matrix.mul_assoc, ← ad_map_ofReal_compat, f.2.1,
    Matrix.mul_smul]

theorem invertible_matrix_preserves_form {x : Fin n → ℝ} {F : period_domain_seminorm_axiom_bundle L J₀} (f : matrix_factorization_of_submodule L J₀ x F) {u : Matrix (Fin (good_dim L J₀)) (Fin (good_dim L J₀)) ℂ}
    (h : u.det ≠ 0) : matrix_factorization_of_submodule L J₀ x (of F * u :) := by
  refine ⟨f.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) h.isUnit).trans f.2.2⟩
  show (ad L ℝ x).map ofReal * (of F * u) = I • (of F * u)
  rw [← Matrix.mul_assoc, f.2.1, Matrix.smul_mul]

theorem of_stab {k : ℕ} {F : Matrix (Fin n) (Fin k) ℂ} (h : F.rank = k) {u v : Matrix (Fin k) (Fin k) ℂ}
    (e : F * u = F * v) : u = v := by
  have a := F.mulVecLin.finrank_range_add_finrank_ker
  rw [show Module.finrank ℂ F.mulVecLin.range = k from h, Module.finrank_fin_fun] at a
  have b := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (show Module.finrank ℂ F.mulVecLin.ker = 0 by omega))
  exact matrix_bilinear_form_injective fun x y => congrArg _ (b (show F *ᵥ u *ᵥ y = F *ᵥ v *ᵥ y by rw [mulVec_mulVec, mulVec_mulVec, e]))

theorem inner_product_of_Z_up {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) (u : Matrix (Fin k) (Fin k) ℂ) :
    ‖((F * u)ᴴ * transpose_relation L ℂ * (F * u)).det‖ = ‖u.det‖ ^ 2 * ‖(Fᴴ * transpose_relation L ℂ * F).det‖ := by
  rw [show (F * u)ᴴ * transpose_relation L ℂ * (F * u) = uᴴ * (Fᴴ * transpose_relation L ℂ * F) * u by
    simp only [conjTranspose_mul, Matrix.mul_assoc], det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
  ring

theorem GL_action_preserves_gram_matrix {γ : GL (Fin n) ℤ} (h : preserves_structure L J₀ γ) {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) :
    (gl_int_to_matrix_R ℂ γ * F)ᴴ * transpose_relation L ℂ * (gl_int_to_matrix_R ℂ γ * F) = Fᴴ * transpose_relation L ℂ * F := by
  conv_rhs => rw [← M_invariant_under_int_symplectic h]
  rw [conjTranspose_mul, show (gl_int_to_matrix_R ℂ γ)ᴴ = (gl_int_to_matrix_R ℂ γ)ᵀ from Matrix.ext fun i j => by simp]
  simp only [Matrix.mul_assoc]

end automorphic_forms_lie_algebra.gram_matrix_invariance
