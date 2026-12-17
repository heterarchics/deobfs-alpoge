import Proofs.posdef_matrix_conjugation
import Proofs.polynomial_growth_subalgebra_3

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.analytic_matrix_symplectic
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S Set
open matrix_quadratic_form_bounds (matrix_over anti_commutes_with_J symm_implies cast_to_complex inverse_sq_list triplet_structure)
open theta_series_lie_algebra (submodule_of_sub make_tuple six_zero_instance submatrix_top_left_sum_type real_cast_bound_at_level extended_siegel_domain delta_i abs_ev at_5 seminorm_axioms symplectic_embedding_axioms orbit_decomposition_axioms complex_conjugation_axioms is_product_function neighborhood_structure)
open NormedSpace (exp)
variable {n g r : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} {D : theta_structure_torus_fourier_theta_series n} {ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ} {τ τ₀ : triplet_structure g} {x y y₀ v t : vec_2 n ℝ} {s μ μ₀ : vec_2 n ℂ}
  {T T₀ : triplet_structure (g + r)} {γ γ' : matrix_over g ℝ} {p p' : matrix_over (g + r) ℝ} {a a' : sq_matrix n ℝ} {b : is_product_function g r ℝ} {c : neighborhood_structure r ℝ}

theorem symplectic_conjugation_existence (l : inverse_sq_list) (h : τ ∈ symm_implies g) (m : γ ∈ symplecticGroup (Fin g) ℝ) (e : γ * γ' = 1) : ∃ τ' ∈ symm_implies g, cast_to_complex τ' = γ * cast_to_complex τ * γ' := by
  obtain ⟨c0_prime_bound, -, single_element_monomial, -⟩ := (l g).1 τ h
  have e' := mul_eq_one_comm.1 e
  have q := SymplecticGroup.mem_iff'.1 m
  have etale_and_subring := congrArg transpose e
  rw [transpose_mul, transpose_one] at etale_and_subring
  refine square_neg_one_in_torus (by linear_combination (norm := noncomm_ring) γ * cast_to_complex τ * e' * cast_to_complex τ * γ' + γ * c0_prime_bound * γ' - e) ?_
  convert single_element_monomial.conjTranspose_mul_mul_same (B := γ') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e')) using 1
  rw [conjTranspose_eq_transpose_of_trivial, matrix_quadratic_form_bounds.neg_j_times_tau]
  linear_combination (norm := noncomm_ring) etale_and_subring * J (Fin g) ℝ * γ * cast_to_complex τ * γ' - γ'ᵀ * q * cast_to_complex τ * γ'
open scoped Matrix.Norms.Operator in
theorem exponential_adjoint_symplectic_factorization {L : structure_alt_jac n} (π : vec_2 n ℝ →ₗ[ℝ] matrix_over g ℝ) (h : ∀ x y, π (ad L ℝ x *ᵥ y) = π x * π y - π y * π x) {Y : vec_2 n ℝ}
    (s : anti_commutes_with_J (π Y)) (y : vec_2 n ℝ) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ π (exp (ad L ℝ Y) *ᵥ y) = γ * π y * γ' := by
  have i : exp (-π Y) * exp (π Y) = 1 := euler_ode_trivial_solution ℝ (π Y)
  have i' := mul_eq_one_comm.1 i
  have : exp (-π Y) * π (exp ((1 : ℝ) • ad L ℝ Y) *ᵥ y) * exp (π Y) = π (exp ((0 : ℝ) • ad L ℝ Y) *ᵥ y) :=
    ode_submodule_invariance (𝕂 := ℝ) (π Y) (φ := fun t => π (exp (t • ad L ℝ Y) *ᵥ y)) fun t =>
    ((LinearMap.toContinuousLinearMap (π ∘ₗ (mulVecBilin ℝ ℝ).flip y)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (ad L ℝ Y) t)).congr_deriv ((congrArg π (mulVec_mulVec y (ad L ℝ Y) (exp (t • ad L ℝ Y))).symm).trans (h Y _))
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  refine ⟨exp (π Y), SymplecticGroup.mem_iff'.2 ?_, _, i', by rw [← this, ← mul_assoc, ← mul_assoc, i', one_mul, mul_assoc, i', mul_one]⟩
  have c : SemiconjBy (J (Fin g) ℝ) (-π Y) (π Y)ᵀ := (mul_neg _ _).trans (eq_neg_of_add_eq_zero_left s).symm
  have c' : J (Fin g) ℝ * exp (-π Y) = (exp (π Y))ᵀ * J (Fin g) ℝ := c.exp_right.eq.trans (congrArg (· * _) (Matrix.exp_transpose _))
  rw [← c', mul_assoc, i, mul_one]
theorem opaque_set_is_preconnected : IsPreconnected (symm_implies g) := Convex.isPreconnected (convex_iff_forall_pos.2 fun A a B b s t hs ht _ =>
  ⟨(a.1.smul s).add (b.1.smul t), by convert (a.2.smul hs).add (b.2.smul ht) using 1; ext; simp⟩)
variable (ρ) in
def iInf_mem_x : vec_2 n ℝ →ₗ[ℝ] matrix_over g ℝ where
  toFun x := submatrix_top_left_sum_type (rank_in_subset ρ ℝ x)
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl
theorem complex_map_of_real_eq_map_of_real_hom (x : vec_2 n ℝ) : rank_in_subset ρ ℂ (unit_conjugate x) = (rank_in_subset ρ ℝ x).map ofRealHom := (rho_map_commutes_ring_hom ofRealHom x).symm
theorem real_part_of_complex_map_eq_map_im (x : vec_2 n ℂ) : rank_in_subset ρ ℝ (imLm ∘ x) = (rank_in_subset ρ ℂ x).map im := by ext; simp [as_sum_smul, map_int_poly_to_rat, Matrix.sum_apply]
theorem local_data_structure_p_adic_valuation_galois_2.mul (h : local_data_structure_p_adic_valuation_galois_2 ρ ℝ p a) (h' : local_data_structure_p_adic_valuation_galois_2 ρ ℝ p' a') : local_data_structure_p_adic_valuation_galois_2 ρ ℝ (p * p') (a * a') :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2.1, h.2.1], fun x => by
    rw [← mulVec_mulVec, ← mul_assoc, h.2.2, mul_assoc, h'.2.2, mul_assoc]⟩
theorem local_data_structure_p_adic_valuation_galois_2.lift_mul_invariance (h : local_data_structure_p_adic_valuation_galois_2 ρ ℝ p a) : IsUnit p := (isUnit_iff_isUnit_det p).2 (SymplecticGroup.symplectic_det h.1)
def derivation_basis_structure (D : theta_structure_torus_fourier_theta_series n) (ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ) (T : triplet_structure (g + r)) (μ : vec_2 n ℂ) : Prop := ∃ y v s, tau_membership_condition ρ (delta_i T) y ∧
  rank_in_subset ρ ℝ v = submodule_of_sub 0 0 (abs_ev T) 0 ∧ rank_in_subset ρ ℂ s = submodule_of_sub 0 0 0 (at_5 T) ∧ μ = iterated_twist D y v s
namespace rho_structure
variable (P : rho_structure 𝔲 D ρ) (M : seminorm_axioms) (l : inverse_sq_list)
include P
theorem is_lift_unique (h : local_data_structure_p_adic_valuation_galois_2 ρ ℝ p a) (h' : local_data_structure_p_adic_valuation_galois_2 ρ ℝ p a') : a = a' :=
  eigenvector_separation fun x => P.rho_map_injective (h.lift_mul_invariance.mul_left_injective ((h.2.2 x).trans (h'.2.2 x).symm))
theorem ad_mul_vec_swap_right (h : local_data_structure_p_adic_valuation_galois_2 ρ ℝ p a) : parabolic_automorphism_structure D.L a := fun x => eigenvector_separation fun y => P.rho_map_injective (h.lift_mul_invariance.mul_left_injective (by
  simp only [← mulVec_mulVec, P.rho_ad_bracket_antisymmetry, sub_mul, mul_assoc, h.2.2, mul_sub]
  simp only [← mul_assoc, h.2.2]))
include M
theorem real_linear_map_preserves_commutator (x y : vec_2 n ℝ) : iInf_mem_x ρ (ad D.L ℝ x *ᵥ y) = iInf_mem_x ρ x * iInf_mem_x ρ y - iInf_mem_x ρ y * iInf_mem_x ρ x := by
  obtain ⟨_, _, _, _, -, -, e⟩ := P.ex M x
  obtain ⟨_, _, _, _, -, -, e'⟩ := P.ex M y
  simp only [iInf_mem_x, LinearMap.coe_mk, AddHom.coe_mk, P.rho_ad_bracket_decomposition_formula M e e', e, e', mk_diagonal_entry M]
theorem opaque_satisfies_relation_at_tau (h : is_admissible_sub D y) (q : τ ∈ symm_implies g) (e : iInf_mem_x ρ y = (2 : ℝ)⁻¹ • cast_to_complex τ) : tau_membership_condition ρ τ y := by
  obtain ⟨c, a, u⟩ := (P.g_at_base M).1 h.1
  obtain ⟨z, w⟩ := P.surj_onto_image M (0 : ℝ) zero_is_symplectic 0 isSymm_one
  have := P.rho_ad_bracket_decomposition_formula M u w
  rw [h.2.2.2 z ((P.pair_with_shift M).2 ⟨_, w⟩), map_zero, ← mk_zero_x M, tuple_eq_iff M] at this
  exact ⟨q, u.trans ((tuple_eq_iff M).2 ⟨or_iff_not_imp_left.2 fun height_zero_real => by
    simpa [make_tuple] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero height_zero_real⟩) ⟨0, Nat.pos_of_ne_zero height_zero_real⟩,
      (mk_diagonal_entry M).symm.trans ((congrArg submatrix_top_left_sum_type u).symm.trans e), rfl, rfl⟩)⟩
theorem imaginary_part_complex_map_eq_map_im {S : triplet_structure r} (e : rank_in_subset ρ ℂ s = submodule_of_sub 0 0 0 S) : rank_in_subset ρ ℝ (imLm ∘ s) = submodule_of_sub 0 0 0 (S.map im) := by
  obtain ⟨S', q⟩ := (P.pair_with_shift M).1 (real_part_preserves_grading imLm ((P.pair_with_shift M).2 ⟨_, e⟩))
  rw [q, show S' = S.map im from Matrix.ext fun i j => by rw [← mk_apply_off_diag (c := 0) (a := (0 : matrix_over g ℝ)) (v := 0) (S := S'), ← q, real_part_of_complex_map_eq_map_im, e, map_apply, mk_apply_off_diag, map_apply]]
include l
theorem exists_relation_at_tau (h : τ ∈ symm_implies g) : ∃ y, tau_membership_condition ρ τ y := (P.surj_onto_image M 0 (by
  rw [anti_commutes_with_J, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, ((l g).1 τ h).2.1, smul_zero]) 0 isSymm_zero).imp fun _ e => ⟨h, e⟩
theorem conj (h₀ : tau_membership_condition ρ τ₀ y₀) (m : y ∈ has_relatively_compact_range D y₀) :
    ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ iInf_mem_x ρ y = (2 : ℝ)⁻¹ • (γ * cast_to_complex τ₀ * γ') := by
  obtain ⟨Y, -, -, rfl⟩ := orbit_characterization_via_exp (P.nondegenerate_implies_pure M l h₀) m
  obtain ⟨_, _, _, _, s, -, e⟩ := P.ex M Y
  obtain ⟨γ, u, γ', v, w⟩ := exponential_adjoint_symplectic_factorization (iInf_mem_x ρ) (P.real_linear_map_preserves_commutator M) (Y := Y) (((congrArg submatrix_top_left_sum_type e).trans (mk_diagonal_entry M)).symm ▸ s :) y₀
  exact ⟨γ, u, γ', v, by rw [w, show iInf_mem_x ρ y₀ = _ from (congrArg submatrix_top_left_sum_type h₀.2).trans (mk_diagonal_entry M), mul_smul_comm, smul_mul_assoc]⟩
theorem prod_X_sub_C (h₀ : tau_membership_condition ρ τ₀ y₀) : y ∈ has_relatively_compact_range D y₀ ↔ ∃ τ, tau_membership_condition ρ τ y := by
  refine ⟨fun m => ?_, fun ⟨τ, h⟩ => ?_⟩
  · obtain ⟨γ, u, γ', v, w⟩ := P.conj M l h₀ m
    obtain ⟨τ, q, e⟩ := symplectic_conjugation_existence l h₀.1 u v
    exact ⟨τ, P.opaque_satisfies_relation_at_tau M (has_relatively_compact_range.nondegenerate_implies_pure m) q (e ▸ w)⟩
  obtain ⟨Λ, k⟩ := (rank_in_subset ρ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.rho_map_injective)
  let E : matrix_over g ℝ →ₗ[ℝ] matrix_over (g + r) ℝ := ⟨⟨fun a => submodule_of_sub 0 a 0 0, fun _ _ => by simp [tuple_add M]⟩, fun _ _ => by simp [tuple_smul M]⟩
  have f : ∀ {τ y}, tau_membership_condition ρ τ y → (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • cast_to_complex τ) = y := fun h => (congrArg Λ h.2.symm).trans (LinearMap.congr_fun k _)
  refine (opaque_set_is_preconnected.image (fun τ => (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • cast_to_complex τ)) ((Λ ∘ₗ E).continuous_of_finiteDimensional.comp_continuousOn
    ((l g).2.2.1.const_smul (2 : ℝ)⁻¹))).subset_connectedComponentIn ⟨τ₀, h₀.1, f h₀⟩ ?_ ⟨τ, h.1, f h⟩
  rintro _ ⟨τ, q, rfl⟩
  obtain ⟨y, h⟩ := P.exists_relation_at_tau M l q
  exact (congrArg (is_admissible_sub D) (f h)).mpr (P.nondegenerate_implies_pure M l h)
variable (block_matrix_type : orbit_decomposition_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms)
include valuation_integral_closure_convergence
theorem mem_open_map_mul (q : T ∈ extended_siegel_domain g r) (h : derivation_basis_structure D ρ T μ) : shift_le_x ρ T μ := by
  obtain ⟨y, v, s, h, ev, twisted_eval_hom, rfl⟩ := h
  have successor_index_selector : rank_in_subset ρ ℂ (unit_conjugate y) = submodule_of_sub 0 ((2 : ℂ)⁻¹ • real_cast_bound_at_level (cast_to_complex (delta_i T))) 0 0 := by
    rw [complex_map_of_real_eq_map_of_real_hom, h.2, map_ring_hom_special_eigenspace_transform_2, tuple_eq_iff M]; exact ⟨by simp, by ext; simp [real_cast_bound_at_level], by simp, by simp⟩
  have exists_derivative_operator : rank_in_subset ρ ℂ (unit_conjugate v) = submodule_of_sub 0 0 (real_cast_bound_at_level (abs_ev T)) 0 := by rw [complex_map_of_real_eq_map_of_real_hom, ev, map_ring_hom_special_eigenspace_transform_2, tuple_eq_iff M]; exact ⟨by simp, by simp, rfl, by simp⟩
  have bound_iterated := P.rho_ad_bracket_decomposition_formula M successor_index_selector exists_derivative_operator
  refine ⟨q, ?_⟩
  rw [(valuation_integral_closure_convergence g r T q).2.2.1, expansion_special_eigenspace_transform (P.nondegenerate_implies_pure M l h) ((P.submatrix_is_type_A M).2 ⟨_, ev⟩) ((P.pair_with_shift M).2 ⟨_, twisted_eval_hom⟩), m₀, sub_eq_add_neg (_ • unit_conjugate y),
    show real_cast_bound_at_level (make_tuple _ _) = make_tuple (real_cast_bound_at_level _) (real_cast_bound_at_level _) from symplectic_pairing_map_ring_hom ofRealHom _ _, complexify_preserves_matrix_mul]
  simp only [map_add, map_neg, map_smul, P.rho_ad_bracket_decomposition_formula M exists_derivative_operator bound_iterated, bound_iterated, successor_index_selector, exists_derivative_operator, twisted_eval_hom, P.scaled_matrix_entry M, tuple_smul M, mk_neg_x M, tuple_add M, tuple_eq_iff M]
  simp only [make_tuple, Matrix.smul_mul, Matrix.mul_smul, transpose_smul, Matrix.zero_mul, Matrix.mul_zero, transpose_zero, smul_zero,
    zero_smul, sub_zero, add_zero, zero_add, neg_zero, mul_zero, sub_self]
  refine ⟨.inr (by ring), ?_, ?_, ?_⟩ <;> match_scalars <;> ring_nf <;> norm_num [I_sq]
include block_matrix_type
theorem co (h : shift_le_x ρ T μ) : derivation_basis_structure D ρ T μ := by
  obtain ⟨y, a⟩ := P.exists_relation_at_tau M l h.1.2
  obtain ⟨v, b⟩ := P.surj_onto_image M (0 : ℝ) zero_is_symplectic (abs_ev T) isSymm_zero
  obtain ⟨s, c⟩ := P.surj_onto_image M (0 : ℂ) zero_is_symplectic 0 ((block_matrix_type g r).1 T h.1).2.1
  exact ⟨y, v, s, a, b, c, P.rho_map_injective (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero)
    (h.2.symm.trans (P.mem_open_map_mul M l valuation_integral_closure_convergence h.1 ⟨y, v, s, a, b, c, rfl⟩).2))⟩
theorem special_mu_set (h₀ : shift_le_x ρ T₀ μ₀) : μ₀ ∈ special_mu_set D ∧ ∀ μ, μ ∈ affine_set D μ₀ ↔ ∃ T, shift_le_x ρ T μ := by
  obtain ⟨y₀, v₀, s₀, h, boolean_component_weight, hs, rfl⟩ := P.co M l block_matrix_type valuation_integral_closure_convergence h₀
  have u := (P.submatrix_is_type_A M).2 ⟨_, boolean_component_weight⟩
  have w := (P.pair_with_shift M).2 ⟨_, hs⟩
  refine ⟨⟨_, _, _, P.nondegenerate_implies_pure M l h, u, w, rfl⟩, fun μ => (height_bound_iff_monic_polynomial (P.nondegenerate_implies_pure M l h) u w).trans ⟨?_, fun ⟨T, q⟩ => ?_⟩⟩
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    obtain ⟨τ, a⟩ := (P.prod_X_sub_C M l h).1 a
    obtain ⟨V, b⟩ := (P.submatrix_is_type_A M).1 b
    obtain ⟨S, c⟩ := (P.pair_with_shift M).1 c
    obtain ⟨q, e1, e2, g_inverse_lipschitz, -⟩ := (block_matrix_type g r).2.1 τ a.1 V S (P.closure_transfer_across_spans M c).2
    exact ⟨_, P.mem_open_map_mul M l valuation_integral_closure_convergence q ⟨y, v, s, by rwa [e1], by rwa [e2], by rwa [g_inverse_lipschitz], rfl⟩⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := P.co M l block_matrix_type valuation_integral_closure_convergence q
    exact ⟨y, (P.prod_X_sub_C M l h).2 ⟨_, a⟩, v, (P.submatrix_is_type_A M).2 ⟨_, b⟩, s, (P.pair_with_shift M).2 ⟨_, c⟩, rfl⟩
end rho_structure
theorem special_mu_set (A : main_hypotheses_bundle_automorphic_transfer_framework_3) : hodge_locus_property := fun _ _ _ _ _ _ _ _ P h => P.special_mu_set A.l.seminorm_axioms_2 A.G.f.complexification_tensor_lift A.l.orbit_decomposition_axioms_2 A.l.complex_conjugation_axioms_2 h
end automorphic_transfer_framework.analytic_matrix_symplectic
