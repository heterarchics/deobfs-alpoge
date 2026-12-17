import Proofs.uniformization_admissibility
import Proofs.almost_complex_lattice_data

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace automorphic_transfer_framework.theta_operator_algebra
open Matrix Complex almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over triplet_structure anti_commutes_with_J symm_implies cast_to_complex inverse_sq_list tau_matrix extract_row_from_torus)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (restrict_upper sym)
open theta_series_lie_algebra (submodule_of_sub make_tuple seminorm_axioms orbit_decomposition_axioms complex_conjugation_axioms real_cast_bound_at_level delta_i abs_ev at_5 extended_siegel_domain is_product_function neighborhood_structure g_inverse_lipschitz)
section
variable {g r : ℕ} {R R' : Type} [Field R] [Field R'] (f : R →+* R')
theorem ideal_map_preservation : (J (Fin g) R).map f = J (Fin g) R' := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem embed_single_slice (c : R) (a : matrix_over g R) (v : is_product_function g r R) (S : neighborhood_structure r R) : (submodule_of_sub c a v S).map f = submodule_of_sub (f c) (a.map f) (v.map f) (S.map f) := by
  have := fun i j => show f (J (Fin g) R i j) = _ from congrFun (congrFun (ideal_map_preservation f) i) j
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (g_inverse_lipschitz g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (g_inverse_lipschitz g r).surjective j <;>
    simp [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, this, mul_apply, one_apply, apply_ite f]
theorem multiplicative_theta_operator_algebra {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : real_cast_bound_at_level (A * B) = real_cast_bound_at_level A * real_cast_bound_at_level B := Matrix.map_mul (f := ofRealHom)
end
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜] {H H₀ X : 𝒜}
theorem kappa_injective (h : H * H = -1) : (H - I • 1) * H = -I • (H - I • 1) ∧ H * (H + I • 1) = I • (H + I • 1) ∧
    (H - I • 1) * (H + I • 1) = 0 ∧ (H + I • 1) * (H - I • 1) = 0 := by
  simp only [sub_mul, mul_add, add_mul, mul_sub, h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> match_scalars <;> simp
theorem matrix_right_inverse (h : H * H = -1) (Z : 𝒜) : (H - I • 1) * (H * Z - Z * H + (2 * I) • Z) * (H + I • 1) = 0 := by
  obtain ⟨a, b, -⟩ := kappa_injective h
  generalize H - I • 1 = P at *
  generalize H + I • 1 = Q at *
  rw [mul_add, mul_sub, ← mul_assoc, a, add_mul, sub_mul, mul_assoc P (Z * H), mul_assoc Z, b]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  module
theorem matrix_left_inverse (h : H * H = -1) (e : H * X - X * H = -(2 * I) • X) : H * X = -I • X ∧ X * H = I • X := by
  have a : H * _ = H * _ := congrArg (H * ·) e
  have b : _ * H = _ * H := congrArg (· * H) e
  rw [mul_sub, ← mul_assoc, h, mul_smul_comm, neg_one_mul] at a
  rw [sub_mul, mul_assoc X, h, smul_mul_assoc, mul_neg_one, mul_assoc] at b
  have s : H * X + X * H = 0 := (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1
    (by linear_combination (norm := module) a + b)
  exact ⟨by linear_combination (norm := module) (2 : ℂ)⁻¹ • e + (2 : ℂ)⁻¹ • s,
    by linear_combination (norm := module) (2 : ℂ)⁻¹ • s - (2 : ℂ)⁻¹ • e⟩
theorem unit_shift_lemma (h : H * H = -1) (h₀ : H₀ * H₀ = -1) (u : IsUnit (H + H₀)) (x : X * H₀ = I • X) {c : ℂ}
    (e : (H - I • 1) * (c • H₀ + X) * (H + I • 1) = 0) : (H - I • 1) * (c • (H₀ + I • 1) + X) = 0 := u.mul_left_eq_zero.1 (by
  rw [show H + H₀ = (H + I • 1) + (H₀ - I • 1) by abel, mul_add _ (H + I • 1), mul_assoc _ _ (H₀ - I • 1), add_mul _ X, smul_mul_assoc,
    (kappa_injective h₀).2.2.2, mul_sub X, x, mul_smul_comm, mul_one, sub_self, smul_zero, add_zero, mul_zero, add_zero, smul_add, add_right_comm,
    mul_add _ _ (c • I • 1), add_mul _ _ (H + I • 1), e, mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc,
    (kappa_injective h).2.2.1, smul_zero, smul_zero, add_zero])
end
variable {g r : ℕ} {T T' : triplet_structure (g + r)}
section
variable {R : Type} [Field R] {c : R} {a : matrix_over g R} {v : is_product_function g r R} {S : neighborhood_structure r R} {X : matrix_over (g + r) R}
def block_extract_lower_right {R : Type} (X : matrix_over (g + r) R) : neighborhood_structure r R := X.submatrix (fun i => g_inverse_lipschitz g r (.inr (.inl i))) fun j => g_inverse_lipschitz g r (.inr (.inr j))
theorem block_extract_lower_right_recovers_original : block_extract_lower_right (submodule_of_sub c a v S) = S := by ext; simp [block_extract_lower_right, submodule_of_sub, theta_series_lie_algebra.fromBlocks_2]
theorem block_construct_upper_left_entry (i j) : submodule_of_sub c a v S (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inl j)) = a i j := by simp [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2]
theorem inl_inr_extraction (i j) : submodule_of_sub c a v S (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inr (.inr j))) = v i j := by simp [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2]
theorem block_construct_det_nonzero (hc : c ≠ 0) (ha : a.det ≠ 0) : (submodule_of_sub c a v S).det ≠ 0 := by
  rw [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, det_reindex_self]
  intro e
  obtain ⟨u, ne, h⟩ := exists_mulVec_eq_zero_iff.2 e
  obtain ⟨p, l, t, rfl⟩ : ∃ p l t, u = Sum.elim p (Sum.elim l t) :=
    ⟨u ∘ .inl, u ∘ .inr ∘ .inl, u ∘ .inr ∘ .inr, by ext (i | i | i) <;> rfl⟩
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, fromCols_mulVec_sumElim, fromRows_mulVec, zero_mulVec, zero_add,
    smul_mulVec, one_mulVec] at h
  obtain rfl : t = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inr j))
  obtain rfl : p = 0 := eq_zero_of_mulVec_eq_zero ha (funext fun i => by simpa using congrFun h (.inl i))
  obtain rfl : l = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inl j))
  exact ne (by simp)
theorem digit_weighted_with_piecewise_gamma [CharZero R] : X * submodule_of_sub 1 0 0 0 - submodule_of_sub 1 0 0 0 * X = (2 : R) • X ↔ X = submodule_of_sub 0 0 0 (block_extract_lower_right X) := by
  rw [show (submodule_of_sub 1 0 0 0 : matrix_over (g + r) R) = diagonal (Sum.elim 0 (Sum.elim (-1) 1) ∘ (g_inverse_lipschitz g r).symm) by
    ext i j
    obtain ⟨i | i | i, rfl⟩ := (g_inverse_lipschitz g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (g_inverse_lipschitz g r).surjective j <;>
      simp [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, diagonal_apply, one_apply, apply_ite (Neg.neg : R → R)], ← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm (X i j), ← sub_mul, mul_eq_mul_right_iff]
  obtain ⟨i | i | i, rfl⟩ := (g_inverse_lipschitz g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (g_inverse_lipschitz g r).surjective j <;>
    simp [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, block_extract_lower_right] <;> norm_num
end
section
variable (l : inverse_sq_list) (M : seminorm_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) (h : T ∈ extended_siegel_domain g r)
include valuation_integral_closure_convergence h
theorem sigma_mu_first_component_times_inverse : theta_series_lie_algebra.to_onnf_abbrev T * theta_series_lie_algebra.to_onnf_abbrev T = -1 ∧ theta_series_lie_algebra.to_onnf_abbrev T * extract_row_from_torus T = I • extract_row_from_torus T ∧ tau_matrix T * theta_series_lie_algebra.to_onnf_abbrev T = -I • tau_matrix T := by
  have u := (valuation_integral_closure_convergence g r T h).1.isUnit
  refine ⟨?_, (((valuation_integral_closure_convergence g r T h).2.1 _).2 rfl).1, ?_⟩
  · rw [theta_series_lie_algebra.to_onnf_abbrev, mul_assoc, mul_assoc (theta_series_lie_algebra.lifted_char_poly_eval T), mul_assoc (theta_series_lie_algebra.lifted_char_poly_eval T), nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc _ _ (theta_series_lie_algebra.lifted_char_poly_eval T)⁻¹,
      show fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) = (-1 : matrix_over (g + r) ℂ) by
        simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg], neg_one_mul, mul_neg, mul_nonsing_inv _ u]
  · rw [theta_series_lie_algebra.to_onnf_abbrev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show tau_matrix T * theta_series_lie_algebra.lifted_char_poly_eval T * (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) =
      -I • (tau_matrix T * theta_series_lie_algebra.lifted_char_poly_eval T) by
      rw [theta_series_lie_algebra.lifted_char_poly_eval, mul_fromCols, show tau_matrix T * extract_row_from_torus T = 0 by simp [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows], fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp, Matrix.smul_mul, Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one]
include M
theorem T_real_imaginary_parts : (theta_series_lie_algebra.to_onnf_abbrev T).map re = submodule_of_sub 0 (cast_to_complex (delta_i T)) (-(cast_to_complex (delta_i T) * abs_ev T))
    (-((2 : ℝ) • (at_5 T).map im) - (2 : ℝ)⁻¹ • make_tuple (abs_ev T) (cast_to_complex (delta_i T) * abs_ev T)) ∧ (theta_series_lie_algebra.to_onnf_abbrev T).map im = submodule_of_sub 1 0 (abs_ev T) ((2 : ℝ) • (at_5 T).map re) := by
  suffices e : theta_series_lie_algebra.to_onnf_abbrev T = real_cast_bound_at_level _ + I • real_cast_bound_at_level _ by rw [e]; constructor <;> ext <;> simp [real_cast_bound_at_level] <;> rfl
  rw [(valuation_integral_closure_convergence g r T h).2.2.1, show ∀ c a v S, real_cast_bound_at_level (submodule_of_sub c a v S : matrix_over (g + r) ℝ) = _ from embed_single_slice ofRealHom,
    show ∀ c a v S, real_cast_bound_at_level (submodule_of_sub c a v S : matrix_over (g + r) ℝ) = _ from embed_single_slice ofRealHom, ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
  generalize cast_to_complex (delta_i T) * abs_ev T = w
  generalize make_tuple (abs_ev T) w = b
  congr 1
  · simp
  all_goals ext; apply Complex.ext <;> simp [real_cast_bound_at_level]
include l
theorem T_imaginary_real_commutator : (theta_series_lie_algebra.to_onnf_abbrev T).map im * (theta_series_lie_algebra.to_onnf_abbrev T).map re - (theta_series_lie_algebra.to_onnf_abbrev T).map re * (theta_series_lie_algebra.to_onnf_abbrev T).map im = submodule_of_sub 0 0 0 ((4 : ℝ) • (at_5 T).map im) := by
  rw [(T_real_imaginary_parts M valuation_integral_closure_convergence h).1, (T_real_imaginary_parts M valuation_integral_closure_convergence h).2, ((M g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [anti_commutes_with_J]) ((l g).1 (delta_i T) h.2).2.1,
    show ∀ w, make_tuple (abs_ev T) (-w) = -make_tuple (abs_ev T) w from fun w => by simp [make_tuple, sub_eq_add_neg, add_comm]]
  congr 1
  · simp
  · simp
  · module
variable (h' : T' ∈ extended_siegel_domain g r)
include h'
theorem T_plus_T_prime_is_unit : IsUnit (theta_series_lie_algebra.to_onnf_abbrev T + theta_series_lie_algebra.to_onnf_abbrev T') := by
  rw [(valuation_integral_closure_convergence g r T h).2.2.1, (valuation_integral_closure_convergence g r T' h').2.2.1, ← one_smul ℂ (submodule_of_sub I (real_cast_bound_at_level (cast_to_complex (delta_i T'))) _ _), ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1,
    isUnit_iff_isUnit_det]
  refine (block_construct_det_nonzero (by simp [← two_mul]) ?_).isUnit
  have p := (((l g).1 (delta_i T) h.2).2.2.1.add ((l g).1 (delta_i T') h'.2).2.2.1).det_pos.ne'
  rw [matrix_quadratic_form_bounds.neg_j_times_tau, matrix_quadratic_form_bounds.neg_j_times_tau, ← neg_add, ← mul_add, ← neg_mul, det_mul] at p
  rw [one_smul, show real_cast_bound_at_level (cast_to_complex (delta_i T)) + real_cast_bound_at_level (cast_to_complex (delta_i T')) = ofRealHom.mapMatrix (cast_to_complex (delta_i T) + cast_to_complex (delta_i T')) from
    (map_add ofRealHom.mapMatrix _ _).symm,
    ← RingHom.map_det]
  exact ofReal_ne_zero.2 (right_ne_zero_of_mul p)
theorem T_prime_commutation_relation {S : neighborhood_structure r ℂ} (e : theta_series_lie_algebra.to_onnf_abbrev T' = theta_series_lie_algebra.to_onnf_abbrev T + (submodule_of_sub 0 0 0 S * theta_series_lie_algebra.to_onnf_abbrev T - theta_series_lie_algebra.to_onnf_abbrev T * submodule_of_sub 0 0 0 S)) :
    delta_i T' = delta_i T ∧ abs_ev T' = abs_ev T ∧ at_5 T' = at_5 T + S := by
  have p : anti_commutes_with_J (real_cast_bound_at_level (cast_to_complex (delta_i T))) := by
    have := congrArg ofRealHom.mapMatrix ((l g).1 _ h.2).2.1
    rwa [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply _ (J _ _), ideal_map_preservation] at this
  rw [(valuation_integral_closure_convergence g r T h).2.2.1, (valuation_integral_closure_convergence g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [anti_commutes_with_J]) p, ← one_smul ℂ (submodule_of_sub 0 _ _ _),
    ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : delta_i T' = delta_i T := (l g).2.1 h'.2 h.2 (Matrix.map_injective ofReal_injective
    (show real_cast_bound_at_level (cast_to_complex (delta_i T')) = real_cast_bound_at_level (cast_to_complex (delta_i T)) by simpa using e.2.1))
  have b : abs_ev T' = abs_ev T := Matrix.ext fun i j => by simpa [real_cast_bound_at_level] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, show ∀ w : is_product_function g r ℂ, make_tuple 0 w = 0 from fun w => by simp [make_tuple]] at c
  exact ⟨a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by linear_combination (norm := module) c)⟩
end
theorem row (valuation_integral_closure_convergence : complex_conjugation_axioms) (h : T ∈ extended_siegel_domain g r) (h' : T' ∈ extended_siegel_domain g r) {X : matrix_over (g + r) ℂ} (p1 : (theta_series_lie_algebra.to_onnf_abbrev T' + I • 1) * X = 0)
    (p2 : (theta_series_lie_algebra.to_onnf_abbrev T - I • 1) * (theta_series_lie_algebra.to_onnf_abbrev T' + I • 1 + X) = 0) (i) : let V := (theta_series_lie_algebra.to_onnf_abbrev T' + I • 1 + X) * extract_row_from_torus T'
    V.toRows₂ᵀ.det ≠ 0 ∧ V.toRows₂ᵀ *ᵥ T i = V.toRows₁ i := by
  have q_bracket_bound := congrArg (fun P : matrix_over (g + r) ℂ => tau_matrix T * P * extract_row_from_torus T') p2
  beta_reduce at q_bracket_bound
  have pm_identity : (theta_series_lie_algebra.to_onnf_abbrev T' + I • 1) * extract_row_from_torus T' = (I + I) • extract_row_from_torus T' := by
    rw [Matrix.add_mul, (sigma_mu_first_component_times_inverse valuation_integral_closure_convergence h').2.1, Matrix.smul_mul, Matrix.one_mul, add_smul]
  have ev_negation_identity : (theta_series_lie_algebra.to_onnf_abbrev T' + I • 1) * ((theta_series_lie_algebra.to_onnf_abbrev T' + I • 1 + X) * extract_row_from_torus T') = ((I + I) * (I + I)) • extract_row_from_torus T' := by
    rw [← Matrix.mul_assoc, mul_add _ _ X, p1, add_zero, Matrix.mul_assoc, pm_identity, Matrix.mul_smul, pm_identity, smul_smul]
  rw [← Matrix.mul_assoc, Matrix.mul_sub, (sigma_mu_first_component_times_inverse valuation_integral_closure_convergence h).2.2, Matrix.mul_smul, Matrix.mul_one, ← sub_smul, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.mul_zero, Matrix.zero_mul, smul_eq_zero_iff_right (by simp [Complex.ext_iff]; norm_num)] at q_bracket_bound
  generalize (theta_series_lie_algebra.to_onnf_abbrev T' + I • 1 + X) * extract_row_from_torus T' = V at *
  rw [← fromRows_toRows V, tau_matrix, fromCols_mul_fromRows, one_mul, neg_mul, add_neg_eq_zero] at q_bracket_bound
  refine ⟨fun d => ?_, by rw [q_bracket_bound, mulVec_transpose]; rfl⟩
  obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 ((det_transpose _).symm.trans d)
  have := congrArg (· *ᵥ c) ev_negation_identity
  beta_reduce at this
  rw [← mulVec_mulVec, ← fromRows_toRows V, fromRows_mulVec, q_bracket_bound, ← mulVec_mulVec, q, mulVec_zero, Sum.elim_zero_zero, mulVec_zero] at this
  exact ne (funext fun j => by simpa [extract_row_from_torus, smul_mulVec, fromRows_mulVec, ← two_mul] using congrFun this (.inr j))
end automorphic_transfer_framework.theta_operator_algebra
