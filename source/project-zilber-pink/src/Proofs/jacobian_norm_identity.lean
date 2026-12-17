import Proofs.matrix_determinant_quadratic_form
import Proofs.growth_bound_predicates_2
import Proofs.bounded_complexity_conjecture
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (bool_flag_fin4 localized_domain_carrier_is_X equiv_extension_pointwise_iff positive_galois_analytic_approximation zero_mem_V det_conjugation_identity_galois_analytic_approximation digit_weighted_with_piecewise_gamma E iterated_sum_expansion prod_X_sub_C)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x x' y v : vec_2 D.n ℝ} {ξ : vec_2 D.n ℂ}
variable (h : transfer_structure_embedding_tower_proportionality D l r τ B q)
include h
omit h in
theorem domain_regular_jacobian_norm_identity (k : domain_regular_axiom) : jacobian_norm_determinant_identity_matrix_determinant_diophantine_approximation := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (symplectic_structure D (over_morphism_component_properties l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := existence_of_differentiable_determinant_function h k (conjugate_tau (τ y))
  have kappa_injective := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(inner_product_of_Z_up D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.twisted_determinant (proj_second_component D y) x ^ p,
    matrix_entrywise_analytic_complex_structure_analytic_matrices.P.division_preserves_membership ((good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((good_tuple_structure_polynomial_representation_and_determinant_solvers.jet_implies D).pow_mem f1 b)) (differentiability_of_specific_matrix_map _) kappa_injective p, fun x hx => ?_⟩
  obtain ⟨ρ, product_triple_homomorphism, -, n1, shift_two⟩ := existence_of_scaling_factor_rho h hx hy
  have y0_in_domain_X := (reindexed_product_function h hy).2.det_pos
  have g_at_base := beta_characterization_via_ring_hom hy.1
  have matrix_right_inverse := norm_pos_iff.2 (kappa_injective x hx.1)
  replace shift_two := congrArg (· ^ b) shift_two
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast product_triple_homomorphism.le, e, Real.rpow_natCast] at n1 shift_two
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.twisted_determinant (proj_second_component D y) x‖ ^ 2) ^ p * shift_two - (‖(τ x - conjugate_tau (τ y)).det‖ ^ 2) ^ b * n1
variable (k : domain_regular_axiom) {𝒥 : vec_2 D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.smooth_decay_condition 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ‖𝒥 y‖ ^ 2 * inner_product_of_Z_up D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
include k a
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
