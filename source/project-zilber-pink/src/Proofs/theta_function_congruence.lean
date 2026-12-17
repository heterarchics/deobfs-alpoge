import Proofs.gaussian_sum_theta
import Proofs.congruence_lattice_membership

namespace bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities

open Complex Matrix ring_automorphism_lifting.K matrix_quadratic_forms

variable {g : ℕ}

theorem theta_function_even_shift_congruence (τ : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    affine_transform τ (a + (2 : ℝ) • energy_vector l) = affine_transform τ a + (2 : ℂ) • bounded_height_framework.gaussian_theta_transformations.shift_vector τ l.1 l.2 := by
  funext i
  simp only [affine_transform, cast_to_complex, energy_vector, bounded_height_framework.gaussian_theta_transformations.shift_vector, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

theorem two_congruence_implies_lattice_membership_holds_theta_function_gaussian_sum_identities : two_congruence_implies_lattice_membership := by
  intro g τ z z' hτ log_height_div
  have h : pure_shimura_bounds_composite_structure τ := hτ
  obtain ⟨a, rfl⟩ := linear_map_surjective h z
  obtain ⟨a', rfl⟩ := linear_map_surjective h z'
  obtain ⟨κ, hκ, e⟩ := log_height_div
  have unit_factor_two (b : V (Fin g)) : fin_enum_to_poly_ring 2 τ ((2 : ℝ)⁻¹ • b) = pointwise_algebraic_independence_and_height_bound 2 τ b := funext fun t => by
    rw [theta_shift_identity_matrix_quadratic_forms_2 h, ring_automorphism_lifting.K.fin_enum_to_poly_ring, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have key : fin_enum_to_poly_ring 2 τ ((2 : ℝ)⁻¹ • a') = (ex (cast_to_complex a'.1 ⬝ᵥ affine_transform τ a') * κ *
      (ex (cast_to_complex a.1 ⬝ᵥ affine_transform τ a))⁻¹) • fin_enum_to_poly_ring 2 τ ((2 : ℝ)⁻¹ • a) := by
    rw [unit_factor_two, unit_factor_two]
    funext c
    have e' := congrFun e c
    simp only [bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul] at e' ⊢
    rw [elim_tag_construction_formula h, elim_tag_construction_formula h, e', sub_eq_add_neg, sub_eq_add_neg, complex_exp_add_complex_exponential_fundamentals, complex_exp_add_complex_exponential_fundamentals]
    field_simp [complex_exp_ne_zero_complex_exponential_fundamentals]
  obtain ⟨l, hl⟩ := h.injective_rational_index_map key
  refine ⟨l.1, l.2, ?_⟩
  have ha' : a' = a + (2 : ℝ) • energy_vector l := by
    have := congrArg (fun v : V (Fin g) => (2 : ℝ) • v) hl
    simpa only [smul_add, smul_inv_smul₀ (two_ne_zero' ℝ)] using this
  rw [ha', theta_function_even_shift_congruence]

end bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities
