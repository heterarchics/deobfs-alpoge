import Mathlib
import Proofs.gamma_transform_vanishing
import Proofs.sl2_modular_eval
import Proofs.cross_product_rational_vectors
import Proofs.cross_product_preserving_maps
import Proofs.mobius_upper_half_plane_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I

open scoped MatrixGroups

namespace cross_product_quadratic_form_action

theorem push_additivity (g : SL(2, ℤ)) (p q : Fin 3 → ℚ) : push g (p + q) = push g p + push g q := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem push_smul_linearity (g : SL(2, ℤ)) (t : ℚ) (p : Fin 3 → ℚ) : push g (t • p) = t • push g p := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem push_preserves_bilinear_form (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) : commutator_x (push g p) (push g r) = push g (commutator_x p r) := by
  rw [push_preserves_opaque_op_up_to_determinant, sl2z_determinant_eq_one, one_smul]

theorem push_extension_from_generators (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (commutator_in_r : ∀ p r, θ (commutator_x p r) = commutator_x (θ p) (θ r)) (g h : SL(2, ℤ))
    (e : ℚ) (he : e ≠ 0) (h0 : θ (push g ![e, 0, 0]) = push h (θ ![e, 0, 0]))
    (e' : ℚ) (coroot_commutes_with_other_e : e' ≠ 0) (h2 : θ (push g ![0, 0, e']) = push h (θ ![0, 0, e'])) :
    ∀ p, θ (push g p) = push h (θ p) := by
  have bound_add_diophantine_approximation_bounds_7 : ∀ p q, θ (push g p) = push h (θ p) → θ (push g q) = push h (θ q) →
      θ (push g (p + q)) = push h (θ (p + q)) := by
    intro p q hp hq
    rw [push_additivity, map_add, map_add, push_additivity, hp, hq]
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (t : ℚ) p, θ (push g p) = push h (θ p) →
      θ (push g (t • p)) = push h (θ (t • p)) := by
    intro t p hp
    rw [push_smul_linearity, map_smul, map_smul, push_smul_linearity, hp]
  have h_push_theta_eq : ∀ p r, θ (push g p) = push h (θ p) → θ (push g r) = push h (θ r) →
      θ (push g (commutator_x p r)) = push h (θ (commutator_x p r)) := by
    intro p r hp hr
    rw [← push_preserves_bilinear_form, commutator_in_r, hp, hr, commutator_in_r, push_preserves_bilinear_form]
  have mu_prime_at_base : θ (push g ![1, 0, 0]) = push h (θ ![1, 0, 0]) := by
    have := aeval_scaling_homogeneous_norm_and_integral_dependence e⁻¹ _ h0
    have exp_decay_factor : e⁻¹ • (![e, 0, 0] : Fin 3 → ℚ) = ![1, 0, 0] := by
      ext j; fin_cases j <;> simp [he]
    rwa [exp_decay_factor] at this
  have E2 : θ (push g ![0, 0, 1]) = push h (θ ![0, 0, 1]) := by
    have := aeval_scaling_homogeneous_norm_and_integral_dependence e'⁻¹ _ h2
    have exp_decay_factor : e'⁻¹ • (![0, 0, e'] : Fin 3 → ℚ) = ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [coroot_commutes_with_other_e]
    rwa [exp_decay_factor] at this
  have A_succ2_E1 : θ (push g ![0, 1, 0]) = push h (θ ![0, 1, 0]) := by
    have := aeval_scaling_homogeneous_norm_and_integral_dependence (1 / 2) _ (h_push_theta_eq _ _ mu_prime_at_base E2)
    rwa [half_cross_product_e1_e3] at this
  exact prop_on_basis_implies_all (fun q => θ (push g q) = push h (θ q)) bound_add_diophantine_approximation_bounds_7 aeval_scaling_homogeneous_norm_and_integral_dependence mu_prime_at_base A_succ2_E1 E2

theorem root_system_agreement {n : ℕ} (α0 : analytic_data_structure n) {α α' : ℂ → Fin n → ℂ} (h : good_function_structure_probabilistic_independence_bounds α0 α)
    (he : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, α u = α' u) : good_function_structure_probabilistic_independence_bounds α0 α' := by
  intro F hF
  rw [← h F hF]
  constructor
  · intro H u hu
    rw [he u hu]
    exact H u hu
  · intro H u hu
    rw [← he u hu]
    exact H u hu

theorem action_composition (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ bounded_coefficient_condition_bounded_growth_radical) : gamma_order_equiv (g * h) z = gamma_order_equiv g (gamma_order_equiv h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  rw [← hτ, abc_analytic_foundation.I.sl2z_action_compat_coe, abc_analytic_foundation.I.sl2z_action_compat_coe, abc_analytic_foundation.I.sl2z_action_compat_coe, mul_smul]

theorem multicomposition {n : ℕ} (γ h_gamma_lt : Fin n → SL(2, ℤ)) (P : analytic_data_structure n) {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) :
    multiplicative_action_instance γ (apply_gamma_to_path h_gamma_lt P u) = apply_gamma_to_path (γ * h_gamma_lt) P u := by
  funext k
  simp only [multiplicative_action_instance, apply_gamma_to_path, Pi.mul_apply]
  rw [action_composition _ _ (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P hu k)]

theorem implication_a (term_ryqoma : coordinate_axis_decomposition) : theta_preserves_push_action_on_sieve_indices := by
  intro n X i hi k hk _ θ commutator_in_r hθ γ hγ
  have h_over_p : ∀ (h_gamma_lt : Fin n → SL(2, ℤ)) (P : analytic_data_structure n), Over P X.C →
      good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path h_gamma_lt P) →
      θ (push (γ i) (scaled_quadratic_vector h_gamma_lt P X.S0 ⟨i, hi⟩)) = push (γ k) (θ (scaled_quadratic_vector h_gamma_lt P X.S0 ⟨i, hi⟩)) := by
    intro h_gamma_lt P hP hg
    have hξ := scaled_vector_in_lie_algebra_subspace n X h_gamma_lt P hP hg
    have hg' : good_function_structure_probabilistic_independence_bounds X.α0 (apply_gamma_to_path (γ * h_gamma_lt) P) :=
      root_system_agreement _ (hγ _ hg) (fun u hu => multicomposition γ h_gamma_lt P hu)
    have neg_varpi_le_xi := scaled_vector_in_lie_algebra_subspace n X (γ * h_gamma_lt) P hP hg'
    have e1 := hθ _ hξ
    have e2 := hθ _ neg_varpi_le_xi
    rw [← push_compose_component γ h_gamma_lt P X.S0 ⟨k, hk⟩, ← push_compose_component γ h_gamma_lt P X.S0 ⟨i, hi⟩, e1] at e2
    exact e2.symm
  obtain ⟨⟨h_gamma_lt, poly_q, hP1, hg1, e, he, hx1⟩, ⟨h_intro_104, lie_adjoint_and_bilinear_forms, hP2, hg2, e', coroot_commutes_with_other_e, hx2⟩⟩ := term_ryqoma n X i hi
  have h0 := h_over_p h_gamma_lt poly_q hP1 hg1
  have h2 := h_over_p h_intro_104 lie_adjoint_and_bilinear_forms hP2 hg2
  rw [hx1] at h0
  rw [hx2] at h2
  exact push_extension_from_generators θ commutator_in_r (γ i) (γ k) e he.ne' h0 e' coroot_commutes_with_other_e.ne' h2

end cross_product_quadratic_form_action

theorem implication_b_2 (h : coordinate_axis_decomposition) : theta_preserves_push_action_on_sieve_indices := cross_product_quadratic_form_action.implication_a h

end abc_analytic_foundation.I
