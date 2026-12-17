module
public import Proofs.valuation_wronskian_properties
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.height_norm_convergence_estimate
open NumberField Module TopologicalSpace bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness proper_integral_group_object_etale_derivations_galois_spectrum

theorem exists_algebraic_independent_scaling (hR : module_rank_equals_dimension) (hD : dual_basis_prop) (hE : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) {k : Type}
    [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} (K : V.divisor_data) (hK : K.weight_function_structure) (τ : Fin V.dim → V.K)
    (hτ : AlgebraicIndependent ℚ τ) : ∃ φ : V.K, K.good_kahler_form (φ • max_minors_matrix τ) := by
  obtain ⟨ω, hω⟩ := hK
  obtain ⟨-, shift_deriv, homogeneous_poly_deriv_at_zero⟩ := hD k V τ hτ
  obtain ⟨E, h_eval_eq_15, h_eisenstein_data⟩ := hE k V.K V.dim (hR k V) shift_deriv
  have h1 : E (max_minors_matrix τ) = 1 := by
    have hm : (Matrix.of fun i j => shift_deriv j (τ i)) = 1 := by
      ext i j
      simp [homogeneous_poly_deriv_at_zero, Matrix.one_apply]
    rw [max_minors_matrix, h_eval_eq_15, hm, Matrix.det_one]
  refine ⟨E ω, ?_⟩
  have h_omega_ge_half : ω = E ω • max_minors_matrix τ := by
    apply h_eisenstein_data
    rw [map_smul, h1, smul_eq_mul, mul_one]
  rwa [← h_omega_ge_half]

end bounded_height_framework.distance_completeness.height_norm_convergence_estimate
