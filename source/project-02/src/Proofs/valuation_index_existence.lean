module
public import Proofs.subspace_theorem_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

variable {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ}

theorem valuation_index_existence (hFE : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (k_div_r_nonneg : module_rank_equals_dimension) (hCF : form_wedge_decomposition)
    (𝒜 : V.extended_polynomial_valuation_conditions q s) (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (homogeneous_poly_deriv_at_zero : ∀ a b, shift_deriv b (𝒜.τ a) = if a = b then 1 else 0) {K : V.divisor_data} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.good_kahler_form (φ • max_minors_matrix 𝒜.τ)) (hκ : K.ratio_regular_on_affine (𝒜.U i) κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (O : ValuationSubring V.K) (hO : rationals_and_elements_in_valuation_subring O (𝒜.t i)) :
    ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * derivative_product (⇑shift_deriv) (𝒜.t i ∘ I)) := by
  obtain ⟨x, hx⟩ := hU
  have h_nonneg_expression : κ ≠ 0 := by
    intro h0
    exact (hκ x hx).1 (by simp [h0])
  have phi_bound : φ ≠ 0 := by
    intro h0
    exact hK.1 (by simp [h0])
  obtain ⟨I, c, c_choice_2, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • max_minors_matrix 𝒜.τ) κ O ⟨x, hx⟩
    (𝒜.psi_eval_dense_set_cover_map i) hK hκ hO
  obtain ⟨E, hE, -⟩ := hFE k V.K V.dim (k_div_r_nonneg k V) shift_deriv
  have monic_power_data : ∀ z : Fin V.dim → V.K, E (max_minors_matrix z) = derivative_product (⇑shift_deriv) z := fun z => hE z
  have hτ : E (max_minors_matrix 𝒜.τ) = 1 := by
    rw [monic_power_data]
    unfold derivative_product
    have : (Matrix.of fun a b => shift_deriv b (𝒜.τ a)) = (1 : Matrix (Fin V.dim) (Fin V.dim) V.K) := by
      ext a b
      simp [homogeneous_poly_deriv_at_zero, Matrix.one_apply]
    rw [this, Matrix.det_one]
  have key : κ⁻¹ * φ = c * derivative_product (⇑shift_deriv) (𝒜.t i ∘ I) := by
    have := congrArg E hc
    rw [map_smul, map_smul, map_smul, hτ, monic_power_data] at this
    simpa [smul_eq_mul, mul_assoc] using this
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [h_nonneg_expression, phi_bound] at key
  refine ⟨I, ?_⟩
  have complex_sign_to_zmod2 : κ / φ * derivative_product (⇑shift_deriv) (𝒜.t i ∘ I) = c⁻¹ := by
    have hj : derivative_product (⇑shift_deriv) (𝒜.t i ∘ I) = κ⁻¹ * φ / c := by
      rw [key]; field_simp
    rw [hj]; field_simp
  rw [complex_sign_to_zmod2]
  have hle : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 c_choice_2
  calc (1 : _) = O.valuation (c * c⁻¹) := by rw [mul_inv_cancel₀ hc0, map_one]
    _ = O.valuation c * O.valuation c⁻¹ := map_mul _ _ _
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_left' hle

end bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
