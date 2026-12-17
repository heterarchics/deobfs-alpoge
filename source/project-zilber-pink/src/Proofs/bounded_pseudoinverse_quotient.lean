import Proofs.norm_product_bounds

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S MvPolynomial
open automorphic_transfer_framework hiding separating_model_data
open matrix_quadratic_form_bounds (triplet_structure separating_model_data fin_g_coproduct symm_implies rational_theta_series filtration_pair all_valid_partitions_finset)
open theta_series_lie_algebra (co extended_siegel_domain at_5 delta_i coefficient_sum_type optional_ordered_pair)
open approximation_growth_bounds (E Le growth_param_conditions approximate_function le_one_of_le_enum le_R_implies_le_E)
open fast_growing_bounds_algebraic.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}

theorem rational_predicate_implication {q : ℚ} (h : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R q) : fast_growing_bounds_algebraic.rational_bounded_by R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, fast_growing_bounds_algebraic.K.dependence_transfer.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := fast_growing_bounds_algebraic.K.dependence_transfer.action_preserves_membership p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ fast_growing_bounds_algebraic.K.dependence_transfer.den p1 c' e']
theorem signed_sup_helper (li : bounded_coefficient_growth) : def_growth_condition := fun n D μ₀ h₀ g r B 𝔲 e R ⟨submatrix_2, to_onnf_abbrev, property_B_monotone_in_R, sα, h_vanishing_height, _⟩ => by
  obtain ⟨h_block_diag_support, sd, -⟩ : fast_growing_bounds_algebraic.bounded_integral_element_bounded_integrality B.D R := property_B_monotone_in_R.1
  replace h_block_diag_support : growth_param_conditions R := h_block_diag_support
  refine ⟨le_R_implies_le_E 3 submatrix_2.1, le_R_implies_le_E 3 (le_add_self.trans to_onnf_abbrev), fun i p p' => bounded_monotone_monotonicity_growth_bounds (rational_predicate_implication (h_vanishing_height i p p')) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 3 R), fun t h A mem_A_zero_iff b i => ?_⟩
  have cd : Fintype.card ((fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) ⊕ Fin B.D.n) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact le_one_of_le_enum h_block_diag_support (.add (.mul (.add (.le_of_le_R to_onnf_abbrev) (.le_of_le_R to_onnf_abbrev)) (.add (.le_of_le_R to_onnf_abbrev) (.le_of_le_R to_onnf_abbrev))) (.le_of_le_R sd.1))
  obtain ⟨Q, hQ, ht⟩ := li _ _ _ (fromRows (of fun p i => e.ρ (Pi.single i 1) p.1 p.2) e.α) (h_block_diag_support.E 1) cd
    ((Fintype.card_fin n).trans_le (le_R_implies_le_E 1 submatrix_2.1)) (by
      rintro (p | p) j
      exacts [bounded_monotone_monotonicity_growth_bounds (rational_predicate_implication (h_vanishing_height j p.1 p.2)) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R), bounded_monotone_monotonicity_growth_bounds (rational_predicate_implication (sα p j)) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R)])
  generalize hP : fromRows (of fun (p : fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2) e.α = P at hQ
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => by
    subst hP
    refine e.inj.2.1 x (Matrix.ext fun p p' => Eq.trans ?_ (congrFun z (.inl (p, p')))) (funext fun j => congrFun z (.inr j))
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  have polynomial_decomposition_bounded_height_finiteness : Q * P = 1 := eigenvector_separation fun v => sub_eq_zero.1 (inj _ (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hQ, one_mulVec, sub_self]))
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ p, |(map_int_poly_to_rat ℝ P *ᵥ t) p| ≤ A := by
    subst hP
    rintro (p | p)
    · simpa [map_int_poly_to_rat, mulVec, dotProduct, mul_comm] using b p.1 p.2
    · have := congrFun (linear_map_determinant_properties.kernel_membership_annihilated e (k := 1) (G_map_ring_hom ofRealHom h)) p
      refine (abs_eq_zero.2 (ofReal_eq_zero.1 ?_)).trans_le mem_A_zero_iff
      simpa [map_int_poly_to_rat, mulVec, dotProduct] using this
  rw [← one_mulVec t, ← show map_int_poly_to_rat ℝ (1 : sq_matrix n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, ← polynomial_decomposition_bounded_height_finiteness, matrix_map_rat_cast_mul, ← mulVec_mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((E 2 R : ℝ) * A) fun p _ => ?_).trans ?_)
  · rw [abs_mul]
    refine mul_le_mul ?_ (extract_witness_from_existential_bounded_field_degree_framework p) (abs_nonneg _) (Nat.cast_nonneg _)
    have := bounded_implies_abs_le (ht i p)
    rw [approximation_growth_bounds.E_add_cancel] at this
    exact show |((Q i p : ℚ) : ℝ)| ≤ E 2 R by exact_mod_cast this
  · rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (approximate_function h_block_diag_support (.mul (.le_of_le_R (approximation_growth_bounds.up cd)) (.le_of_le_R le_rfl)))) mem_A_zero_iff
end diophantine_approximation_bounds_7.direct_sum_decomposition
