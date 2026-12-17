module
public import Proofs.weierstrass_parametrization_2
import Proofs.height_extension_invariance

public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization

open diophantine_approximation_height_bounds Module Matrix Polynomial

private lemma two_torsion_y_condition {W : WeierstrassCurve hypothesis_bundle_discriminant_height_main} {u v : hypothesis_bundle_discriminant_height_main}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    2 * v + W.a₁ * u + W.a₃ = 0 := by
  rw [two_smul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some] at h2
  have hy := (WeierstrassCurve.Affine.Point.some.inj h2).2
  simp only [WeierstrassCurve.Affine.negY] at hy
  linear_combination hy

private lemma two_torsion_polynomial_root {W : WeierstrassCurve hypothesis_bundle_discriminant_height_main} {u v : hypothesis_bundle_discriminant_height_main}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    W.twoTorsionPolynomial.toPoly.IsRoot u :=
  WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hT
    (by rwa [two_smul] at h2)

theorem main_torsion_theorem : main_theorem_implication_torsion_rationality_and_weierstrass_parametrization := by
  intro hU h_left_kernel h_hermite_conditions h_3 h_log_bound_7 h_field_elem F _ _ W p _ hΔ h_span_insert hp h_growth_conditions
  have : IsAlgClosed hypothesis_bundle_discriminant_height_main := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ι⟩ : Nonempty (F →+* hypothesis_bundle_discriminant_height_main) := inferInstance
  set h_cubic_bound_8 := W.map ι with applied_2
  have delta_ne_zero_3 : h_cubic_bound_8.Δ ≠ 0 := by rw [applied_2, WeierstrassCurve.map_Δ]; exact (map_ne_zero ι).2 hΔ
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq h_cubic_bound_8.Δ (n := 12) (by norm_num)
  have h_delta_nonneg : δ ≠ 0 := by rintro rfl; exact delta_ne_zero_3 (by rw [← hδ]; ring)
  have moller_character_formula : (δ : ℂ) ≠ 0 := (map_ne_zero (algebraMap hypothesis_bundle_discriminant_height_main ℂ)).2 h_delta_nonneg
  set lexicographic_value_group := h_cubic_bound_8.map (algebraMap hypothesis_bundle_discriminant_height_main ℂ) with h_lex_group_def
  have delta_nonzero : lexicographic_value_group.Δ = (δ : ℂ) ^ 12 := by rw [h_lex_group_def, WeierstrassCurve.map_Δ, ← hδ, map_pow]; rfl
  have nonarch_absval_prop : lexicographic_value_group.c₄ = ((h_cubic_bound_8.c₄ : hypothesis_bundle_discriminant_height_main) : ℂ) := by rw [h_lex_group_def, WeierstrassCurve.map_c₄]; rfl
  have zeta_derivation : lexicographic_value_group.c₆ = ((h_cubic_bound_8.c₆ : hypothesis_bundle_discriminant_height_main) : ℂ) := by rw [h_lex_group_def, WeierstrassCurve.map_c₆]; rfl
  have hrel : 1728 * (δ : ℂ) ^ 12 = (h_cubic_bound_8.c₄ : ℂ) ^ 3 - (h_cubic_bound_8.c₆ : ℂ) ^ 2 := by
    rw [← delta_nonzero, ← nonarch_absval_prop, ← zeta_derivation]; exact lexicographic_value_group.c_relation
  obtain ⟨L₀, l_nonneg⟩ := hU lexicographic_value_group (by rw [delta_nonzero]; exact pow_ne_zero _ moller_character_formula)
  set c : ℂ := (δ : ℂ) / 6 with hc
  have hc0 : c ≠ 0 := div_ne_zero moller_character_formula (by norm_num)
  obtain ⟨Λ₁, -, -, -, -, -, adjoin_property, h_lambda_prop⟩ := h_left_kernel L₀ c hc0
  obtain ⟨Λ, h_main_bound, -, -, -, hg₂, hg₃⟩ := h_hermite_conditions Λ₁
  obtain ⟨L₀', hω₁, hω₂, tau_maps_into_o, hP', hD', lift_up_eq_zeta, last_component_5⟩ := h_left_kernel Λ c⁻¹ (inv_ne_zero hc0)
  have h_g2_formula : Λ.g₂ = c⁻¹ ^ 4 * ((h_cubic_bound_8.c₄ : ℂ) / 12) := by rw [hg₂, adjoin_property, l_nonneg.1, nonarch_absval_prop]
  have h_g_three_eq : Λ.g₃ = c⁻¹ ^ 6 * ((h_cubic_bound_8.c₆ : ℂ) / 216) := by rw [hg₃, h_lambda_prop, l_nonneg.2, zeta_derivation]
  have hper : period_pair_matches_invariants lexicographic_value_group L₀' := by
    refine ⟨?_, ?_⟩
    · rw [lift_up_eq_zeta, h_g2_formula, nonarch_absval_prop]; field_simp
    · rw [last_component_5, h_g_three_eq, zeta_derivation]; field_simp
  obtain ⟨e, x, y, he, hcov, hxy, h_extra_58⟩ := h_field_elem h_cubic_bound_8 L₀' p delta_ne_zero_3 (by omega) hper
  obtain ⟨K, A, h_k_exists, h_finite_dim_7, h_cover_prop_3, hA, group_morphism_k⟩ := h_3 F ι W p e hp he hcov h_growth_conditions
  have hf : h_cubic_bound_8.twoTorsionPolynomial.toPoly = W.twoTorsionPolynomial.toPoly.map ι := by
    simp [applied_2, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
  have h4 : h_cubic_bound_8.twoTorsionPolynomial.a ≠ 0 := by simp [WeierstrassCurve.twoTorsionPolynomial]
  have hcast : ∀ n : ℕ, ((n : hypothesis_bundle_discriminant_height_main) : ℂ) = n := fun n => map_natCast (algebraMap hypothesis_bundle_discriminant_height_main ℂ) n
  have h_delta_lower_bound : δ ^ 12 ∈ K := by rw [hδ, applied_2, WeierstrassCurve.map_Δ]; exact h_k_exists _
  obtain ⟨L, hKL, h_finite_dim_12, degree_of_bound, h_lower_bound_2, hroots⟩ := h_log_bound_7 K δ h_cubic_bound_8.twoTorsionPolynomial.toPoly h_finite_dim_7 h_delta_lower_bound
    (Cubic.ne_zero_of_a_ne_zero h4) (Cubic.natDegree_of_a_ne_zero h4).le
    (fun i => by rw [hf, Polynomial.coeff_map]; exact h_k_exists _)
  have comp_algebra_map_3 : ∀ t, ι t ∈ L := fun t => hKL (h_k_exists t)
  have : FiniteDimensional ℚ L := h_finite_dim_12
  have hNF : NumberField L := ⟨⟩
  have six_div_delta_mem : 6 / δ ∈ L := div_mem (ofNat_mem L 6) h_lower_bound_2
  have h_c4_mem : h_cubic_bound_8.c₄ ∈ L := by rw [applied_2, WeierstrassCurve.map_c₄]; exact comp_algebra_map_3 _
  have c6_in_lattice : h_cubic_bound_8.c₆ ∈ L := by rw [applied_2, WeierstrassCurve.map_c₆]; exact comp_algebra_map_3 _
  have hj : ι (j_invariant_variant W) = h_cubic_bound_8.c₄ ^ 3 / δ ^ 12 := by
    rw [hδ, applied_2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]; simp only [j_invariant_variant, map_div₀, map_pow]
  refine ⟨L, hNF, ⟨ι (j_invariant_variant W), comp_algebra_map_3 _⟩, Λ, A, by omega, ?_, h_main_bound, ?_, hA, ?_⟩
  · let _ : Algebra F L := (ι.codRestrict L comp_algebra_map_3).toAlgebra
    exact valuation_height_bounds_4.height_invariant_under_extension (L := L) (j_invariant_variant W)
  · intro α hα
    refine h_span_insert ((algebraMap hypothesis_bundle_discriminant_height_main ℂ).comp ι) L₀' (by rw [← WeierstrassCurve.map_map]; exact hper)
      α fun ω hω => ?_
    rw [tau_maps_into_o] at hω ⊢
    rw [mul_left_comm]
    exact hα _ hω
  refine ⟨?_, ?_, ⟨⟨(6 / δ) ^ 4 * h_cubic_bound_8.c₄ / 12, div_mem (mul_mem (pow_mem six_div_delta_mem 4) h_c4_mem) (ofNat_mem L 12)⟩,
    ⟨(6 / δ) ^ 6 * h_cubic_bound_8.c₆ / 216, div_mem (mul_mem (pow_mem six_div_delta_mem 6) c6_in_lattice) (ofNat_mem L 216)⟩, ?_, ?_⟩,
    fun h a => (6 / δ) ^ 2 * x h a, fun h a => (6 / δ) ^ 3 * y h a, ?_, ?_⟩
  · rw [h_g2_formula, h_g_three_eq]
    calc _ = (6 / (δ : ℂ)) ^ 12 * (((h_cubic_bound_8.c₄ : ℂ) ^ 3 - (h_cubic_bound_8.c₆ : ℂ) ^ 2) / 1728) := by rw [hc]; ring
      _ = 6 ^ 12 := by rw [← hrel]; field_simp
  · show ((ι (j_invariant_variant W) : hypothesis_bundle_discriminant_height_main) : ℂ) * 108 ^ 3 = Λ.g₂ ^ 3
    rw [hj, h_g2_formula, hc]
    push_cast
    field_simp
    ring
  · show (((6 / δ) ^ 4 * h_cubic_bound_8.c₄ / 12 : hypothesis_bundle_discriminant_height_main) : ℂ) = Λ.g₂
    rw [h_g2_formula, hc]; push_cast; rw [show ((6 : hypothesis_bundle_discriminant_height_main) : ℂ) = 6 from hcast 6,
      show ((12 : hypothesis_bundle_discriminant_height_main) : ℂ) = 12 from hcast 12]; field_simp
  · show (((6 / δ) ^ 6 * h_cubic_bound_8.c₆ / 216 : hypothesis_bundle_discriminant_height_main) : ℂ) = Λ.g₃
    rw [h_g_three_eq, hc]; push_cast; rw [show ((6 : hypothesis_bundle_discriminant_height_main) : ℂ) = 6 from hcast 6,
      show ((216 : hypothesis_bundle_discriminant_height_main) : ℂ) = 216 from hcast 216]; field_simp
  · intro h a
    have factorial_smul_divided_power : sum_of_two_lattice_shifts L₀' h a = c⁻¹ * sum_of_two_lattice_shifts Λ h a := by
      simp only [sum_of_two_lattice_shifts, combined_index_map, hω₁, hω₂]; ring
    have hcc : c⁻¹⁻¹ * (c⁻¹ * sum_of_two_lattice_shifts Λ h a) = sum_of_two_lattice_shifts Λ h a := by field_simp
    obtain ⟨hx, hy⟩ := hxy h a
    rw [factorial_smul_divided_power, hP', hcc] at hx
    rw [factorial_smul_divided_power, hD', hcc] at hy
    constructor
    · push_cast; rw [hx, hc, show ((6 : hypothesis_bundle_discriminant_height_main) : ℂ) = 6 from hcast 6]; field_simp
    · push_cast; rw [hy, hc, show ((6 : hypothesis_bundle_discriminant_height_main) : ℂ) = 6 from hcast 6]; field_simp
  · intro σ hσ
    have hfσ : ∀ z ∈ L, σ z = z := (IntermediateField.mem_fixingSubgroup_iff L σ).1 hσ
    obtain ⟨g, hgA, hgU, hsend⟩ := group_morphism_k σ (IntermediateField.fixingSubgroup_antitone hKL hσ)
    have range_subset_w : h_cubic_bound_8.map (σ : hypothesis_bundle_discriminant_height_main →+* hypothesis_bundle_discriminant_height_main) = h_cubic_bound_8 := by
      rw [applied_2, WeierstrassCurve.map_map]
      congr 1
      exact RingHom.ext fun t => hfσ _ (comp_algebra_map_3 t)
    have h2 : ∀ (u v : hypothesis_bundle_discriminant_height_main) (hT : h_cubic_bound_8.toAffine.Nonsingular u v),
        2 • (.some u v hT : h_cubic_bound_8.toAffine.Point) = 0 → σ u = u ∧ σ v = v := by
      intro u v hT iterated_tower_bounds_2
      have m_log_q_le_k : u ∈ L := hroots u (two_torsion_polynomial_root hT iterated_tower_bounds_2)
      have fatou_component : v = -(h_cubic_bound_8.a₁ * u + h_cubic_bound_8.a₃) / 2 := by
        rw [eq_div_iff two_ne_zero]; linear_combination two_torsion_y_condition hT iterated_tower_bounds_2
      have ha₁ : h_cubic_bound_8.a₁ ∈ L := by rw [applied_2, WeierstrassCurve.map_a₁]; exact comp_algebra_map_3 _
      have ha₃ : h_cubic_bound_8.a₃ ∈ L := by rw [applied_2, WeierstrassCurve.map_a₃]; exact comp_algebra_map_3 _
      refine ⟨hfσ u m_log_q_le_k, hfσ v ?_⟩
      rw [fatou_component]
      exact div_mem (neg_mem (add_mem (mul_mem ha₁ m_log_q_le_k) ha₃)) (ofNat_mem L 2)
    refine ⟨g, hgA, hgU, fun h a => ?_⟩
    obtain ⟨hx, hy⟩ := h_extra_58 σ g range_subset_w h2 hsend h a
    exact ⟨by rw [map_mul, hfσ _ (pow_mem six_div_delta_mem 2), hx], by rw [map_mul, hfσ _ (pow_mem six_div_delta_mem 3), hy]⟩

end valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization
