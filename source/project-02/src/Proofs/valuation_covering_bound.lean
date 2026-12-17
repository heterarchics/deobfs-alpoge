import Proofs.multiplicity_chart_invariance

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds

theorem is_valuation_dimension_and_covering_bounds_3 : prop_e_scaled_volume_lower_bound_implication := by
  intro hL h_degree_bound_52 h_8 h_witness_22 n X _ U V φ B s t hU hφ hB hs h_remaining_14
  obtain ⟨⟨J, hUV⟩, h, hh, height_bound_with_discriminant_height_and_lattice_definitions⟩ := h_remaining_14
  obtain ⟨hV, h_prod_eq_one, h_quad_relation, -⟩ := hL.change (n + 1) X U V J hU hUV
  have h_has_good_limit_8 : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation V.α := Submodule.subset_span (hL.weakly_differentiable_of_norm_bounded (n + 1) X V hV.1).2.2.2.2.2.2.1
  have h_good_limit_3 : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ := h_quad_relation φ hφ
  have h_has_good_limit : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation B := Submodule.subset_span (h_prod_eq_one B hB)
  have hψ : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (V.α + (s * t) • B) :=
    Submodule.add_mem _ h_has_good_limit_8 (Submodule.smul_mem _ _ h_has_good_limit)
  have hβ : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (s • φ - V.α) := Submodule.sub_mem _ (Submodule.smul_mem _ _ h_good_limit_3) h_has_good_limit_8
  have h_primcodable_2 : V.algebraic_independence_bounding (s • φ - V.α) := ⟨1, one_pos, h, by simpa using hh, height_bound_with_discriminant_height_and_lattice_definitions⟩
  have hmono := (h_degree_bound_52 n X V (V.α + (s * t) • B) hV hψ).2.2.2.1 (s • φ - V.α) hβ h_primcodable_2 1 zero_le_one
  have cone_witt_cond := (h_witness_22 n X V hV).2.2 B (h_prod_eq_one B hB) (s * t)
  have hTU : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (φ + t • B) :=
    Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span hB))
  have hhom := (h_degree_bound_52 n X V (φ + t • B) hV (h_quad_relation _ hTU)).2.1 s hs
  have hch := (h_8 n X U V J (φ + t • B) hU hUV hTU).1
  have heq : V.α + (s * t) • B + (1 : ℝ) • (s • φ - V.α) = s • (φ + t • B) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [heq, hhom, hch] at hmono
  have hs1 : 0 < s ^ (n + 1) := pow_pos hs _
  have hs0 : s ^ n ≠ 0 := (pow_pos hs n).ne'
  calc _ = ((V.degree_2 : ℝ) + (s * t) * ((n + 1) * V.limit_valuation B)) / s ^ (n + 1) := by
        field_simp
        ring
    _ ≤ U.atom_2 (φ + t • B) := by
        rw [div_le_iff₀ hs1]
        linarith

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
