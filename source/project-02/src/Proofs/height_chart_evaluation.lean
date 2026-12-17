import Proofs.diophantine_parametrization
import Proofs.additive_subgroup_transfer

namespace abelian_variety_computability.torque_structure

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial valuation_height_bounds_3.derivation_height_main

namespace implies_opaque_from_opaque

variable {K : setup_hypotheses_bundle} {G : torque_structure K} {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K}

theorem omega_eq_c_evaluation {ω : gluing_data_structure_derivation_height_main ρ} {c : G.chart_data_matrix_quadratic_forms (r + 1)} (h : ∀ o, ω.Λ o = ∅ ↔ c.good_parametrization_structure o)
    {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ω.restricted_log_height_good_points_derivations z = c.chart_height z := by
  simp only [gluing_data_structure_derivation_height_main.restricted_log_height_good_points_derivations, chart_data_matrix_quadratic_forms.chart_height, h]

end implies_opaque_from_opaque

open implies_opaque_from_opaque abelian_variety_computability.implies_opaque_from_opaque in
theorem main_module_result : implies_opaque_from_opaque := by
  intro diophantine_approximation_statement_diophantine_geometry_main_3 off_cosets_with_iff_root K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, h_k_g_snd⟩ := diophantine_approximation_statement_diophantine_geometry_main_3 K G
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, h_total_coeff_4, hσ⟩ := h_k_g_snd X hX
  obtain ⟨A₀, B₀, h⟩ := off_cosets_with_iff_root K r (Fin n) (Fin n') ρ hρ ω H span closed σ h_total_coeff_4
  refine ⟨A₀, B₀, fun F _ exp_upper_bound P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion exp_upper_bound).toRingHom.toAlgebra
  haveI : IsScalarTower K F hypothesis_bundle_discriminant_height_main := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F hypothesis_bundle_discriminant_height_main z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP) with ⟨H', hH, hb⟩ | hz'
  · refine .inl ⟨preimage_indices e H', ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H') (fun h => ⟨(e.symm h.1).toMul, by simp [mem_preimage_iff_x, h.2]⟩)
        fun h h' e' => Subtype.ext (e.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e'))
    · rw [hσ, ofMul_mul, map_add]
      exact hb _ ((mem_preimage_iff_x e H' b).1 hb')
  · exact .inr (by rwa [omega_eq_c_evaluation hΛ] at hz')

end abelian_variety_computability.torque_structure
