import Proofs.witt_frobenius_approximation_2
import Proofs.witt_vector_teichmuller

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_frobenius_approximation_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {Ω M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}

private theorem exists_lift_from_constant_fiber {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → filtration_pair Ω) (hL : ∀ z, (L z).eval_composed_with_w_nonzero = (L 0).eval_composed_with_w_nonzero)
    {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ)
    (determinant_wronskian_lattice_reduction_core : ∀ ξ ε, witt_congruence_pair (units_to_order_iso ((witt_vector_unit L D ε)⁻¹ * (witt_vector_unit L D ξ)⁻¹ * witt_vector_unit L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, witt_congruence_pair (units_to_order_iso (witt_vector_unit L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    ∃ u : unitary_approximation_data (fun z => (L z).map h) D c, ∀ ξ, u.U ξ = witt_vector_unit (fun z => (L z).map h) D ξ := by
  obtain ⟨co, weighted_homog_coeff_homogeneous, g, g', cond_exp_invariant_under_equivalence, stab_u⟩ := coefficient_existence (fun z => (L z).map h) D fun z => congrArg (map_field_element h) (hL z)
  refine ⟨⟨witt_vector_unit _ D, witt_poly_zero_eq_one _ D, co, weighted_homog_coeff_homogeneous, g, g', cond_exp_invariant_under_equivalence, stab_u, fun ξ ε => ?_, fun z => ?_⟩, fun _ => rfl⟩
  · have := (preserved_under_map_module_map_teichmuller_2 h).2 (determinant_wronskian_lattice_reduction_core ξ ε)
    have inv : ∀ η, Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom (witt_vector_unit L D η)⁻¹ = (witt_vector_unit (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (witt_poly_commutes_hom L D h η))
    rwa [map_field_element_smul_units, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, witt_poly_commutes_hom L D h] at this
  · have := (preserved_under_map_module_map_teichmuller_2 h).2 (pt z)
    rwa [map_field_element_smul_units, witt_poly_commutes_hom L D h] at this

theorem exists_approximation_after_map_witt_frobenius_approximation_main_2 : exists_approximation_after_map_witt_frobenius_approximation_main_3 := by
  intro p _ m Ω M κ X Φ h hp
  obtain ⟨c₁, determinant_wronskian_lattice_reduction_core⟩ := X.witt_vector_addition_formula hp
  obtain ⟨c₂, pt⟩ := X.witt_vector_teichmuller_map hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [determinant_wronskian_lattice_reduction_core, pt] with D determinant_wronskian_lattice_reduction_core pt
  refine exists_lift_from_constant_fiber X.half_module (fun z => (X.element_equals_zeta_hyp z).trans (X.element_equals_zeta_hyp 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (determinant_wronskian_lattice_reduction_core (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_frobenius_approximation_main
