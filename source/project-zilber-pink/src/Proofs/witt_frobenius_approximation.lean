import Proofs.witt_frobenius_approximation_2
import Proofs.witt_teichmuller_evaluation

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {Ω M : finite_strict_complete_distance.{0} (positive_valuation_set p)}

private theorem exists_lift_from_constant_fiber {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → filtration_pair Ω) (hL : ∀ z, (L z).bounded_of_succ = (L 0).bounded_of_succ)
    {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ)
    (cocycle_property : ∀ ξ ε, witt_congruence_pair (units_to_order_iso_sub ((witt_unitary_product L D ε)⁻¹ * (witt_unitary_product L D ξ)⁻¹ * witt_unitary_product L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, witt_congruence_pair (units_to_order_iso_sub (witt_unitary_product L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    ∃ u : approximate_lift_structure (fun z => (L z).map h) D c, ∀ ξ, u.U ξ = witt_unitary_product (fun z => (L z).map h) D ξ := by
  obtain ⟨co, weighted_homog_coeff_homogeneous, g, g', mapped_G_satisfies_condition, lift_matrix_invariance⟩ := coefficient_existence_from_function (fun z => (L z).map h) D fun z => congrArg (transported_element h) (hL z)
  refine ⟨⟨witt_unitary_product _ D, witt_unitary_product_at_zero _ D, co, weighted_homog_coeff_homogeneous, g, g', mapped_G_satisfies_condition, lift_matrix_invariance, fun ξ ε => ?_, fun z => ?_⟩, fun _ => rfl⟩
  · have := (transported_distance_eq h).2 (cocycle_property ξ ε)
    have inv : ∀ η, Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom (witt_unitary_product L D η)⁻¹ = (witt_unitary_product (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (units_map_commutes_with_witt_vector_map L D h η))
    rwa [map_field_element_smul_units, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, units_map_commutes_with_witt_vector_map L D h] at this
  · have := (transported_distance_eq h).2 (pt z)
    rwa [map_field_element_smul_units, units_map_commutes_with_witt_vector_map L D h] at this

theorem exists_approximation_after_map_witt_frobenius_approximation_main_2 : exists_approximation_after_map_witt_frobenius_approximation_main_3 := by
  intro p _ m Ω M κ X Φ h hp
  obtain ⟨c₁, cocycle_property⟩ := X.ghost_map_witt_addition_cocycle hp
  obtain ⟨c₂, pt⟩ := X.ghost_map_integer_cocycle_indexed hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [cocycle_property, pt] with D cocycle_property pt
  refine exists_lift_from_constant_fiber X.lift_additivity_formula (fun z => (X.element_equals_zeta_hyp z).trans (X.element_equals_zeta_hyp 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (cocycle_property (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
