module

public import Proofs.witt_filtration_zeta_map
import Proofs.witt_vector_teichmuller_3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ}

private theorem bounded_lipschitz_nonempty {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → filtration_pair Ω) (hL : ∀ z, (L z).eval_composed_with_w_nonzero = (L 0).eval_composed_with_w_nonzero)
    {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ)
    (conjugation_element_witt_ring_over_predicate_3 : ∀ ξ ε, witt_congruence_pair (units_to_order_iso ((witt_vector_unit L D ε)⁻¹ * (witt_vector_unit L D ξ)⁻¹ * witt_vector_unit L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, witt_congruence_pair (units_to_order_iso (witt_vector_unit L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (unitary_approximation_data (fun z => (L z).map h) D c) := by
  obtain ⟨co, weighted_homog_coeff_homogeneous, g, g', cond_exp_invariant_under_equivalence, stab_u⟩ := coefficient_existence (fun z => (L z).map h) D fun z => congrArg (map_field_element h) (hL z)
  refine ⟨⟨witt_vector_unit _ D, witt_poly_zero_eq_one _ D, co, weighted_homog_coeff_homogeneous, g, g', cond_exp_invariant_under_equivalence, stab_u, fun ξ ε => ?_, fun z => ?_⟩⟩
  · have := (preserved_under_map_module_map_teichmuller_2 h).2 (conjugation_element_witt_ring_over_predicate_3 ξ ε)
    have inv : ∀ η, Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom (witt_vector_unit L D η)⁻¹ = (witt_vector_unit (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (witt_poly_commutes_hom L D h η))
    rwa [map_field_element_smul_units, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, witt_poly_commutes_hom L D h] at this
  · have := (preserved_under_map_module_map_teichmuller_2 h).2 (pt z)
    rwa [map_field_element_smul_units, witt_poly_commutes_hom L D h] at this

theorem eventually_bounded_lipschitz (hp : p ≠ 2) (X : equivariant_zeta_structure m Ω κ) {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (unitary_approximation_data (n := m + 1) (fun z => (X.half_module z).map h) D c) := by
  obtain ⟨c₁, conjugation_element_witt_ring_over_predicate_3⟩ := X.witt_vector_addition_formula hp
  obtain ⟨c₂, pt⟩ := X.witt_vector_teichmuller_map hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [conjugation_element_witt_ring_over_predicate_3, pt] with D conjugation_element_witt_ring_over_predicate_3 pt
  refine bounded_lipschitz_nonempty X.half_module (fun z => (X.element_equals_zeta_hyp z).trans (X.element_equals_zeta_hyp 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (conjugation_element_witt_ring_over_predicate_3 (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end entropy_decomposition_determinant.module_map_teichmuller
