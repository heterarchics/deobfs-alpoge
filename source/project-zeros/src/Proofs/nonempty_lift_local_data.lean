module

public import Proofs.teichmuller_filtration_lift
import Proofs.witt_teichmuller_evaluation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ}

private theorem nonempty_lift_from_local_data {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → filtration_pair Ω)
    (hL : ∀ z, (L z).eval_composed_with_w_nonzero = (L 0).eval_composed_with_w_nonzero)
    {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ)
    (conjugation_element_witt_ring_over_predicate_3 : ∀ ξ ε, corner_distance_structure (units_to_order_iso_sub ((witt_unitary_product L D ε)⁻¹ * (witt_unitary_product L D ξ)⁻¹ * witt_unitary_product L D (ξ + ε)) • (L 0).up)
      (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, corner_distance_structure (units_to_order_iso_sub (witt_unitary_product L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (approximate_lift_structure (fun z => (L z).map h) D c) := by
  obtain ⟨co, weighted_homog_coeff_homogeneous, g, g', averaging_transitivity, stab_u_alpha⟩ :=
    existence_of_commuting_stabilizing_coefficients (fun z => (L z).map h) D fun z => congrArg (transported_element h) (hL z)
  refine ⟨⟨witt_unitary_product _ D, witt_unitary_product_at_zero _ _, co, weighted_homog_coeff_homogeneous, g, g', averaging_transitivity, stab_u_alpha, fun ξ ε => ?_, fun z => ?_⟩⟩
  · change corner_distance_structure (_ • transported_element h (L 0).up) (transported_element h (L 0).up) _
    rw [← units_map_commutes_with_witt_vector_map L D h, ← units_map_commutes_with_witt_vector_map L D h, ← units_map_commutes_with_witt_vector_map L D h, ← map_inv, ← map_inv, ← map_mul,
      ← map_mul, ← map_field_element_smul_units, transported_distance_eq]
    exact conjugation_element_witt_ring_over_predicate_3 ξ ε
  · change corner_distance_structure (_ • transported_element h (L 0).up) (transported_element h (L z).up) _
    rw [← units_map_commutes_with_witt_vector_map L D h, ← map_field_element_smul_units, transported_distance_eq]
    exact pt z

theorem eventually_nonempty_lift (hp : p ≠ 2) (X : equivariant_zeta_structure m Ω κ) {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (approximate_lift_structure (n := m + 1) (fun z => (X.span_abbrev z).map h) D c) := by
  obtain ⟨c₁, h₁⟩ := X.ghost_map_witt_addition_cocycle hp
  obtain ⟨c₂, h₂⟩ := X.ghost_map_integer_cocycle_indexed hp
  refine ⟨max c₁ c₂, (h₁.and h₂).mono fun D hD => nonempty_lift_from_local_data X.span_abbrev
    (fun z => (X.element_equals_zeta_hyp z).trans (X.element_equals_zeta_hyp 0).symm) h
    (fun ξ ε => (hD.1 (ξ, ε)).mono (by gcongr; apply le_max_left))
    fun z => (hD.2 z).mono (by gcongr; apply le_max_right)⟩

end entropy_decomposition_determinant.module_map_teichmuller
