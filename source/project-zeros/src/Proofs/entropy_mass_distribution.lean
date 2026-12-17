module

public import Proofs.cost_invariance_renaming
public import Proofs.measurable_cauchy_shift
public import Proofs.shift_join_admissibility
public import Proofs.diagonal_extension_exists
public import Proofs.delta_family_existence
public import Proofs.flat_homogeneity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

theorem existence_of_delta_indexed_norm_entropy_fiber (C : minimal_flat_with_liouville_property) (Z : mass_1_flat_structure C.F) :
    ∃ Δ, entropy_method_data path_x.filtration_data_field_galois_approximation (integrated_step_function Z.F) Δ := by
  refine existence_of_delta_family _ fun I E P hP => exists_diagonal_extension I E _ (Z.eval_additive_on_disjoint I E)
    (Z.condition_holds_indexed_norm_entropy_fiber_3 I E) P hP (prime_indexed_flat_family C Z I E) (fun ℓ h => ?_) (prime_factorization_measure_bound C Z P hP)
  rw [equals_q C (hP ℓ h)]
  let Φ := make_flat_instance C (hP ℓ h) Z I E
  exact ⟨⟨Φ.matrix_reduction_property_base_case, Φ.composition_inequality_property, Φ.level_preservation_under_scaling (hP ℓ h).ne_zero fun p hp _ _ T hT =>
    scaled_flat_val_scalar_shift C (hP ℓ h) p hp T hT, Φ.renaming_invariance_of_f_property, Φ.phi_q_is_cauchy, Φ.q_is_admissible, Φ.q_satisfies_weight_condition Z⟩,
    Φ.f_subadditivity_property, Φ.doubling_self_join_property⟩

theorem phi_lattice_hom_def (C : minimal_flat_with_liouville_property) : mass_distribution_exists := by
  obtain ⟨Z⟩ := flat_nonempty_witness C.F (C.of_constant_weight _ C.mem)
  obtain ⟨Δ, hΔ⟩ := existence_of_delta_indexed_norm_entropy_fiber C Z
  exact ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
