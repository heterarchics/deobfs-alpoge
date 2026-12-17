module
public import Proofs.hull_rank_preservation
public import Proofs.block_lift_submodule_lattice
public import Proofs.padic_norm_valuation_formula
public import Proofs.reduction_compat_properties

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

theorem nonempty_implies_field_valuation_galois (total_coeff_degree : ∀ A : matroid_structure_entropy_decomposition_determinant_3, Nonempty (entropy_structure A)) : galois_lattice_correspondence_property := by
  intro L _ _ _ A ω
  let b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L :=
    Module.Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L ω
  have hb : ∀ j, b j = (ω j : L) := fun j =>
    Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) L ω j
  obtain ⟨proj_omega_action⟩ := lattice_homomorphism_structure.omega_S_nonempty L b A
  obtain ⟨deg⟩ := total_coeff_degree A
  refine ⟨b, hb, proj_omega_action, fun S hS => proj_omega_action.e_of_wide_module_is_full S hS, fun U hU => proj_omega_action.ext_of_full_module_is_wide_full U hU,
    fun S ε hε => proj_omega_action.approximation_by_full_wide_submodule S ε hε, fun ℓ _ _ _ S a ha => proj_omega_action.padic_val_norm_formula_padic_valuation_submodule_lattice_2 ω hb deg ℓ S a ha,
    fun P _ ι => proj_omega_action.reduction_compat_properties ω hb P ι⟩

end additive_combinatorics_sieve.Field
