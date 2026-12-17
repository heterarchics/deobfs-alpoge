import Proofs.derivation_differential_system

set_option autoImplicit false
namespace derivation_approximation_framework.derivation_determinant_coefficient_transfer
theorem poly_map : derivation_approximation_framework.degree_bound_with_logarithmic_growth :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ h => ⟨ext h, fun _ h => tower_monotonicity_hilbert_irreducibility_nullstellensatz h⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _ h _ _ u c => to_function g h u c⟩
end derivation_approximation_framework.derivation_determinant_coefficient_transfer
