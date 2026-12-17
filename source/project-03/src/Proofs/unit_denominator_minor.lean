module
public import Proofs.framed_variety_base_change

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

def unit_denominator_minor_condition : Prop :=
  ∃ (F : geometric_data_bundle ℤ (RatFunc ℚ) 0) (i : F.Open) (E : Fin 0 → F.base_type_2),
    F.den i * F.minor E = 1 ∧ ∀ (k : Type) [Field k], Nonempty (F.extension_data_valuation_ring_integral_closure k)

def implies_unit_denominator : Prop := hahn_series_homogeneous.nakayama_uniform_bound_statement → unit_denominator_minor_condition

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
