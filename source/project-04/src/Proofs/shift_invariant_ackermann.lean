import Proofs.bounded_algebraic_schanuel
set_option autoImplicit false

namespace effective_complexity_bounds

def growth_bound_monotonicity : Prop := formal_provable_type_class_framework.spectral_gap_estimate fun σ => ack (20 * σ + 40) σ

end effective_complexity_bounds
