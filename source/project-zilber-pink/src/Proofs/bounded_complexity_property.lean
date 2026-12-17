import Proofs.master_hypotheses_bundle
import Proofs.valuation_integrality_spectral

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction
open almost_complex_lattice_automorphic gl_scaling_invariance
def bounded_complexity_property_master_hypotheses_and_witness_extraction (S : zeta_measure_structure) (F : ℕ → ℕ) : Prop := ∀ D U₀ R, growth_param_conditions R → setup_structure S D U₀ R → conjunction_of_five_bounded_existentials S D R → ∃ c ≤ F R, open_set_consequence S D U₀ c
end fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction
