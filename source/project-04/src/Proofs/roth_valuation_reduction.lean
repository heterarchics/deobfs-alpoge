import Proofs.differential_field_tower
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

def descent_data_frobenius_lifting : Prop := ∀ (S : graded_system dual_algebraic_closure_Q) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω] (T : differential_structure S Ω) (c : ℕ),
  T.valuation_bound_property_tower_derivations c → ∀ e₀ θ J₀, ∃ J ≥ J₀, ∃ β u₀, ∀ u ≥ u₀, T.separates_points_by_algebra_maps u β → ∃ (n : ℕ) (g : T.field_tower_derivations u), 0 < n ∧ g ≠ 0 ∧
    (g : Ω) ∈ T.A u n ∧ ∀ v, T.good_function_structure_probabilistic_independence_bounds u J e₀ θ v → v.valuation_bound_by_exp g (θ * n : ℕ)
