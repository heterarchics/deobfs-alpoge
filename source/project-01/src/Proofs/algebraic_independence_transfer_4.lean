module
public import Proofs.residue_valuation_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_and_algebraic_transfer
open Dual
open scoped NNReal

def algebraic_independence_transfer_residue_map_and_algebraic_transfer : Prop := ∀ (κ : Type) [Field κ] (K K' : Subfield κ) (g : ℕ) (T U : Fin g → κ), K ≤ K' →
  AlgebraicIndependent K U → AlgebraicIndependent K' T →
    (∀ j, IsAlgebraic (IntermediateField.adjoin K (Set.range T)) (U j)) → AlgebraicIndependent K' U

def valuation_integral_closure_property_residue_map_and_algebraic_transfer_3 : Prop := ∀ (Φ Ω : Type) [Field Φ] [Field Ω] [Algebra dual_algebraic_closure_Q Φ] (l : Φ →+* Ω)
  (w : Valuation Ω ℝ≥0) (S : Set Φ), (∀ y ∈ S, w (l y) ≤ 1) → integral_closure_condition_valuation_independence_main_theorems (w.comap l) Set.univ S →
    ∀ x, w (l x) ≤ 1 → residue_map_valuation_subring.residue_map_dual_number_valuation w (l x) ∈ Subfield.closure (residue_map_valuation_subring.residue_map_dual_number_valuation w '' (l '' S))

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_and_algebraic_transfer
