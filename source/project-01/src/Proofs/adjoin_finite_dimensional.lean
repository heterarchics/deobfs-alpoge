module
public import Proofs.dual_valuation_props
public import Proofs.exterior_power_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_finite_dimensional_adjoin
open NumberField

def algebraic_elements_in_base_range_dual_finite_dimensional_adjoin_2 : Prop := ∀ (L K F : Type) [Field L] [Field K] [Algebra L K] [Field F] [Algebra dual_algebraic_closure_Q F]
  (a : L →+* dual_algebraic_closure_Q) (ψ : K →+* F), proper_flat_pullback_cover_structure a ψ → ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)

def adjoin_of_coordinates_finite_dimensional : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (m : transcendence_basis_data_gaussian_theta_transformations L K g),
  FiniteDimensional (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K

end bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_finite_dimensional_adjoin
