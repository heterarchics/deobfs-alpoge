import Proofs.spec_frobenius_torsion

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
open CategoryTheory AlgebraicGeometry NumberField smooth_frame_approximation_height_bounds

def geometrically_connected_conjecture : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (A : geometrically_integral_proper_over_spec K)
  (O : ValuationSubring K) (G : finite_etale_group_over_spec O), IsProper G.X.hom → Flat G.X.hom →
    Nonempty (Grp.mk A.toOver ≅ map_graded_complex O.subtype G) → GeometricallyConnected G.X.hom

def geometrically_integral_conjecture : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : geometrically_integral_proper_over_spec K)
  (𝒩 : smooth_model_structure A (𝓞 K)) (law : GrpObj (Over.mk 𝒩.hom)), IsProper 𝒩.hom → coupling_measure_structure 𝒩 law →
    GeometricallyIntegral 𝒩.hom ∧ is_good_neron 𝒩

def combined_conjecture : Prop := padic_valuation_subring_and_galois_automorphisms → ring_hom_group_scheme_pullback_iso → evaluation_continuity_factorization → geometrically_connected_conjecture → geometrically_integral_conjecture

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
