module
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.iterated_avoidance_with_valuation
open AlgebraicGeometry

def noetherian_dim_one_krull_dim_finite : Prop := ∀ (X : Scheme.{0}) (R : Type) [CommRing R] [IsNoetherianRing R] [Ring.DimensionLEOne R]
  (h : X ⟶ Spec (.of R)), LocallyOfFiniteType h → CompactSpace X → topologicalKrullDim X < ⊤

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.iterated_avoidance_with_valuation
