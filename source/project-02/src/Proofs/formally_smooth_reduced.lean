import Proofs.etale_smooth_locus

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.smoothness_criterion_derivations
open CategoryTheory AlgebraicGeometry smooth_proper_integral_curve Limits
open scoped TensorProduct

theorem formally_smooth_or_vanishing_implies_prime_property {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) [LocallyOfFiniteType f]
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
      ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ etale_quadric_lift (Limits.pullback.snd f o) y 0)
    {B : Type} [CommRing B] [Algebra A B] (a : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion a]
    (ha : a ≫ f = spec (algebraMap A B)) (k : Type) [Field k] [IsAlgClosed k] [Algebra A k] (q : Ideal (k ⊗[A] B))
    (hq : q.IsPrime) : hyperbolic_graph_data k q := by
  obtain ⟨j, _, hj, -⟩ := chart_scheme (IsPullback.of_hasPullback f (spec (algebraMap A k))) a ha
  exact degree_threshold_bound _ j hj ⟨q, hq⟩ (h k _ _)

theorem witt_span_set {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) [IsProper f]
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
      ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ etale_quadric_lift (Limits.pullback.snd f o) y 0) :
    GeometricallyReduced f := by
  refine geometrically_reduced_criterion f fun B _ _ a _ ha K _ _ => ?_
  have := smooth_or_node_all_implies_reduced (formally_smooth_or_vanishing_implies_prime_property f h a ha (AlgebraicClosure K))
  have := isReduced_of_injective _
    (Algebra.TensorProduct.cancelBaseChange A K (AlgebraicClosure K) (AlgebraicClosure K) B).injective
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := K) (A := AlgebraicClosure K))
    (Algebra.TensorProduct.includeRight_injective (algebraMap K (AlgebraicClosure K)).injective)

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.smoothness_criterion_derivations
