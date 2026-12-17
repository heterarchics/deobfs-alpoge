module
public import Proofs.arithmetic_equidistribution_2
public import Proofs.stalk_definedness_generic_point
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry CategoryTheory Limits IsLocalRing proper_integral_group_object_etale_derivations_galois_spectrum

namespace stalk_valuation_morphisms

variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

private lemma stalk_is_separated (V : proper_integral_group_object_etale_derivations_galois_spectrum k) : V.X.IsSeparated :=
  ⟨by rw [← terminal.comp_from V.toBase]; infer_instance⟩

private def stalk_to_valuation_subring_stalk_valuation_morphisms (O : ValuationSubring V.K) (x : V.X)
    (h : valuation_dominance_condition_main_multivariable_approximation O (algebraMap (V.X.presheaf.stalk x) V.K)) : V.X.presheaf.stalk x →+* O :=
  (algebraMap (V.X.presheaf.stalk x) V.K).codRestrict O h.1

private lemma stalk_to_valuation_is_local (O : ValuationSubring V.K) (x : V.X)
    (h : valuation_dominance_condition_main_multivariable_approximation O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    IsLocalHom (stalk_to_valuation_subring_stalk_valuation_morphisms O x h) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ maximalIdeal (V.X.presheaf.stalk x) := (mem_maximalIdeal a).2 hna
  have h1 := h.2 a hm
  have h2 := (O.valuation_eq_one_iff (stalk_to_valuation_subring_stalk_valuation_morphisms O x h a)).1 ha
  exact (ne_of_lt h1) h2

private def spec_stalk_to_scheme (O : ValuationSubring V.K) (x : V.X)
    (h : valuation_dominance_condition_main_multivariable_approximation O (algebraMap (V.X.presheaf.stalk x) V.K)) : Spec (CommRingCat.of O) ⟶ V.X :=
  Spec.map (CommRingCat.ofHom (stalk_to_valuation_subring_stalk_valuation_morphisms O x h)) ≫ V.X.fromSpecStalk x

private lemma spec_stalk_morphism_sends_closed_point (O : ValuationSubring V.K) (x : V.X)
    (h : valuation_dominance_condition_main_multivariable_approximation O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    spec_stalk_to_scheme O x h (closedPoint (CommRingCat.of O)) = x := by
  have := stalk_to_valuation_is_local O x h
  exact (congrArg (V.X.fromSpecStalk x)
    (Spec_closedPoint (f := CommRingCat.ofHom (stalk_to_valuation_subring_stalk_valuation_morphisms O x h)))).trans
      Scheme.fromSpecStalk_closedPoint

private lemma spec_stalk_compatibility (O : ValuationSubring V.K) (x : V.X)
    (h : valuation_dominance_condition_main_multivariable_approximation O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    Spec.map (CommRingCat.ofHom (algebraMap O V.K)) ≫ spec_stalk_to_scheme O x h =
      V.X.fromSpecStalk (genericPoint V.X) := by
  rw [spec_stalk_to_scheme, ← Category.assoc, ← Spec.map_comp]
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec V.X).specializes trivial)

end stalk_valuation_morphisms

open stalk_valuation_morphisms in
theorem valuation_subring_separation_valuation_wronskian_derivation_main : stalk_valuation_morphisms := by
  intro k _ V O x y hx hy
  have := stalk_is_separated V
  let S : ValuativeCommSq (terminal.from V.X) :=
    { R := O, K := V.K, i₁ := V.X.fromSpecStalk (genericPoint V.X), i₂ := terminal.from _,
      commSq := ⟨terminal.hom_ext _ _⟩ }
  have hS : Subsingleton S.commSq.LiftStruct := IsSeparated.valuativeCriterion _ S
  let l₁ : S.commSq.LiftStruct :=
    { l := spec_stalk_to_scheme O x hx, fac_left := spec_stalk_compatibility O x hx,
      fac_right := terminal.hom_ext _ _ }
  let l₂ : S.commSq.LiftStruct :=
    { l := spec_stalk_to_scheme O y hy, fac_left := spec_stalk_compatibility O y hy,
      fac_right := terminal.hom_ext _ _ }
  have hl : spec_stalk_to_scheme O x hx = spec_stalk_to_scheme O y hy :=
    congrArg (·.l) (Subsingleton.elim l₁ l₂)
  rw [← spec_stalk_morphism_sends_closed_point O x hx, ← spec_stalk_morphism_sends_closed_point O y hy, hl]

end bounded_height_framework.distance_completeness
