import Proofs.elliptic_curve_height_bound

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace dual_prop_b_main

open Limits

variable {K : Type} [Field K]

theorem spec_stalk_map_compatibility (A : geometrically_integral_proper_over_spec K) :
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K A.functionField_abelian_scheme_morphisms)) := by
  rw [← cancel_mono (Spec (.of K)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    Scheme.fromSpecStalk_toSpecΓ_assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  rw [show CommRingCat.ofHom (algebraMap K A.functionField_abelian_scheme_morphisms) = (Scheme.ΓSpecIso (.of K)).inv ≫
    A.toOver.hom.appTop ≫ A.toOver.left.germToFunctionField ⊤ from rfl, Iso.hom_inv_id_assoc]

theorem surjective_map_sends_generic_point {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) (hf : Function.Surjective f) : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, hf.range_eq, closure_univ] at h
  exact h.eq (genericPoint_spec Y)


theorem split_epi_preserves_generic_point {A C : geometrically_integral_proper_over_spec K} (p : C.toOver ⟶ A.toOver)
    (s : A.toOver ⟶ C.toOver) (hs : s ≫ p = 𝟙 _) :
    p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left := by
  apply surjective_map_sends_generic_point
  intro y
  refine ⟨s.left y, ?_⟩
  change (s.left ≫ p.left) y = y
  rw [← Over.comp_left, hs]
  rfl

def stalk_map_function_field {A C : geometrically_integral_proper_over_spec K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    A.toOver.left.functionField ⟶ C.toOver.left.functionField :=
  A.toOver.left.presheaf.stalkSpecializes (specializes_of_eq h) ≫ p.left.stalkMap _

theorem stalk_map_spec_commutes {A C : geometrically_integral_proper_over_spec K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    Spec.map (stalk_map_function_field p h) ≫ A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) =
      C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ p.left := by
  rw [stalk_map_function_field, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem function_field_map_compat_with_K {A C : geometrically_integral_proper_over_spec K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    CommRingCat.ofHom (algebraMap K A.functionField_abelian_scheme_morphisms) ≫ stalk_map_function_field p h =
      CommRingCat.ofHom (algebraMap K C.functionField_abelian_scheme_morphisms) := by
  apply Spec.map_injective
  rw [Spec.map_comp, ← spec_stalk_map_compatibility, ← spec_stalk_map_compatibility, ← Category.assoc,
    stalk_map_spec_commutes, Category.assoc, Over.w p]

def function_field_alg_hom {A C : geometrically_integral_proper_over_spec K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    A.functionField_abelian_scheme_morphisms →ₐ[K] C.functionField_abelian_scheme_morphisms where
  toRingHom := (stalk_map_function_field p h).hom
  commutes' r := congrArg (fun f => f.hom r) (function_field_map_compat_with_K p h)

theorem intermediate_field_factorization_generic_point_function_field_map {A C : geometrically_integral_proper_over_spec K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left)
    (S : IntermediateField K C.functionField_abelian_scheme_morphisms) (hS : ∀ x, (stalk_map_function_field p h).hom x ∈ S) :
    Spec.map (CommRingCat.ofHom (algebraMap S C.functionField_abelian_scheme_morphisms)) ≫
      Spec.map (CommRingCat.ofHom ((stalk_map_function_field p h).hom.codRestrict S hS)) ≫
        A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) =
      C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ p.left := by
  rw [← Spec.map_comp_assoc, ← stalk_map_spec_commutes p h]
  rfl

def over_category_morphism_from_intermediate_field {A C : geometrically_integral_proper_over_spec K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left)
    (S : IntermediateField K C.functionField_abelian_scheme_morphisms) (hS : ∀ x, (stalk_map_function_field p h).hom x ∈ S) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K S))) ⟶ A.toOver :=
  Over.homMk (Spec.map (CommRingCat.ofHom
      ((stalk_map_function_field p h).hom.codRestrict S hS)) ≫
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)) (by
      show _ = Spec.map (CommRingCat.ofHom (algebraMap K S))
      rw [Category.assoc, spec_stalk_map_compatibility, ← Spec.map_comp]
      congr 1
      ext r
      exact (function_field_alg_hom p h).commutes r)

end dual_prop_b_main

theorem dual_prop_b_main : dual_main_implication_chain_b := by
  intro hG K _ A B C p q hpq
  have hfst : inv (lift p q) ≫ p = fst A.toOver B.toOver := by
    rw [IsIso.inv_comp_eq, lift_fst]
  have hsnd : inv (lift p q) ≫ q = snd A.toOver B.toOver := by
    rw [IsIso.inv_comp_eq, lift_snd]
  have hA := dual_prop_b_main.split_epi_preserves_generic_point p
    (lift (𝟙 A.toOver) (toUnit A.toOver ≫ MonObj.one) ≫ inv (lift p q))
    (by rw [Category.assoc, hfst, lift_fst])
  have hB := dual_prop_b_main.split_epi_preserves_generic_point q
    (lift (toUnit B.toOver ≫ MonObj.one) (𝟙 B.toOver) ≫ inv (lift p q))
    (by rw [Category.assoc, hsnd, lift_snd])
  refine ⟨dual_prop_b_main.function_field_alg_hom p hA, dual_prop_b_main.function_field_alg_hom q hB, ?_⟩
  set S := IntermediateField.adjoin K (Set.range (dual_prop_b_main.function_field_alg_hom p hA) ∪
    Set.range (dual_prop_b_main.function_field_alg_hom q hB))
  have hSA : ∀ x, (dual_prop_b_main.stalk_map_function_field p hA).hom x ∈ S :=
    fun x => IntermediateField.subset_adjoin K _ (Or.inl ⟨x, rfl⟩)
  have hSB : ∀ x, (dual_prop_b_main.stalk_map_function_field q hB).hom x ∈ S :=
    fun x => IntermediateField.subset_adjoin K _ (Or.inr ⟨x, rfl⟩)
  let a := dual_prop_b_main.over_category_morphism_from_intermediate_field p hA S hSA
  let b := dual_prop_b_main.over_category_morphism_from_intermediate_field q hB S hSB
  let g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K C.functionField_abelian_scheme_morphisms))) ⟶ C.toOver :=
    Over.homMk (C.toOver.left.fromSpecStalk (genericPoint _))
      (dual_prop_b_main.spec_stalk_map_compatibility C)
  let e : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K C.functionField_abelian_scheme_morphisms))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K S))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap S C.functionField_abelian_scheme_morphisms))) (by
      exact (Spec.map_comp (CommRingCat.ofHom (algebraMap K S))
        (CommRingCat.ofHom (algebraMap S C.functionField_abelian_scheme_morphisms))).symm)
  have key : e ≫ lift a b ≫ inv (lift p q) = g := by
    rw [← cancel_mono (lift p q), Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      apply Over.OverMorphism.ext
      exact dual_prop_b_main.intermediate_field_factorization_generic_point_function_field_map p hA S hSA
    · simp only [Category.assoc, lift_snd]
      apply Over.OverMorphism.ext
      exact dual_prop_b_main.intermediate_field_factorization_generic_point_function_field_map q hB S hSB
  have hsurj := hG C.toOver.left S (algebraMap S C.functionField_abelian_scheme_morphisms)
    (lift a b ≫ inv (lift p q)).left (congrArg CommaMorphism.left key)
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := hsurj x
  exact y.2

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
