import Mathlib
import Background.ideal_sheaf_lifting
import Background.pushforward_ideal_filtration
import Background.constant_rank_morphism
import Background.ideal_sheaf_localization_4
import Background.closed_immersion_towers
import Background.coproduct_component_iso
import Background.smooth_base_change_finite_type
import Background.ideal_sheaf_construction
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.scheme_iso_vanishing_ideal

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace smooth_closed_immersion_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem closed_immersion_compatibility (G : smooth_closed_immersion_data k Y p) {A' : Scheme.{u}}
    (q : A' ⟶ Spec (CommRingCat.of k)) (τ : G.ambient_affine_space ⟶ A')
    (hτ : τ ≫ q = G.ambient_structure_morphism) :
    (G.emb ≫ τ) ≫ q = p := by
  rw [Category.assoc, hτ, G.comp_eq]

def extend_closed_immersion_data (G : smooth_closed_immersion_data k Y p) (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient_affine_space ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambient_structure_morphism)
    (existence_of_differentiable_determinant_function : gen_generic_preservation (G.emb ≫ τ).ker)
    (h_regular_embedding_2 : tale_covering_condition q ([] : List A'.IdealSheafData)) :
    smooth_closed_immersion_data k Y p :=
  mk_smooth_closed_immersion_data A' q (G.emb ≫ τ) existence_of_differentiable_determinant_function (closed_immersion_compatibility G q τ hτ) h_regular_embedding_2

@[simp]
theorem extend_closed_immersion_data_scheme_eq (G : smooth_closed_immersion_data k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.ambient_affine_space ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.ambient_structure_morphism)
    (existence_of_differentiable_determinant_function : gen_generic_preservation (G.emb ≫ τ).ker)
    (h_regular_embedding_2 : tale_covering_condition q ([] : List A'.IdealSheafData)) :
    (G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).ambient_affine_space = A' := rfl

@[simp]
theorem extend_closed_immersion_data_morphism_eq (G : smooth_closed_immersion_data k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.ambient_affine_space ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.ambient_structure_morphism)
    (existence_of_differentiable_determinant_function : gen_generic_preservation (G.emb ≫ τ).ker)
    (h_regular_embedding_2 : tale_covering_condition q ([] : List A'.IdealSheafData)) :
    (G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).ambient_structure_morphism = q := rfl

@[simp]
theorem extend_closed_immersion_data_emb_eq (G : smooth_closed_immersion_data k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.ambient_affine_space ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.ambient_structure_morphism)
    (existence_of_differentiable_determinant_function : gen_generic_preservation (G.emb ≫ τ).ker)
    (h_regular_embedding_2 : tale_covering_condition q ([] : List A'.IdealSheafData)) :
    (G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).emb = G.emb ≫ τ := rfl

private theorem kernel_composition_closed_immersion {expression_valuation_geometric_conditions_5 A A' : Scheme.{u}} (e : expression_valuation_geometric_conditions_5 ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion e] (σ : A ⟶ A') :
    pushforward_ideal σ (Scheme.Hom.ker e) = Scheme.Hom.ker (e ≫ σ) :=
  (Scheme.Hom.ker_comp e σ).symm

theorem codimension_bound_preserved_under_extension [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : smooth_closed_immersion_data k Y p) (polynomial_data_structure : smooth_ideal_sheaf_data_family.{u}) (hAlg : ideal_sheaf_construction_axioms polynomial_data_structure)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient_affine_space ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambient_structure_morphism)
    (existence_of_differentiable_determinant_function : gen_generic_preservation (G.emb ≫ τ).ker)
    (h_regular_embedding_2 : tale_covering_condition q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : constant_rank_condition q τ c) :
    filtration_descends_along_closed_immersion τ (G.extend_data_with_ambient polynomial_data_structure).chain_from_embedding
      ((G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient polynomial_data_structure).chain_from_embedding := by
  have h_zero_locus_prop : pushforward_ideal τ (Scheme.Hom.ker G.emb) = Scheme.Hom.ker (G.emb ≫ τ) :=
    kernel_composition_closed_immersion G.emb τ
  have left_kernel_of_one_minus_eps : gen_generic_preservation (pushforward_ideal τ (Scheme.Hom.ker G.emb)) := by
    rw [h_zero_locus_prop]; exact existence_of_differentiable_determinant_function
  have key : ∀ (J : A'.IdealSheafData) (hJ' : gen_generic_preservation J),
      J = Scheme.Hom.ker (G.emb ≫ τ) →
      filtration_descends_along_closed_immersion τ (G.extend_data_with_ambient polynomial_data_structure).chain_from_embedding
        (polynomial_data_structure k A' q J hJ' ([] : List A'.IdealSheafData) h_regular_embedding_2).toblowup_sequence →
      filtration_descends_along_closed_immersion τ (G.extend_data_with_ambient polynomial_data_structure).chain_from_embedding
        ((G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient polynomial_data_structure).chain_from_embedding := by
    rintro J hJ' rfl h
    exact h
  exact key _ left_kernel_of_one_minus_eps h_zero_locus_prop
    (hAlg.pushforward k G.ambient_affine_space A' G.ambient_structure_morphism q τ hτ c hc hcodim
      (Scheme.Hom.ker G.emb) G.gen_preservation_2 left_kernel_of_one_minus_eps G.tale_covering_cond h_regular_embedding_2)

theorem reduced_scheme_extension_preserves_measure [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (G : smooth_closed_immersion_data k Y p) (polynomial_data_structure : smooth_ideal_sheaf_data_family.{u}) (hAlg : ideal_sheaf_construction_axioms polynomial_data_structure)
    (hw : property_holds_for_all_data polynomial_data_structure)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient_affine_space ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambient_structure_morphism)
    (existence_of_differentiable_determinant_function : gen_generic_preservation (G.emb ≫ τ).ker)
    (h_regular_embedding_2 : tale_covering_condition q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : constant_rank_condition q τ c) :
    (extract_morphism_from_property polynomial_data_structure hw k Y p G).filtration_isomorphic
      (extract_morphism_from_property polynomial_data_structure hw k Y p (G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2)) := by
  have P : tower_morphism_structure (G.extend_data_with_ambient polynomial_data_structure)
      ((G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient polynomial_data_structure) :=
    @tower_morphism_structure.mk_closed_immersion_morphism_data k _ _ Y _ p _ (G.extend_data_with_ambient polynomial_data_structure)
      ((G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient polynomial_data_structure) τ
      (inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)) rfl
      (codimension_bound_preserved_under_extension G polynomial_data_structure hAlg A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2 c hc hcodim)
  exact P.generic_point_specialization_across_presentations (hw k Y p G) (hw k Y p (G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2))

private theorem extended_embedding_factors_through_tau [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : smooth_closed_immersion_data k Y p) (polynomial_data_structure : smooth_ideal_sheaf_data_family.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient_affine_space ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambient_structure_morphism)
    (existence_of_differentiable_determinant_function : gen_generic_preservation (G.emb ≫ τ).ker)
    (h_regular_embedding_2 : tale_covering_condition q ([] : List A'.IdealSheafData)) :
    (G.extend_data_with_ambient polynomial_data_structure).emb ≫
        (show (G.extend_data_with_ambient polynomial_data_structure).ambient_affine_space ⟶
            ((G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient polynomial_data_structure).ambient_affine_space from τ) =
      ((G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient polynomial_data_structure).emb := rfl

private theorem extended_morphism_is_closed_immersion [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : smooth_closed_immersion_data k Y p) (polynomial_data_structure : smooth_ideal_sheaf_data_family.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient_affine_space ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambient_structure_morphism)
    (existence_of_differentiable_determinant_function : gen_generic_preservation (G.emb ≫ τ).ker)
    (h_regular_embedding_2 : tale_covering_condition q ([] : List A'.IdealSheafData)) :
    AlgebraicGeometry.IsClosedImmersion
      (show (G.extend_data_with_ambient polynomial_data_structure).ambient_affine_space ⟶
          ((G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient polynomial_data_structure).ambient_affine_space from τ) :=
  inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)

def build_closed_immersion_extension [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : smooth_closed_immersion_data k Y p) (polynomial_data_structure : smooth_ideal_sheaf_data_family.{u}) (hAlg : ideal_sheaf_construction_axioms polynomial_data_structure)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient_affine_space ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambient_structure_morphism)
    (existence_of_differentiable_determinant_function : gen_generic_preservation (G.emb ≫ τ).ker)
    (h_regular_embedding_2 : tale_covering_condition q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : constant_rank_condition q τ c) :
    tower_morphism_structure (G.extend_data_with_ambient polynomial_data_structure)
      ((G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient polynomial_data_structure) :=
  @tower_morphism_structure.mk_closed_immersion_morphism_data k _ _ Y _ p _ (G.extend_data_with_ambient polynomial_data_structure)
    ((G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient polynomial_data_structure) τ
    (extended_morphism_is_closed_immersion G polynomial_data_structure A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2)
    (extended_embedding_factors_through_tau G polynomial_data_structure A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2)
    (codimension_bound_preserved_under_extension G polynomial_data_structure hAlg A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2 c hc hcodim)

theorem extension_morphism_underlying_map_is_tau [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : smooth_closed_immersion_data k Y p) (polynomial_data_structure : smooth_ideal_sheaf_data_family.{u}) (hAlg : ideal_sheaf_construction_axioms polynomial_data_structure)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.ambient_affine_space ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.ambient_structure_morphism)
    (existence_of_differentiable_determinant_function : gen_generic_preservation (G.emb ≫ τ).ker)
    (h_regular_embedding_2 : tale_covering_condition q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : constant_rank_condition q τ c) :
    (G.build_closed_immersion_extension polynomial_data_structure hAlg A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2 c hc hcodim).ambient_map =
      (show (G.extend_data_with_ambient polynomial_data_structure).ambient_affine_space ⟶
          ((G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient polynomial_data_structure).ambient_affine_space from τ) :=
  @tower_morphism_structure.mk_closed_immersion_morphism_data_morphism_eq k _ _ Y _ p _ (G.extend_data_with_ambient polynomial_data_structure)
    ((G.extend_closed_immersion_data A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient polynomial_data_structure) τ
    (extended_morphism_is_closed_immersion G polynomial_data_structure A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2)
    (extended_embedding_factors_through_tau G polynomial_data_structure A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2)
    (codimension_bound_preserved_under_extension G polynomial_data_structure hAlg A' q τ hτ existence_of_differentiable_determinant_function h_regular_embedding_2 c hc hcodim)

end smooth_closed_immersion_data

end ideal_sheaf_smooth_resolution

end
