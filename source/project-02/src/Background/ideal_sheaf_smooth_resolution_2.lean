import Mathlib
import Background.variable_ideal_rees_algebra
import Background.smooth_subscheme_covering
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.smooth_ideal_local_support
import Background.ideal_sheaf_localization_3
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.ideal_sheaf_restriction_3
import Background.divisor_cover_construction
import Background.ideal_sheaf_pullback_4

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def pullback_preserves_log_canonical_ideal_sheaf_smooth_resolution : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P Y : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (D : P.IdealSheafData), ideal_sheaf_smooth_over_field p D → ideal_sheaf_smooth_over_field (g ≫ p) (D.comap g)

private theorem comap_commutes {P Y : Scheme.{u}} (g : Y ⟶ P)
    (I : P.IdealSheafData) {U : P.Opens} {V : Y.Opens} {f : V.toScheme ⟶ U.toScheme}
    (hf : f ≫ U.ι = V.ι ≫ g) :
    ideal_sheaf_data_restrict (I.comap g) V = (ideal_sheaf_data_restrict I U).comap f := by
  rw [ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hf]

private theorem comap_monotone_x {P Y : Scheme.{u}} (g : Y ⟶ P)
    {I J : P.IdealSheafData} {U : P.Opens}
    (hle : ideal_sheaf_data_restrict I U ≤ ideal_sheaf_data_restrict J U) (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) :
    ideal_sheaf_data_restrict (I.comap g) V ≤ ideal_sheaf_data_restrict (J.comap g) V := by
  have hf : (Y.homOfLE hV ≫ (g ∣_ U)) ≫ U.ι = V.ι ≫ g := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  rw [comap_commutes g I hf,
    comap_commutes g J hf]
  exact Scheme.IdealSheafData.comap_mono _ hle

theorem ideal_sheaf_local_covering_condition.implies_ideal_sheaf_smooth_resolution {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : ideal_sheaf_local_covering_condition k p A μ H) :
    ideal_sheaf_smooth_over_field p H := by
  refine ideal_sheaf_data_property_from_local_condition H ?_
  intro x
  obtain ⟨U, hU, hxU, p_j_eq_two_false⟩ := h x
  rcases p_j_eq_two_false with ⟨-, htop⟩ | ⟨n, c, j, h_sub_map_le_sub, -⟩
  · obtain ⟨U', m, h_x_in_u, h_matrix_product_one, -, ⟨c'⟩⟩ := smooth_point_has_local_etale_chart_in_given_open p x U hxU
    exact ⟨U', h_x_in_u, m, c', Or.inl (section_top_restriction_top H h_matrix_product_one htop)⟩
  · exact ⟨U, hxU, n, c, Or.inr ⟨j, h_sub_map_le_sub⟩⟩

theorem ideal_sheaf_local_covering_condition.pullback_local_support {k : Type u} [Field k] [CharZero k]
    {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : ideal_sheaf_local_covering_condition k p A μ H) (hμ : 1 ≤ μ)
    (flat_graded_quotient : ∀ y : Y, y ∈ (H.comap g).support →
      ∃ (V : Y.Opens) (n : ℕ) (c : tale_chart_data (g ≫ p) V n) (j : Fin n),
        y ∈ V ∧ ideal_sheaf_data_restrict (H.comap g) V = c.pullback_ideal {j}) :
    ideal_sheaf_local_covering_condition k (g ≫ p) (A.comap g) μ (H.comap g) := by
  intro y
  by_cases hy : y ∈ (H.comap g).support
  · obtain ⟨V, n, c, j, hyV, special_repr_impl⟩ := flat_graded_quotient y hy
    have hx : g.base y ∈ H.support := (Scheme.IdealSheafData.comap_support_iff ..).mp hy
    obtain ⟨U, hU, hxU, p_j_eq_two_false⟩ := h (g.base y)
    have hle : ideal_sheaf_data_restrict H U ≤ ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k p A μ) U := by
      rcases p_j_eq_two_false with ⟨-, htop⟩ | ⟨n₀, c₀, j₀, h_sub_map_le_sub, unitary_inverse_product⟩
      · exact absurd hx (support_avoid_open_with_trivial_ideal H U htop _ hxU)
      · rw [h_sub_map_le_sub]
        exact unitary_inverse_product
    have h_mem_inf_preimage : y ∈ (V ⊓ g ⁻¹ᵁ U : Y.Opens) := ⟨hyV, hxU⟩
    obtain ⟨V', h_v_exists_2, h_main_13, subspace_exists⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens h_mem_inf_preimage
    have h_v'_property : V' ≤ V := le_trans subspace_exists inf_le_left
    have v_le_u : V' ≤ g ⁻¹ᵁ U := le_trans subspace_exists inf_le_right
    have heq : ideal_sheaf_data_restrict (H.comap g) V' = (c.restrict_embedding_to_smaller_subalgebra h_v'_property).pullback_ideal {j} :=
      section_restriction_compat h_v'_property c (H.comap g) {j} special_repr_impl
    refine ⟨V', h_v_exists_2, h_main_13, Or.inr ⟨n, c.restrict_embedding_to_smaller_subalgebra h_v'_property, j, heq, ?_⟩⟩
    have hgoal : (c.restrict_embedding_to_smaller_subalgebra h_v'_property).pullback_ideal {j} ≤
        ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k (g ≫ p) (A.comap g) μ) V' := by
      rw [← heq, ideal_sheaf_comap_commutes_with_smooth_morphism k p g A μ]
      exact comap_monotone_x g hle V' v_le_u
    exact hgoal
  · have h_witness_98 : IsOpen (((H.comap g).support : Set ↥Y)ᶜ) :=
      (H.comap g).support.2.isOpen_compl
    obtain ⟨V, h_affine_open_4, hyV, hVW⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show y ∈ (⟨((H.comap g).support : Set ↥Y)ᶜ, h_witness_98⟩ : Y.Opens) from hy)
    refine ⟨V, h_affine_open_4, hyV, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro z hz hzV
      have hz2 := hz
      rw [smooth_comap_ideal_sheaf_sing_locus_pullback k p g A μ] at hz2
      have hz3 : g.base z ∈ H.support := h.support_subset_of_relation hμ hz2
      have h_z_support : z ∈ (H.comap g).support := (Scheme.IdealSheafData.comap_support_iff ..).mpr hz3
      exact (hVW hzV) h_z_support
    · refine (ideal_sheaf_smooth_resolution.ideal_sheaf_localization_eq_top_iff _ _).mpr ?_
      intro z hzV
      exact hVW hzV

theorem ideal_sheaf_local_covering_condition.pullback_global {k : Type u} [Field k]
    [CharZero k] {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P)
    [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    {A : P.IdealSheafData} {μ : ℕ} {H : P.IdealSheafData}
    (gauss_valuation_on_polynomials : pullback_preserves_log_canonical_ideal_sheaf_smooth_resolution.{u})
    (hH : ideal_sheaf_smooth_over_field p H)
    (h : ideal_sheaf_local_covering_condition k p A μ H) (hμ : 1 ≤ μ) :
    ideal_sheaf_local_covering_condition k (g ≫ p) (A.comap g) μ (H.comap g) := by
  refine ideal_sheaf_local_covering_condition.pullback_local_support g h hμ ?_
  intro y hy
  obtain ⟨V, m, c, j, hyV, heq⟩ :=
    support_local_description (g ≫ p) (H.comap g)
      (gauss_valuation_on_polynomials k P Y p g H hH) y hy
  exact ⟨V, m, c, j, hyV, heq⟩

theorem implies_main_result_ideal_sheaf_smooth_resolution
    (gauss_valuation_on_polynomials : pullback_preserves_log_canonical_ideal_sheaf_smooth_resolution.{u}) : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_3.{u} := by
  intro k hk transition_matrix_existence P p homogeneous_submodule_as_span hfp Y g hsg hfg A μ hμ H hH
  exact ideal_sheaf_local_covering_condition.pullback_global g gauss_valuation_on_polynomials
    (ideal_sheaf_local_covering_condition.implies_ideal_sheaf_smooth_resolution hH) hH hμ

end ideal_sheaf_smooth_resolution

end
