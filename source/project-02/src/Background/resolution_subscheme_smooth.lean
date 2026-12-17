import Mathlib
import Background.blowup_factorization
import Background.smooth_subscheme_covering
import Background.ideal_sheaf_localization_4
import Background.smooth_morphism_conditions
import Background.ideal_sheaf_localization_3
import Background.stalk_ideal_germ
import Background.irreducible_topology_properties
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.smooth_closed_immersion
import Background.blowup_resolution_smooth
import Background.atlas_chart_immersions
import Background.divisor_cover_construction
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private def restrict_chart_to_open {Y : Scheme.{u}} {k : Type u} [Field k] {q : Y ⟶ Spec (CommRingCat.of k)}
    {V : Y.Opens} {m : ℕ} (c : tale_chart_data q V m)
    (jacobian_nondegenerate : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map)) :
    tale_chart_data (V.ι ≫ q) (⊤ : V.toScheme.Opens) m where
  map := (⊤ : V.toScheme.Opens).ι ≫ c.map
  tale_chart_commute := by rw [Category.assoc, c.tale_chart_commute]
  etale_map := jacobian_nondegenerate

private theorem chart_restriction_preserves_ideal_sheaf {Y : Scheme.{u}} {k : Type u} [Field k]
    {q : Y ⟶ Spec (CommRingCat.of k)} {V : Y.Opens} {m : ℕ} (c : tale_chart_data q V m)
    (jacobian_nondegenerate : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map))
    (S : Finset (Fin m)) :
    ideal_sheaf_data_restrict (c.pullback_ideal S) (⊤ : V.toScheme.Opens) = (restrict_chart_to_open c jacobian_nondegenerate).pullback_ideal S := by
  simp only [ideal_sheaf_data_restrict_eq_comap, tale_chart_data.pullback_ideal_eq]
  exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem no_point_in_full_support_contradiction {Z : Scheme.{u}} {k : Type u} [Field k]
    (p : Z ⟶ Spec (CommRingCat.of k)) (morphism_evaluation_at_points : IsAffineOpen (⊤ : Z.Opens)) {m : ℕ}
    (c : tale_chart_data p (⊤ : Z.Opens) m) (j : Fin m) (D : Z.IdealSheafData)
    (hD : ideal_sheaf_data_restrict D (⊤ : Z.Opens) = c.pullback_ideal {j})
    (hsupp : ∀ y : ↥Z, y ∈ D.support) (y₀ : ↥Z) : False := by
  have hnzd := covering_nonzero_divisors morphism_evaluation_at_points c j
  have hno : ∀ y : ↥Z, y ∉ Z.basicOpen (c.mv_polynomial_var_image j) := by
    intro y hy
    have hu := (Z.mem_basicOpen (c.mv_polynomial_var_image j) y trivial).mp hy
    have h1 : stalk_ideal D y ≠ ⊤ := (mem_support_iff_stalk_ne_top D y).mp (hsupp y)
    apply h1
    rw [stalk_ideal_from_affine_cover_generator p morphism_evaluation_at_points c j D hD y trivial, Ideal.span_singleton_eq_top]
    exact hu
  have hnil : IsNilpotent (c.mv_polynomial_var_image j) := by
    rw [Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact morphism_evaluation_at_points.isCompact]
    refine le_antisymm ?_ bot_le
    intro y hy
    exact absurd hy (hno y)
  obtain ⟨n, hn⟩ := hnil
  have house_one_le_one_house_function_and_theta_polynomials : (1 : ↑(Z.presheaf.obj (Opposite.op (⊤ : Z.Opens)))) = 0 :=
    (mem_nonZeroDivisors_iff.mp (pow_mem hnzd n)).2 1 (by rw [one_mul, hn])
  have h1 : stalk_ideal D y₀ ≠ ⊤ := (mem_support_iff_stalk_ne_top D y₀).mp (hsupp y₀)
  apply h1
  rw [stalk_ideal_from_affine_cover_generator p morphism_evaluation_at_points c j D hD y₀ trivial, Ideal.eq_top_iff_one]
  have h_one_eq_zero : (1 : ↑(Z.presheaf.stalk y₀)) = 0 := by
    have h := congrArg (CommRingCat.Hom.hom (Z.presheaf.germ (⊤ : Z.Opens) y₀ trivial)) house_one_le_one_house_function_and_theta_polynomials
    simp at h
  rw [h_one_eq_zero]
  exact Submodule.zero_mem _

theorem local_chart_implies_global_property {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (K : Y.IdealSheafData)
    (hfin : (irreducibleComponents ↥Y).Finite)
    (hloc : ∀ y : ↥Y, y ∈ K.support → ∃ (U : Y.Opens) (_ : y ∈ U) (m : ℕ)
      (ch : tale_chart_data q U m) (S : Finset (Fin m)),
      S.Nonempty ∧ ideal_sheaf_data_restrict K U = ch.pullback_ideal S) :
    gen_generic_preservation K := by
  rw [ideal_sheaf_avoids_irreducible_components_iff]
  intro T hT sub_mem_span
  have h_irred_component_2 : IsIrreducible T := hT.1
  have h_finite_complement : (irreducibleComponents ↥Y \ {T}).Finite := hfin.subset Set.sdiff_subset
  have h_is_closed : IsClosed (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion h_finite_complement
      (fun s hs => isClosed_of_mem_irreducibleComponents s hs.1)
  have h_dim_result : ∀ z : ↥Y, z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) → z ∈ T := by
    intro z hz
    by_cases q_exists : irreducibleComponent z = T
    · rw [← q_exists]
      exact mem_irreducibleComponent
    · exact (hz (Set.mem_sUnion.mpr ⟨irreducibleComponent z,
        ⟨irreducibleComponent_mem_irreducibleComponents z,
          fun hmem => q_exists (Set.mem_singleton_iff.mp hmem)⟩,
        mem_irreducibleComponent⟩)).elim
  obtain ⟨x, h_prod_ne_zero, h_x_ne_zero⟩ :
      ∃ x : ↥Y, x ∈ T ∧ x ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    by_contra hcon
    push Not at hcon
    have hsub : T ⊆ ⋃₀ ((h_finite_complement.toFinset : Finset (Set ↥Y)) : Set (Set ↥Y)) := by
      intro t ht
      rw [Set.Finite.coe_toFinset]
      exact hcon t ht
    obtain ⟨C, h_image_in_r, h_analyticity_2⟩ := isIrreducible_iff_sUnion_isClosed.mp h_irred_component_2 h_finite_complement.toFinset
      (fun C hC => isClosed_of_mem_irreducibleComponents C (h_finite_complement.mem_toFinset.mp hC).1) hsub
    have hC := h_finite_complement.mem_toFinset.mp h_image_in_r
    exact hC.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm (hT.2 hC.1.1 h_analyticity_2) h_analyticity_2))
  obtain ⟨U, hxU, m, ch, S, nonempty_set, hKU⟩ := hloc x (sub_mem_span h_prod_ne_zero)
  obtain ⟨j, h_mem_filter_10⟩ := nonempty_set
  have h_witness_98 : IsOpen ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) :=
    U.isOpen.inter h_is_closed.isOpen_compl
  obtain ⟨V, h_affine_open_4, hxV, h_approx_bound_11⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⟨(U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ, h_witness_98⟩ : Y.Opens) from
      ⟨hxU, h_x_ne_zero⟩)
  have h_mem_nhds_2 : (V : Set ↥Y) ⊆ ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) := h_approx_bound_11
  have hVU : V ≤ U := fun z hz => (h_mem_nhds_2 hz).1
  have h_subring_refinement : ∀ z : ↥Y, z ∈ V → z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) :=
    fun z hz => (h_mem_nhds_2 hz).2
  have hKV : ideal_sheaf_data_restrict K V = (ch.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal S :=
    section_restriction_compat hVU ch K S hKU
  have : IsAffine V.toScheme := h_affine_open_4
  have top_is_affine_open : IsAffineOpen (⊤ : V.toScheme.Opens) := isAffineOpen_top V.toScheme
  have jacobian_nondegenerate : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ (ch.restrict_embedding_to_smaller_subalgebra hVU).map) := by
    have : AlgebraicGeometry.Etale (ch.restrict_embedding_to_smaller_subalgebra hVU).map := (ch.restrict_embedding_to_smaller_subalgebra hVU).etale_map
    infer_instance
  have h_span_membership_3 : ∀ y : ↥V.toScheme, (V.ι).base y ∈ V := by
    intro y
    have h : ((V.ι).base y) ∈ (V : Set ↥Y) := by
      rw [← Scheme.Opens.range_ι V]
      exact ⟨y, rfl⟩
    exact h
  have hsupp : ∀ y : ↥V.toScheme,
      y ∈ ((ch.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal ({j} : Finset (Fin m))).support := by
    intro y
    have hyV : (V.ι).base y ∈ V := h_span_membership_3 y
    have hyT : (V.ι).base y ∈ T := h_dim_result _ (h_subring_refinement _ hyV)
    have hmem : (V.ι).base y ∈ (K.support : Set ↥Y) := sub_mem_span hyT
    have h2 : y ∈ ((K.comap V.ι).support : Set ↥V.toScheme) := by
      rw [comap_support_equals_preimage V.ι K]
      exact hmem
    have h3 : y ∈ ((ch.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal S).support := by
      rw [← hKV, ideal_sheaf_data_restrict_eq_comap]
      exact h2
    rw [← multiplicity_pos_iff_support] at h3 ⊢
    exact le_trans h3 (ideal_sheaf_order_antitone
      ((ch.restrict_embedding_to_smaller_subalgebra hVU).chart_function_monotone_in_finset (Finset.singleton_subset_iff.mpr h_mem_filter_10)) y)
  have y₀ : ↥V.toScheme := (⟨x, hxV⟩ : ↥V)
  exact no_point_in_full_support_contradiction (V.ι ≫ q) top_is_affine_open (restrict_chart_to_open (ch.restrict_embedding_to_smaller_subalgebra hVU) jacobian_nondegenerate) j
    ((ch.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal ({j} : Finset (Fin m)))
    (chart_restriction_preserves_ideal_sheaf (ch.restrict_embedding_to_smaller_subalgebra hVU) jacobian_nondegenerate ({j} : Finset (Fin m))) hsupp y₀

namespace adapted_cover_data

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev resolution_subscheme (C : adapted_cover_data p τ I c) : Scheme.{u} :=
  C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subscheme

abbrev resolution_subscheme_morphism (C : adapted_cover_data p τ I c) :
    C.resolution_subscheme ⟶ Spec (CommRingCat.of k) :=
  C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι ≫ C.proj ≫ p

theorem resolution_subscheme_is_smooth (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.Smooth C.resolution_subscheme_morphism :=
  ((ideal_sheaf_smooth_over_field_iff (C.proj ≫ p) C.finite_open_cover_data_2.divisor_ideal_sheaf_data).mp
    C.proj_compose_eq_target).2

theorem resolution_subscheme_satisfies (C : adapted_cover_data p τ I c) :
    tale_covering_condition C.resolution_subscheme_morphism ([] : List C.resolution_subscheme.IdealSheafData) := by
  have : AlgebraicGeometry.Smooth C.resolution_subscheme_morphism := C.resolution_subscheme_is_smooth
  exact smooth_global_condition C.resolution_subscheme_morphism

theorem resolution_subscheme_is_affine (C : adapted_cover_data p τ I c) : IsAffine C.resolution_subscheme := by
  have : IsAffine C.finite_open_cover_data_2.sum_phi := C.is_affine
  exact isAffine_of_isAffineHom C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι

instance resolution_subscheme_is_affine_instance (C : adapted_cover_data p τ I c) : IsAffine C.resolution_subscheme :=
  C.resolution_subscheme_is_affine

theorem resolution_target_is_affine (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    IsAffine C.pullback_scheme_adapted_cover_pullback_factorization := by
  have : IsAffine C.finite_open_cover_data_2.sum_phi := C.is_affine
  have := C.pullback_snd_closed_immersion
  exact isAffine_of_isAffineHom C.pullback_snd_x

instance resolution_target_is_affine_instance (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    IsAffine C.pullback_scheme_adapted_cover_pullback_factorization :=
  C.resolution_target_is_affine

theorem noetherian_source_implies_coherent_ker (C : adapted_cover_data p τ I c)
    [TopologicalSpace.NoetherianSpace ↥C.finite_open_cover_data_2.sum_phi] :
    gen_generic_preservation C.finite_open_cover_data_2.divisor_ideal_sheaf_data := by
  refine local_chart_implies_global_property (C.proj ≫ p) C.finite_open_cover_data_2.divisor_ideal_sheaf_data
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨i, hi⟩ := C.finite_open_cover_data_2.exists_open_cover y
  rcases C.exists_derivations_with_range_and_nonvanishing_conditions i with htop | ⟨n, ch, j, hch⟩
  · exfalso
    have h1 : ideal_sheaf_data_restrict C.finite_open_cover_data_2.divisor_ideal_sheaf_data (C.finite_open_cover_data_2.atlas_chart_opens_range i) = ⊤ := by
      rw [divisor_cover_construction.finite_open_cover_data.structure_sheaf_comap_iso, htop]
      simp
    exact support_avoid_open_with_trivial_ideal _ _ h1 y hi hy
  · refine ⟨C.finite_open_cover_data_2.atlas_chart_opens_range i, hi, n, C.finite_open_cover_data_2.pullback_affine_chart i ch, {j},
      ⟨j, Finset.mem_singleton_self j⟩, ?_⟩
    rw [divisor_cover_construction.finite_open_cover_data.structure_sheaf_comap_iso, hch,
      divisor_cover_construction.finite_open_cover_data.comap_composition_with_inverse]

theorem ker_leq_target_ideal (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.closed_immersion_factorization_morphism ≤ C.ideal_sheaf_data_on_subscheme := by
  rw [C.subscheme_ideal_sheaf_data_via_factorization]
  exact ker_le_map_ideal_sheaf C.closed_immersion_factorization_morphism (I.comap C.pullback_fst_x)

theorem target_support_subset_ker_support (C : adapted_cover_data p τ I c)
    [IsClosedImmersion τ] :
    (C.ideal_sheaf_data_on_subscheme.support : Set ↥C.resolution_subscheme) ⊆
      ((Scheme.Hom.ker C.closed_immersion_factorization_morphism).support : Set ↥C.resolution_subscheme) := by
  intro x hx
  have hx' : x ∈ C.ideal_sheaf_data_on_subscheme.support := hx
  rw [mem_support_iff_stalk_ne_top] at hx'
  show x ∈ (Scheme.Hom.ker C.closed_immersion_factorization_morphism).support
  rw [mem_support_iff_stalk_ne_top]
  intro existence_of_differentiable_determinant_function
  have h1 := stalk_ideal_monotone (ker_leq_target_ideal C) x
  rw [existence_of_differentiable_determinant_function, top_le_iff] at h1
  exact hx' h1

theorem local_finite_gen_implies_coherent_ker (C : adapted_cover_data p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.resolution_subscheme]
    (hloc : ∀ x : ↥C.pullback_scheme_adapted_cover_pullback_factorization, ∃ (W : C.resolution_subscheme.Opens)
      (_ : C.closed_immersion_factorization_morphism.base x ∈ W) (m : ℕ) (ch : tale_chart_data C.resolution_subscheme_morphism W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ ideal_sheaf_data_restrict (Scheme.Hom.ker C.closed_immersion_factorization_morphism) W = ch.pullback_ideal S) :
    gen_generic_preservation (Scheme.Hom.ker C.closed_immersion_factorization_morphism) := by
  refine local_chart_implies_global_property C.resolution_subscheme_morphism (Scheme.Hom.ker C.closed_immersion_factorization_morphism)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨x, hx⟩ : ∃ x : ↥C.pullback_scheme_adapted_cover_pullback_factorization, C.closed_immersion_factorization_morphism.base x = y := by
    have hr : ((Scheme.Hom.ker C.closed_immersion_factorization_morphism).support : Set ↥C.resolution_subscheme)
        = Set.range (⇑C.closed_immersion_factorization_morphism) := by
      rw [Scheme.Hom.support_ker]
      exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
        C.closed_immersion_factorization_morphism).isClosed_range.closure_eq
    have hy' : y ∈ Set.range (⇑C.closed_immersion_factorization_morphism) := by
      rw [← hr]; exact hy
    exact hy'
  obtain ⟨W, hW, m, ch, S, hS, hres⟩ := hloc x
  exact ⟨W, hx ▸ hW, m, ch, S, hS, hres⟩

theorem local_finite_gen_implies_coherent_target (C : adapted_cover_data p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.resolution_subscheme]
    (hloc : ∀ x : ↥C.pullback_scheme_adapted_cover_pullback_factorization, ∃ (W : C.resolution_subscheme.Opens)
      (_ : C.closed_immersion_factorization_morphism.base x ∈ W) (m : ℕ) (ch : tale_chart_data C.resolution_subscheme_morphism W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ ideal_sheaf_data_restrict (Scheme.Hom.ker C.closed_immersion_factorization_morphism) W = ch.pullback_ideal S) :
    gen_generic_preservation C.ideal_sheaf_data_on_subscheme := by
  have existence_of_differentiable_determinant_function := C.local_finite_gen_implies_coherent_ker hloc
  rw [ideal_sheaf_avoids_irreducible_components_iff] at existence_of_differentiable_determinant_function ⊢
  intro T hT sub_mem_span
  exact existence_of_differentiable_determinant_function T hT (sub_mem_span.trans (C.target_support_subset_ker_support))

theorem krull_dim_strictly_decreases (C : adapted_cover_data p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [TopologicalSpace.NoetherianSpace ↥C.finite_open_cover_data_2.sum_phi]
    [Nonempty ↥C.resolution_subscheme] :
    scheme_dim C.resolution_subscheme < scheme_dim C.finite_open_cover_data_2.sum_phi := by
  have : AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := C.locally_of_finite_type_2
  have : AlgebraicGeometry.QuasiCompact (C.proj ≫ p) := C.quasi_compact_2
  have existence_of_differentiable_determinant_function : gen_generic_preservation (Scheme.Hom.ker C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι) := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact C.noetherian_source_implies_coherent_ker
  exact closed_immersion_dim_strictly_decreases (C.proj ≫ p)
    C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι existence_of_differentiable_determinant_function

end adapted_cover_data

end ideal_sheaf_smooth_resolution

end
