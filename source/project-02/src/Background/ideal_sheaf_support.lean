import Mathlib
import Background.scheme_ideal_support
import Background.noetherian_preservation
import Background.ideal_sheaf_comap_support
import Background.lifted_chart_cover
import Background.scheme_presheaf_morphism
import Background.chart_restrict_ideal
import Background.variable_ideal_rees_algebra
import Background.ideal_sheaf_subscheme
import Background.ideal_sheaf_comap_support_3
import Background.smooth_subscheme_covering
import Background.affine_open_ideal_vars
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.irreducible_topology_properties
import Background.closed_immersion_pullback
import Background.blowup_resolution_smooth
import Background.pullback_torsion_data
import Background.divisor_cover_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem restrict_ideal_sheaf_support_iff {Y : Scheme.{u}} (K : Y.IdealSheafData) (V : Y.Opens)
    (v : ↥V.toScheme) :
    v ∈ (ideal_sheaf_data_restrict K V).support ↔ V.ι v ∈ K.support := by
  rw [ideal_sheaf_data_restrict_eq_comap]
  have h : (↑(K.comap V.ι).support : Set ↥V.toScheme) = ⇑V.ι ⁻¹' (↑K.support : Set ↥Y) :=
    comap_support_equals_preimage V.ι K
  exact Set.ext_iff.mp h v

theorem restrict_ideal_sheaf_not_support_iff {Y : Scheme.{u}} (K : Y.IdealSheafData) (V : Y.Opens)
    (v : ↥V.toScheme) :
    v ∉ (ideal_sheaf_data_restrict K V).support ↔ V.ι v ∉ K.support :=
  not_congr (restrict_ideal_sheaf_support_iff K V v)

theorem comap_ideal_sheaf_local_factorization {X X₁ : Scheme.{u}}
    [IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (x₁ : ↥X₁)
    (hx₁ : π x₁ ∉ Z.support) :
    ∃ V : X₁.Opens, x₁ ∈ V ∧
      ideal_sheaf_data_restrict (D.comap π) V =
        ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) V * ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) V ^ 1 := by
  refine ⟨π ⁻¹ᵁ Z.support.compl, hx₁, ?_⟩
  rw [comap_eq_on_compl_support π Z D _ le_rfl,
    modified_sheaf_is_top_off_support π Z _ le_rfl, pow_one,
    Scheme.IdealSheafData.mul_top]

theorem support_inclusion_from_single_index {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (Z D : X.IdealSheafData) (S : Finset (Fin m)) (j : Fin m) (hj : j ∈ S)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (hD : ideal_sheaf_data_restrict D U = c.pullback_ideal {j}) :
    (↑Z.support : Set ↥X) ∩ (U : Set ↥X) ⊆ (↑D.support : Set ↥X) := by
  have hle : ideal_sheaf_data_restrict D U ≤ ideal_sheaf_data_restrict Z U := by
    rw [hD, morphism_evaluation_at_points]
    exact c.chart_function_monotone_in_finset (Finset.singleton_subset_iff.mpr hj)
  intro x hx
  obtain ⟨v, frame_derivative_formula⟩ : ∃ v : ↥U.toScheme, U.ι v = x := ⟨⟨x, hx.2⟩, rfl⟩
  have h1 : v ∈ (ideal_sheaf_data_restrict Z U).support := by
    rw [restrict_ideal_sheaf_support_iff, frame_derivative_formula]
    exact hx.1
  have h2 : v ∈ (ideal_sheaf_data_restrict D U).support := Scheme.IdealSheafData.support_antitone hle h1
  rw [restrict_ideal_sheaf_support_iff, frame_derivative_formula] at h2
  exact h2

theorem support_not_inclusion_from_disjoint_index {X : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace ↥X] (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens}
    (hU : IsAffineOpen U) {m : ℕ} (c : tale_chart_data p U m) (Z D : X.IdealSheafData)
    (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (hD : ideal_sheaf_data_restrict D U = c.pullback_ideal {j})
    (x : ↥X) (hxU : x ∈ U) (h_is_integral_17 : x ∈ Z.support) :
    ¬ ((↑Z.support : Set ↥X) ∩ (U : Set ↥X) ⊆ (↑D.support : Set ↥X)) := by
  intro hsub
  obtain ⟨i, hi⟩ := fin_compl_order_embedding_surjective_onto_compl m S hj
  have hD' : ideal_sheaf_data_restrict D U = c.pullback_ideal {fin_compl_order_embedding m S i} := by
    rw [hi]; exact hD
  have hG : ideal_sheaf_data_restrict (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)
      = (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S morphism_evaluation_at_points).pullback_ideal {i} :=
    c.comap_ideal_sheaf_singleton hU Z S morphism_evaluation_at_points i D hD'
  have h_locally_principal_4 : locally_principal_ideal (ideal_sheaf_data_restrict (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)) := by
    refine ideal_sheaf_data_local_condition_implies_global
      (p := (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p)) _ ?_
    intro y
    refine ⟨⊤, trivial, m - S.card, (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S morphism_evaluation_at_points).chart_restrict_ideal_sheaf_smooth_resolution_2 ⊤,
      Or.inr ⟨i, ?_⟩⟩
    rw [hG]
    exact (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S morphism_evaluation_at_points).chart_restrict_index_commute ⊤ {i}
  have cubic_diophantine_bound_for_helper_fn : ∀ y : ↥(Z.subschemeι ⁻¹ᵁ U).toScheme,
      y ∈ (ideal_sheaf_data_restrict (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).support := by
    intro y
    rw [restrict_ideal_sheaf_support_iff]
    have hyU : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (U : Set ↥X) := y.2
    have poly_arg_vanishes : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (↑Z.support : Set ↥X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι Z]
      exact Set.mem_range_self _
    have hmem : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (↑D.support : Set ↥X) :=
      hsub ⟨poly_arg_vanishes, hyU⟩
    have h2 : ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈
        (↑(D.comap Z.subschemeι).support : Set ↥Z.subscheme) := by
      rw [comap_support_equals_preimage Z.subschemeι D]
      exact hmem
    exact h2
  obtain ⟨z, hz⟩ : ∃ z : ↥Z.subscheme, Z.subschemeι z = x := by
    have hxr : x ∈ Set.range (⇑Z.subschemeι) := by
      rw [Scheme.IdealSheafData.range_subschemeι Z]
      exact h_is_integral_17
    exact hxr
  have h_mem_u : z ∈ Z.subschemeι ⁻¹ᵁ U := by
    show Z.subschemeι z ∈ U
    rw [hz]
    exact hxU
  obtain ⟨y₀, -⟩ : ∃ y₀ : ↥(Z.subschemeι ⁻¹ᵁ U).toScheme, (Z.subschemeι ⁻¹ᵁ U).ι y₀ = z :=
    ⟨⟨z, h_mem_u⟩, rfl⟩
  exact h_locally_principal_4.irreducible_component_not_in_support
    (irreducibleComponent_mem_irreducibleComponents y₀) (fun w _ => cubic_diophantine_bound_for_helper_fn w)

theorem boundary_ideal_local_factorization_smooth : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion) →
      locally_generated_by_chart T.stratum_inclusion Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), normalized_blowup π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (ideal_sheaf_data_ker_of_morphism π Z D).comap U'.ι * ((ideal_sheaf_data_comap π Z).comap U'.ι) ^ ε := by
  intro T hV Z h_divisor h_regular_embedding_2 X' π hπ D hD x'
  have : AlgebraicGeometry.IsNoetherian T.scheme := hV.noetherian_scheme_from_condition
  have : NoetherianSpace ↥T.scheme := inferInstance
  have : AlgebraicGeometry.IsNoetherian X' := noetherian_of_ideal_condition hπ
  have : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  by_cases hx : π x' ∈ Z.support
  · obtain ⟨U, hxU, m, c, a, S, witness_exists, hnone, hsome, hZU⟩ := h_regular_embedding_2.elim_2 hx
    obtain ⟨i, hi, d_is_integral⟩ := List.mem_iff_getElem.mp hD
    have hx'U : x' ∈ π ⁻¹ᵁ U := hxU
    obtain ⟨s, hs, B, h_obtain_result_4⟩ :
        ∃ (s : Fin m) (_ : s ∈ S) (B : lifted_chart_data π c S s), x' ∈ B.domain := by
      obtain ⟨s, hs, hmem⟩ := chosen_lifted_charts_cover π c S hπ hZU x' hx'U
      exact ⟨s, hs, _, hmem⟩
    cases hai : a i with
    | none =>
      have galois_stab_snd : ideal_sheaf_data_restrict D U = ⊤ := by
        have h1 := hnone i hi hai
        rwa [d_is_integral] at h1
      refine ⟨B.domain, 0, h_obtain_result_4, Or.inl rfl, ?_, ?_⟩
      · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
        obtain ⟨V, hxV, h_witness_150⟩ := hV'
        exact absurd (h_witness_150 ⟨hx, hxV⟩)
          (vanishing_locus_complement D U _ hxU galois_stab_snd)
      · show ideal_sheaf_data_restrict (D.comap π) B.domain =
          ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) B.domain *
            ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) B.domain ^ 0
        rw [B.comap_ideal_sheaf_trivial D galois_stab_snd, B.ideal_sheaf_map_domain_top_hypothesis Z D galois_stab_snd,
          pow_zero, mul_one]
    | some t =>
      have h_mul_le_12 : ideal_sheaf_data_restrict D U = c.pullback_ideal {t} := by
        have h1 := hsome i hi t hai
        rwa [d_is_integral] at h1
      by_cases htS : t ∈ S
      · by_cases height_one_spectrum_of_maximal : t = s
        · rw [height_one_spectrum_of_maximal] at h_mul_le_12
          have asymptotic_coefficient_limit : ∃ V : T.scheme.Opens, π x' ∈ V ∧
              ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆
                (↑D.support : Set ↥T.scheme) :=
            ⟨U, hxU,
              support_inclusion_from_single_index T.stratum_inclusion c Z D S s hs hZU h_mul_le_12⟩
          refine ⟨B.domain, 1, h_obtain_result_4, Or.inr rfl, ⟨fun _ => asymptotic_coefficient_limit, fun _ => rfl⟩, ?_⟩
          show ideal_sheaf_data_restrict (D.comap π) B.domain =
            ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) B.domain *
              ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) B.domain ^ 1
          rw [B.comap_domain_eq_singleton D h_mul_le_12,
            B.ideal_sheaf_map_domain_eq_top Z D hs hZU h_mul_le_12,
            B.comap_domain_singleton Z hs hZU, pow_one,
            Scheme.IdealSheafData.top_mul]
        · have asymptotic_coefficient_limit : ∃ V : T.scheme.Opens, π x' ∈ V ∧
              ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆
                (↑D.support : Set ↥T.scheme) :=
            ⟨U, hxU,
              support_inclusion_from_single_index T.stratum_inclusion c Z D S t htS hZU h_mul_le_12⟩
          refine ⟨B.domain, 1, h_obtain_result_4, Or.inr rfl, ⟨fun _ => asymptotic_coefficient_limit, fun _ => rfl⟩, ?_⟩
          show ideal_sheaf_data_restrict (D.comap π) B.domain =
            ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) B.domain *
              ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) B.domain ^ 1
          rw [B.comap_domain_product D t htS height_one_spectrum_of_maximal h_mul_le_12,
            B.blowup_ideal_sheaf_compat Z D hs hZU t htS height_one_spectrum_of_maximal h_mul_le_12,
            B.comap_domain_singleton Z hs hZU, pow_one]
      · refine ⟨B.domain, 0, h_obtain_result_4, Or.inl rfl, ?_, ?_⟩
        · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
          exfalso
          obtain ⟨V, hxV, h_witness_150⟩ := hV'
          obtain ⟨W, hxW, h_prod_bound_3⟩ :
              ∃ W : T.scheme.affineOpens, π x' ∈ W.1 ∧ W.1 ≤ U ⊓ V := by
            apply Scheme.exists_smaller_affine_open_contained_in_open
            exact (⟨hxU, hxV⟩ : π x' ∈ U ⊓ V)
          have hWU : W.1 ≤ U := h_prod_bound_3.trans inf_le_left
          have hWV : W.1 ≤ V := h_prod_bound_3.trans inf_le_right
          have hZW := section_restriction_compat hWU c Z S hZU
          have h_bound_14 := section_restriction_compat hWU c D {t} h_mul_le_12
          refine support_not_inclusion_from_disjoint_index T.stratum_inclusion W.2
            (c.restrict_embedding_to_smaller_subalgebra hWU) Z D S t htS hZW h_bound_14 (π x') hxW hx ?_
          intro w hw
          exact h_witness_150 ⟨hw.1, SetLike.coe_subset_coe.mpr hWV hw.2⟩
        · show ideal_sheaf_data_restrict (D.comap π) B.domain =
            ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) B.domain *
              ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) B.domain ^ 0
          rw [B.comap_ideal_sheaf_singleton_index D t htS h_mul_le_12,
            B.ideal_sheaf_map_domain_eq_singleton Z D hs hZU t htS h_mul_le_12, pow_zero, mul_one]
  · obtain ⟨V, hxV, prime_spec⟩ := comap_ideal_sheaf_local_factorization π Z D x' hx
    refine ⟨V, 1, hxV, Or.inr rfl, ?_, prime_spec⟩
    refine ⟨fun _ => ⟨Z.support.compl, hx, ?_⟩, fun _ => rfl⟩
    intro y hy
    exact absurd hy.1 hy.2

end ideal_sheaf_smooth_resolution

end
