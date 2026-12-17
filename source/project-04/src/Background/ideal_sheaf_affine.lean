import Mathlib
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.lifted_chart_cover
import Background.scheme_presheaf_morphism
import Background.vanishing_ideal_schemes
import Background.smooth_composition_preserved
import Background.chart_restrict_ideal
import Background.ideal_sheaf_operations
import Background.variable_ideal_rees_algebra
import Background.sheaf_domain_restriction
import Background.ideal_sheaf_subscheme
import Background.ideal_sheaf_comap_support_3
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.kahler_differential_basis
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_scheme_properties
import Background.colon_ideal_map_bound
import Background.scheme_structure_morphism
import Background.ideal_sheaf_ring_equiv
import Background.derivation_ideal_closure
import Background.colon_ideal_sheaf
import Background.ideal_sheaf_jacobian_2
import Background.ideal_sheaf_pullback
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

private theorem ideal_sheaf_mul_on_affine {Y : Scheme.{u}} (A B : Y.IdealSheafData) (V : Y.affineOpens) :
    (A * B).ideal V = A.ideal V * B.ideal V := rfl

private theorem ideal_sheaf_pow_on_affine {Y : Scheme.{u}} (A : Y.IdealSheafData) (n : ℕ)
    (V : Y.affineOpens) : (A ^ n).ideal V = A.ideal V ^ n :=
  congrFun (Scheme.IdealSheafData.ideal_pow A n) V

private theorem top_ideal_sheaf_on_affine {Y : Scheme.{u}} (V : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal V = ⊤ := by simp

private theorem top_ideal_sheaf_on_opens {Y : Scheme.{u}} (V : Y.Opens) :
    ideal_sheaf_data_restrict (⊤ : Y.IdealSheafData) V = ⊤ := Scheme.IdealSheafData.comap_top _

private theorem ideal_le_on_affine_open {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A ≤ B)
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := h V

private theorem ideal_map_congr_of_eq {R S : Type u} [CommRing R] [CommRing S] {F G : Type u}
    [FunLike F R S] [RingHomClass F R S] [FunLike G R S] [RingHomClass G R S]
    (f : F) (g : G) (h : ∀ x, f x = g x) (I : Ideal R) :
    Ideal.map f I = Ideal.map g I := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, h x]
    exact Ideal.mem_map_of_mem _ hx
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ← h x]
    exact Ideal.mem_map_of_mem _ hx

private theorem respects_morphism_eq (k : Type u) [CommRing k]
    [IsNoetherianRing k] {Y : Scheme.{u}} {q q' : Y ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType q] [LocallyOfFiniteType q'] (h : q = q') (P : Y.IdealSheafData) (r : ℕ)
    (I : Y.IdealSheafData) :
    iterate_colon_ideal_sheaf k q P r I = iterate_colon_ideal_sheaf k q' P r I := by
  subst h
  rfl

theorem local_commutes_with_pullback (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (W : X.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict π W)] (x₁ : ↥X₁) (hx₁ : x₁ ∈ π ⁻¹ᵁ W)
    (a : ℕ) (P K : X.IdealSheafData) :
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W ∧
      ((iterate_colon_ideal_sheaf k p P a K).comap π).ideal V =
        (iterate_colon_ideal_sheaf k (π ≫ p) (P.comap π) a (K.comap π)).ideal V := by
  obtain ⟨⟨V, h_affine_open_4⟩, hxV, hVU⟩ :
      ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W := by
    apply AlgebraicGeometry.Scheme.exists_smaller_affine_open_contained_in_open
    exact hx₁
  refine ⟨⟨V, h_affine_open_4⟩, hxV, hVU, ?_⟩
  have : IsOpenImmersion (π ∣_ W) := inferInstance
  have : LocallyOfFiniteType (W.ι ≫ p) := inferInstance
  have : LocallyOfFiniteType ((π ∣_ W) ≫ (W.ι ≫ p)) := inferInstance
  have : LocallyOfFiniteType ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) := inferInstance
  have hq : (π ∣_ W) ≫ (W.ι ≫ p) = (π ⁻¹ᵁ W).ι ≫ (π ≫ p) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  have hP : (P.comap W.ι).comap (π ∣_ W) = (P.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have hKc : (K.comap W.ι).comap (π ∣_ W) = (K.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e1 : ((iterate_colon_ideal_sheaf k p P a K).comap π).comap (π ⁻¹ᵁ W).ι
      = ((iterate_colon_ideal_sheaf k p P a K).comap W.ι).comap (π ∣_ W) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e2 : ((iterate_colon_ideal_sheaf k p P a K).comap W.ι).comap (π ∣_ W)
      = (iterate_colon_ideal_sheaf k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W) := by
    rw [ideal_sheaf_construction_comap k p W.ι P K a]
  have eval_rename_sum_inr_eq_aeval_map : (iterate_colon_ideal_sheaf k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W)
      = iterate_colon_ideal_sheaf k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
          ((K.comap W.ι).comap (π ∣_ W)) :=
    ideal_sheaf_construction_comap k (W.ι ≫ p) (π ∣_ W) (P.comap W.ι)
      (K.comap W.ι) a
  have bounded_rational_projection_with_lifting_main_implication_chains : iterate_colon_ideal_sheaf k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
        ((K.comap W.ι).comap (π ∣_ W))
      = iterate_colon_ideal_sheaf k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) := by
    rw [hP, hKc]
    exact respects_morphism_eq k hq _ _ _
  have main_implication_chain_main_implication_chains_2 : (iterate_colon_ideal_sheaf k (π ≫ p) (P.comap π) a (K.comap π)).comap (π ⁻¹ᵁ W).ι
      = iterate_colon_ideal_sheaf k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) :=
    ideal_sheaf_construction_comap k (π ≫ p) (π ⁻¹ᵁ W).ι (P.comap π) (K.comap π) a
  have log_bound : ideal_sheaf_data_restrict ((iterate_colon_ideal_sheaf k p P a K).comap π) (π ⁻¹ᵁ W)
      = ideal_sheaf_data_restrict (iterate_colon_ideal_sheaf k (π ≫ p) (P.comap π) a (K.comap π)) (π ⁻¹ᵁ W) :=
    e1.trans (e2.trans (eval_rename_sum_inr_eq_aeval_map.trans (bounded_rational_projection_with_lifting_main_implication_chains.trans main_implication_chain_main_implication_chains_2.symm)))
  exact ideal_sheaf_data_equal_on_affine_open _ _ ⟨V, h_affine_open_4⟩ (ideal_sheaf_smooth_resolution.ideal_sheaf_localization_agree hVU log_bound)

theorem smooth_pullback_ideal_sheaf_existence (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (h_regular_embedding_2 : locally_generated_by_chart p Z (H :: E)) (h_intro_var_32 : H ≤ Z) (hπ : normalized_blowup π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition h_regular_embedding_2 hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      ((iterate_colon_ideal_sheaf k p H a K).comap π).ideal V ≤
        (ideal_sheaf_data_comap π Z ^ (c - a) *
            iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) a
              (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z K c hπ hK)).ideal V := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition h_regular_embedding_2 hπ
  obtain ⟨upper_sub, hxu_2, m, c0, S, aH, a_E_j_commute, h_z_nonneg, h_upper_sub_prop, h_upper_sub_condition, -, -, -, -⟩ :=
    h_regular_embedding_2.cons_elim_x hx₁
  obtain ⟨⟨U, h_affine_open_5⟩, hxU, h_open_prop⟩ :
      ∃ V : X.affineOpens, π.base x₁ ∈ V.1 ∧ V.1 ≤ upper_sub := by
    apply AlgebraicGeometry.Scheme.exists_smaller_affine_open_contained_in_open
    exact hxu_2
  let c1 : tale_chart_data p U m := c0.mk_chart_data h_open_prop
  have jac_det_field : ideal_sheaf_data_restrict Z U = c1.pullback_ideal S :=
    section_restriction_compat h_open_prop c0 Z S h_z_nonneg
  have h_mem_preimage_3 : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hsS, h_lifted_chart⟩ := chosen_lifted_charts_cover π c1 S hπ jac_det_field x₁ h_mem_preimage_3
  let e_base_sequence : lifted_chart_data π c1 S s := choose_lifted_chart π c1 S hπ jac_det_field s hsS
  have x_in_domain_2 : x₁ ∈ e_base_sequence.domain := h_lifted_chart
  obtain ⟨kernel_vanishes_on_range_complement, affine_open_exists, affine_open_point, remaining_result⟩ := e_base_sequence.exists_affine_open_containing_point_ideal_sheaf_smooth_resolution_5 x₁ x_in_domain_2
  let B : lifted_chart_data π c1 S s := e_base_sequence.convex_combination_toward_point kernel_vanishes_on_range_complement affine_open_exists
  have hdom : B.domain = kernel_vanishes_on_range_complement := lifted_chart_data.restrict_domain_domain_eq e_base_sequence kernel_vanishes_on_range_complement affine_open_exists
  have h_is_affine_open : IsAffineOpen B.domain := by rw [hdom]; exact affine_open_point
  have x_in_domain : x₁ ∈ B.domain := by rw [hdom]; exact remaining_result
  have h_bound_64 : ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) B.domain = B.invert_coordinate.pullback_ideal {s} :=
    B.comap_domain_singleton Z hsS jac_det_field
  have h_ideal_sheaf_comap_5 : (ideal_sheaf_data_comap π Z).ideal ⟨B.domain, h_is_affine_open⟩
      = Ideal.span {B.invert_coordinate.coeff_in_W_of_sum_mem s} := by
    have h := tale_chart_data.ideal_sheaf_data_span B.invert_coordinate h_is_affine_open (ideal_sheaf_data_comap π Z) {s} h_bound_64
    simpa using h
  refine ⟨⟨B.domain, h_is_affine_open⟩, x_in_domain, ?_⟩
  have pointwise_bound_implies_product_bound : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) B.domain = ⊤ →
      ((iterate_colon_ideal_sheaf k p H a K).comap π).ideal ⟨B.domain, h_is_affine_open⟩ ≤
        (ideal_sheaf_data_comap π Z ^ (c - a) *
            iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) a
              (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z K c hπ hK)).ideal ⟨B.domain, h_is_affine_open⟩ := by
    intro hST
    have h_galois_element : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) B.domain
        = ideal_sheaf_data_restrict (⊤ : X₁.IdealSheafData) B.domain := by
      rw [hST, top_ideal_sheaf_on_opens]
    have h_ideal_eq_top : (ideal_sheaf_data_ker_of_morphism π Z H).ideal ⟨B.domain, h_is_affine_open⟩ = ⊤ :=
      (ideal_sheaf_data_equal_on_affine_open _ _ ⟨B.domain, h_is_affine_open⟩ h_galois_element).trans (top_ideal_sheaf_on_affine _)
    have h1 : (iterate_colon_ideal_sheaf k p H a K).ideal ⟨U, h_affine_open_5⟩ ≤
        (iterated_integral_closure k p a K).ideal ⟨U, h_affine_open_5⟩ :=
      ideal_le_on_affine_open (iterated_colon_bounded_by_integral_closure k p H a K) _
    have h2 : ((iterate_colon_ideal_sheaf k p H a K).comap π).ideal ⟨B.domain, h_is_affine_open⟩ ≤
        ((iterated_integral_closure k p a K).comap π).ideal ⟨B.domain, h_is_affine_open⟩ := by
      rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (iterate_colon_ideal_sheaf k p H a K) π
          ⟨U, h_affine_open_5⟩ ⟨B.domain, h_is_affine_open⟩ B.domain_le_preimage,
        Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (iterated_integral_closure k p a K) π
          ⟨U, h_affine_open_5⟩ ⟨B.domain, h_is_affine_open⟩ B.domain_le_preimage]
      exact Ideal.map_mono h1
    have h3 := smooth_composition_under_vanishing_conditions k p π Z (H :: E) h_regular_embedding_2 hπ
      K c hK a ha
    refine le_trans h2 (le_trans (ideal_le_on_affine_open h3 ⟨B.domain, h_is_affine_open⟩) (le_of_eq ?_))
    rw [ideal_sheaf_mul_on_affine, ideal_sheaf_mul_on_affine, iterate_colon_ideal_apply, iterated_integral_closure_ideal_apply,
      h_ideal_eq_top, top_ideal_simplifies]
  cases hom_component_ne_zero : aH with
  | none =>
      have h_sub_map_le_sub : ideal_sheaf_data_restrict H U = ⊤ := section_top_restriction_top H h_open_prop (h_upper_sub_prop hom_component_ne_zero)
      exact pointwise_bound_implies_product_bound (B.ideal_sheaf_map_domain_top_hypothesis Z H h_sub_map_le_sub)
  | some t =>
      have h_sub_map_le_sub : ideal_sheaf_data_restrict H U = c1.pullback_ideal {t} :=
        section_restriction_compat h_open_prop c0 H {t} (h_upper_sub_condition t hom_component_ne_zero)
      by_cases height_one_spectrum_of_maximal : t = s
      · subst height_one_spectrum_of_maximal
        exact pointwise_bound_implies_product_bound (B.ideal_sheaf_map_domain_eq_top Z H hsS jac_det_field h_sub_map_le_sub)
      · have htS : t ∈ S :=
          singleton_index_in_support_finset h_affine_open_5 c1 Z H S t h_intro_var_32 h_sub_map_le_sub jac_det_field (π.base x₁) hxU hx₁
        have h_restrict_eq_4 : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) B.domain = B.invert_coordinate.pullback_ideal {t} :=
          B.blowup_ideal_sheaf_compat Z H hsS jac_det_field t htS height_one_spectrum_of_maximal h_sub_map_le_sub
        have ideal_sheaf_pushforward_2 : H.ideal ⟨U, h_affine_open_5⟩ = Ideal.span {c1.coeff_in_W_of_sum_mem t} := by
          have h := tale_chart_data.ideal_sheaf_data_span c1 h_affine_open_5 H {t} h_sub_map_le_sub
          simpa using h
        have ideal_sheaf_kernel : (ideal_sheaf_data_ker_of_morphism π Z H).ideal ⟨B.domain, h_is_affine_open⟩
            = Ideal.span {B.invert_coordinate.coeff_in_W_of_sum_mem t} := by
          have h := tale_chart_data.ideal_sheaf_data_span B.invert_coordinate h_is_affine_open (ideal_sheaf_data_ker_of_morphism π Z H) {t} h_restrict_eq_4
          simpa using h
        let algebraicity_via_dual_derivations : Algebra k Γ(X, U) := structure_morphism_algebra k p U
        let alg_dependence : Algebra k Γ(X₁, B.domain) := structure_morphism_algebra k (π ≫ p) B.domain
        have hcomm : ∀ r : k,
            (π.appLE U B.domain B.domain_le_preimage).hom (structure_morphism_ring_hom k p U r)
              = structure_morphism_ring_hom k (π ≫ p) B.domain r :=
          appLE_element_wise_compatibility k p π U B.domain B.domain_le_preimage
        let φ : Γ(X, U) →ₐ[k] Γ(X₁, B.domain) :=
          { toRingHom := (π.appLE U B.domain B.domain_le_preimage).hom
            commutes' := hcomm }
        have hφ : ∀ x, φ x = (π.appLE U B.domain B.domain_le_preimage).hom x := fun _ => rfl
        have h_ideal_3 : ∀ I : Ideal Γ(X, U),
            Ideal.map φ I = Ideal.map (π.appLE U B.domain B.domain_le_preimage).hom I :=
          fun I => ideal_map_congr_of_eq φ (π.appLE U B.domain B.domain_le_preimage).hom hφ I
        have h_forall_index_3 : ∀ i : ULift.{u} (Fin m),
            @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i
              = c1.coeff_in_W_of_sum_mem i.down :=
          fun i => tale_chart_data.chart_aeval_eq c1 i.down
        have forall_index_3 : ∀ i : ULift.{u} (Fin m),
            @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.invert_coordinate.algebra i
              = B.invert_coordinate.coeff_in_W_of_sum_mem i.down :=
          fun i => tale_chart_data.chart_aeval_eq B.invert_coordinate i.down
        have tensor_lsmul_equiv : @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
            (ULift.up t) = c1.coeff_in_W_of_sum_mem t := tale_chart_data.chart_aeval_eq c1 t
        have h_tensor_equiv : @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.invert_coordinate.algebra (ULift.up t) = B.invert_coordinate.coeff_in_W_of_sum_mem t :=
          tale_chart_data.chart_aeval_eq B.invert_coordinate t
        have h_tensor_equiv_2 : @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.invert_coordinate.algebra (ULift.up s) = B.invert_coordinate.coeff_in_W_of_sum_mem s :=
          tale_chart_data.chart_aeval_eq B.invert_coordinate s
        have opaque_X_property_from_group_data : ∀ i ∈ lift_finset_to_ulift m S, i ≠ (ULift.up s : ULift.{u} (Fin m)) →
            φ (@integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              (@integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.invert_coordinate.algebra i) *
                (@integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.invert_coordinate.algebra (ULift.up s)) := by
          intro i hi kernel_nonzero
          rw [h_forall_index_3 i, forall_index_3 i, forall_index_3 (ULift.up s), hφ]
          exact B.eval_pi_map_in_S_not_s i.down (down_mem_of_mem_lift_finset hi)
            (fun h => kernel_nonzero (congrArg ULift.up h))
        have homogeneous_component_id : φ (@integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
              (ULift.up s))
            = @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.invert_coordinate.algebra
              (ULift.up s) := by
          rw [h_forall_index_3 (ULift.up s), forall_index_3 (ULift.up s), hφ]
          exact B.eval_pi_map_at_s
        have hout : ∀ i ∉ lift_finset_to_ulift m S,
            φ (@integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.invert_coordinate.algebra i := by
          intro i hi
          rw [h_forall_index_3 i, forall_index_3 i, hφ]
          exact B.eval_pi_map_not_in_S i.down (fun h => hi (mem_lift_finset_up_of_mem h))
        have hnzd : (@integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.invert_coordinate.algebra (ULift.up s)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
          rw [h_tensor_equiv_2]
          exact covering_nonzero_divisors h_is_affine_open B.invert_coordinate s
        have left_kernel_of_one_minus_eps : Ideal.map φ (K.ideal ⟨U, h_affine_open_5⟩) ≤
            Ideal.span {(@integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.invert_coordinate.algebra (ULift.up s)) ^ c} *
              (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z K c hπ hK).ideal ⟨B.domain, h_is_affine_open⟩ := by
          rw [h_tensor_equiv_2, h_ideal_3]
          refine le_of_eq ?_
          rw [← Ideal.span_singleton_pow, ← h_ideal_sheaf_comap_5, ← ideal_sheaf_pow_on_affine, ← ideal_sheaf_mul_on_affine,
            integral_closure_mul_eq_comap π Z K c hπ hK]
          exact (Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict K π ⟨U, h_affine_open_5⟩
            ⟨B.domain, h_is_affine_open⟩ B.domain_le_preimage).symm
        have key := @integral_closure_kahler_differential.colon_ideal_map_bound_iterated k _ (ULift.{u} (Fin m))
          (Classical.decEq (ULift.{u} (Fin m)))
          Γ(X, U) _ (structure_morphism_algebra k p U) c1.algebra c1.chart_scalar_tower
          (c1.chart_algebra_formally_etale h_affine_open_5)
          Γ(X₁, B.domain) _ (structure_morphism_algebra k (π ≫ p) B.domain) B.invert_coordinate.algebra
          B.invert_coordinate.chart_scalar_tower (B.invert_coordinate.chart_algebra_formally_etale h_is_affine_open)
          φ (lift_finset_to_ulift m S) (ULift.up s) _
          opaque_X_property_from_group_data homogeneous_component_id hout (mem_lift_finset_up_of_mem hsS) hnzd (ULift.up t) (mem_lift_finset_up_of_mem htS)
          (fun h => height_one_spectrum_of_maximal (congrArg ULift.down h))
          (K.ideal ⟨U, h_affine_open_5⟩) ((integral_closure_ideal_ideal_sheaf_smooth_resolution π Z K c hπ hK).ideal ⟨B.domain, h_is_affine_open⟩)
          c left_kernel_of_one_minus_eps a ha
        rw [tensor_lsmul_equiv, h_tensor_equiv_2, h_tensor_equiv, h_ideal_3] at key
        rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (iterate_colon_ideal_sheaf k p H a K) π
            ⟨U, h_affine_open_5⟩ ⟨B.domain, h_is_affine_open⟩ B.domain_le_preimage,
          iterate_colon_ideal_apply, ideal_sheaf_pushforward_2, ideal_sheaf_mul_on_affine, ideal_sheaf_pow_on_affine, h_ideal_sheaf_comap_5,
          iterate_colon_ideal_apply, ideal_sheaf_kernel, Ideal.span_singleton_pow]
        exact key

theorem smooth_pullback_ideal_sheaf_existence_2 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (h_regular_embedding_2 : locally_generated_by_chart p Z (H :: E)) (h_intro_var_32 : H ≤ Z) (hπ : normalized_blowup π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition h_regular_embedding_2 hπ
    (iterate_colon_ideal_sheaf k p H a K).comap π ≤
      ideal_sheaf_data_comap π Z ^ (c - a) *
        iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) a
          (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z K c hπ hK) := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition h_regular_embedding_2 hπ
  refine ideal_sheaf_le_local ?_
  intro y
  by_cases hy : π.base y ∈ Z.support
  · exact smooth_pullback_ideal_sheaf_existence k p π Z H E h_regular_embedding_2 h_intro_var_32 hπ K c hK a ha
      y hy
  · have : IsIso (π ∣_ Z.support.compl) :=
      restriction_is_iso_off_support hπ Z.support.compl (fun x hx => hx)
    have hy_witness : y ∈ π ⁻¹ᵁ Z.support.compl := hy
    obtain ⟨V, hyV, hVW, heq⟩ :=
      local_commutes_with_pullback k p π Z.support.compl y hy_witness a H K
    have restrict_comap_x : ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) V.1
        = ideal_sheaf_data_restrict (⊤ : X₁.IdealSheafData) V.1 := by
      rw [modified_sheaf_is_top_off_support π Z V.1 hVW, top_ideal_sheaf_on_opens]
    have h_proper_analytic_6 : (ideal_sheaf_data_comap π Z).ideal V = ⊤ :=
      (ideal_sheaf_data_equal_on_affine_open _ _ V restrict_comap_x).trans (top_ideal_sheaf_on_affine _)
    have h_ideal_eq_4 : (ideal_sheaf_data_ker_of_morphism π Z H).ideal V = (H.comap π).ideal V :=
      ideal_sheaf_data_equal_on_affine_open _ _ V
        (comap_eq_on_compl_support π Z H V.1 hVW)
    have h_ideal_eq_3 : (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z K c hπ hK).ideal V = (K.comap π).ideal V := by
      have h := congrArg (fun A : X₁.IdealSheafData => A.ideal V)
        (integral_closure_mul_eq_comap π Z K c hπ hK)
      simp only [ideal_sheaf_mul_on_affine, ideal_sheaf_pow_on_affine, h_proper_analytic_6] at h
      rw [← Ideal.one_eq_top, one_pow, one_mul] at h
      exact h
    have h_aux_6 : (ideal_sheaf_data_comap π Z ^ (c - a) *
          iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) a
            (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z K c hπ hK)).ideal V
        = (iterate_colon_ideal_sheaf k (π ≫ p) (H.comap π) a (K.comap π)).ideal V := by
      rw [ideal_sheaf_mul_on_affine, ideal_sheaf_pow_on_affine, h_proper_analytic_6, ← Ideal.one_eq_top, one_pow, one_mul,
        iterate_colon_ideal_apply, iterate_colon_ideal_apply, h_ideal_eq_4, h_ideal_eq_3]
    exact ⟨V, hyV, le_of_eq (heq.trans h_aux_6.symm)⟩

theorem smooth_pullback_ideal_sheaf_bound (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (h_regular_embedding_2 : locally_generated_by_chart p Z (H :: E)) (h_intro_var_32 : H ≤ Z) (hπ : normalized_blowup π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (h_intro_21 : iterate_colon_ideal_sheaf k p H a K ≤ Z ^ (c - a)) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition h_regular_embedding_2 hπ
    integral_closure_ideal_ideal_sheaf_smooth_resolution π Z (iterate_colon_ideal_sheaf k p H a K) (c - a) hπ h_intro_21 ≤
      iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) a
        (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z K c hπ hK) := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition h_regular_embedding_2 hπ
  have e_le_c : locally_principal_ideal (ideal_sheaf_data_comap π Z) := hπ.1
  refine (e_le_c.pow (c - a)).ideal_sheaf_mul_cancellation_le ?_
  rw [integral_closure_mul_eq_comap π Z (iterate_colon_ideal_sheaf k p H a K) (c - a) hπ h_intro_21]
  exact smooth_pullback_ideal_sheaf_existence_2 k p π Z H E h_regular_embedding_2 h_intro_var_32 hπ K c hK
    a ha

end ideal_sheaf_smooth_resolution
