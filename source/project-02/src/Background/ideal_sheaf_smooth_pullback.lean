import Mathlib
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.lifted_chart_cover
import Background.scheme_presheaf_morphism
import Background.smooth_composition_preserved
import Background.chart_restrict_ideal
import Background.variable_ideal_rees_algebra
import Background.sheaf_domain_restriction
import Background.ideal_sheaf_subscheme
import Background.ideal_sheaf_comap_support_3
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_scheme_properties
import Background.enlarged_ideal_distributivity
import Background.differential_ideal_closure
import Background.scheme_structure_morphism
import Background.derivation_ideal_closure
import Background.colon_ideal_sheaf
import Background.ideal_sheaf_jacobian_2
import Background.ideal_sheaf_pullback
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

private theorem ideal_top_is_top {Y : Scheme.{u}} (U : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal U = ⊤ := by
  simp [Scheme.IdealSheafData.ideal_top]

private theorem ideal_sheaf_power_on_affine_open {Y : Scheme.{u}} (A : Y.IdealSheafData)
    (U : Y.affineOpens) : ∀ j : ℕ, (A ^ j).ideal U = A.ideal U ^ j :=
  fun j => congrFun (Scheme.IdealSheafData.ideal_pow A j) U

private theorem top_ideal_sheaf_on_opens {Y : Scheme.{u}} (U : Y.Opens) :
    ideal_sheaf_data_restrict (⊤ : Y.IdealSheafData) U = ⊤ := by
  simp [ideal_sheaf_data_restrict_eq_comap]

private theorem ideal_sheaf_top_on_affine_open {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : ideal_sheaf_data_restrict D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have h2 : ideal_sheaf_data_restrict D V = ideal_sheaf_data_restrict (⊤ : Y.IdealSheafData) V := by
    rw [top_ideal_sheaf_on_opens]
    exact h
  rw [ideal_sheaf_data_equal_on_affine_open D ⊤ ⟨V, hV⟩ h2, ideal_top_is_top]

theorem smooth_pullback_ideal_approximation_pointwise
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_regular_embedding_2 : locally_generated_by_chart p Z (H :: E)) (h_intro_var_35 : H ≤ Z) (hπ : normalized_blowup π Z)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      ideal_sheaf_data_comap π Z ^ (m - l) * L l = (iterated_integral_closure k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition h_regular_embedding_2 hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (iterated_integral_closure k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (n - l) (L l)).ideal V := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition h_regular_embedding_2 hπ
  show ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (iterated_integral_closure k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (n - l) (L l)).ideal V
  obtain ⟨U, hxU, mm, c, S, aH, a, hZU, h_disjoint_2, neighborhood_condition, -, -, -, -⟩ :=
    h_regular_embedding_2.cons_elim_x hx₁
  obtain ⟨U', h_etale_chart, h_x_in_u, h_matrix_product_one, is_affine_u_prime, -⟩ := smooth_point_has_local_etale_chart_in_given_open p (π.base x₁) U hxU
  obtain ⟨param_bound_2, h_restrict_pullback, ideal_sheaf_restrict_eq⟩ : ∃ param_bound_2 : tale_chart_data p U' mm, ideal_sheaf_data_restrict Z U' = param_bound_2.pullback_ideal S ∧
      (ideal_sheaf_data_restrict H U' = ⊤ ∨ ∃ t : Fin mm, ideal_sheaf_data_restrict H U' = param_bound_2.pullback_ideal {t}) := by
    refine ⟨c.restrict_embedding_to_smaller_subalgebra h_matrix_product_one, section_restriction_compat h_matrix_product_one c Z S hZU, ?_⟩
    cases hom_component_ne_zero : aH with
    | none => exact Or.inl (ideal_sheaf_smooth_resolution.section_top_restriction_top H h_matrix_product_one (h_disjoint_2 hom_component_ne_zero))
    | some t =>
        exact Or.inr ⟨t, section_restriction_compat h_matrix_product_one c H {t} (neighborhood_condition t hom_component_ne_zero)⟩
  have h_mem_preimage_2 : x₁ ∈ π ⁻¹ᵁ U' := h_x_in_u
  obtain ⟨s, hs, h_lifted_charts⟩ := chosen_lifted_charts_cover π param_bound_2 S hπ h_restrict_pullback x₁ h_mem_preimage_2
  obtain ⟨B, h_is_affine_open, x_in_domain⟩ : ∃ B : lifted_chart_data π param_bound_2 S s, IsAffineOpen B.domain ∧ x₁ ∈ B.domain := by
    obtain ⟨V, h_approx_bound_11, h_affine_open_4, hxV⟩ :=
      (choose_lifted_chart π param_bound_2 S hπ h_restrict_pullback s hs).exists_affine_open_containing_point_ideal_sheaf_smooth_resolution_5 x₁ h_lifted_charts
    refine ⟨(choose_lifted_chart π param_bound_2 S hπ h_restrict_pullback s hs).scaled_star_projection V h_approx_bound_11, ?_, ?_⟩
    · rw [lifted_chart_data.restrict_domain_domain_eq]
      exact h_affine_open_4
    · rw [lifted_chart_data.restrict_domain_domain_eq]
      exact hxV
  have p_j_eq_two_false : (ideal_sheaf_data_ker_of_morphism π Z H).ideal ⟨B.domain, h_is_affine_open⟩ = ⊤ ∨
      ∃ t : Fin mm, (ideal_sheaf_data_ker_of_morphism π Z H).ideal ⟨B.domain, h_is_affine_open⟩
          = Ideal.span {B.local_deriv_bound.mv_polynomial_var_image t} ∧ t ≠ s ∧ t ∈ S := by
    rcases ideal_sheaf_restrict_eq with h_cases | ⟨t, h_def_eq⟩
    · exact Or.inl (ideal_sheaf_top_on_affine_open _ h_is_affine_open
        (B.ideal_sheaf_map_domain_top_hypothesis Z H h_cases))
    · by_cases height_one_spectrum_of_maximal : t = s
      · subst height_one_spectrum_of_maximal
        exact Or.inl (ideal_sheaf_top_on_affine_open _ h_is_affine_open
          (B.ideal_sheaf_map_domain_eq_top Z H hs h_restrict_pullback h_def_eq))
      · have htS : t ∈ S :=
          singleton_index_in_support_finset is_affine_u_prime param_bound_2 Z H S t h_intro_var_35 h_def_eq h_restrict_pullback
            (π.base x₁) h_x_in_u hx₁
        refine Or.inr ⟨t, ?_, height_one_spectrum_of_maximal, htS⟩
        rw [B.local_deriv_bound.ideal_sheaf_data_span h_is_affine_open _ {t}
          (B.blowup_ideal_sheaf_compat Z H hs h_restrict_pullback t htS height_one_spectrum_of_maximal h_def_eq)]
        simp
  rcases p_j_eq_two_false with hP | ⟨t, hP, height_one_spectrum_of_maximal, htS⟩
  · refine ⟨⟨B.domain, h_is_affine_open⟩, x_in_domain, ?_⟩
    refine le_trans ?_ (Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (n - l) (L l)) 0
      (Nat.zero_le n)) _)
    rw [iterated_integral_closure_ideal_apply, iterate_colon_ideal_apply, hP,
      top_ideal_simplifies, Nat.sub_zero]
  · refine ⟨⟨B.domain, h_is_affine_open⟩, x_in_domain, ?_⟩
    let h_local_ring : Algebra k Γ(X, U') := structure_morphism_algebra k p U'
    let alg_inst_8 : Algebra k Γ(X₁, B.domain) := structure_morphism_algebra k (π ≫ p) B.domain
    let alg_inst_5 : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') := param_bound_2.algebra
    let alg_instance_6 : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.local_deriv_bound.algebra
    have scalar_tower_inst : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      param_bound_2.chart_scalar_tower
    have h_scalar_tower_17 : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.local_deriv_bound.chart_scalar_tower
    have h_formally_etale_6 : Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      param_bound_2.chart_algebra_formally_etale is_affine_u_prime
    have formally_etale :
        Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.local_deriv_bound.chart_algebra_formally_etale h_is_affine_open
    let h_decidable_eq_6 : DecidableEq (ULift.{u, 0} (Fin mm)) := Classical.decEq _
    have h_forall_index_3 : ∀ j : Fin mm,
        integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u, 0} (Fin mm)) Γ(X, U') ⟨j⟩ = param_bound_2.mv_polynomial_var_image j :=
      fun j => param_bound_2.chart_aeval_eq j
    have h_indexed : ∀ j : Fin mm,
        integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨j⟩ = B.local_deriv_bound.mv_polynomial_var_image j :=
      fun j => B.local_deriv_bound.chart_aeval_eq j
    have b_le_g_sub_u : B.domain ≤ π ⁻¹ᵁ U' := B.domain_le_preimage
    let φ : Γ(X, U') →ₐ[k] Γ(X₁, B.domain) :=
      { ((π.appLE U' B.domain b_le_g_sub_u).hom) with
        commutes' := fun x => appLE_element_wise_compatibility k p π U' B.domain b_le_g_sub_u x }
    obtain ⟨T, h_algebra_map_in_e⟩ : ∃ T : Finset (ULift.{u, 0} (Fin mm)),
        ∀ i : ULift.{u, 0} (Fin mm), i ∈ T ↔ i.down ∈ S := by
      refine ⟨S.map ⟨ULift.up, fun x y hxy => by simpa using hxy⟩, fun i => ?_⟩
      constructor
      · intro hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 hi
        rw [← hji]
        exact hj
      · intro hi
        exact Finset.mem_map.2 ⟨i.down, hi, rfl⟩
    have h_mul_le_19 : (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (h_algebra_map_in_e ⟨s⟩).2 hs
    have h_mem_t_3 : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (h_algebra_map_in_e ⟨t⟩).2 htS
    have h_total_degree : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ≠ ⟨s⟩ := fun hh => height_one_spectrum_of_maximal (congrArg ULift.down hh)
    have opaque_X_property_from_group_data : ∀ i ∈ T, i ≠ (⟨s⟩ : ULift.{u, 0} (Fin mm)) →
        φ (integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i *
            integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rintro ⟨i⟩ h_mem_subring h_index_bound
      rw [h_forall_index_3, h_indexed, h_indexed]
      exact B.eval_pi_map_in_S_not_s i ((h_algebra_map_in_e ⟨i⟩).1 h_mem_subring) (fun hh => h_index_bound (congrArg ULift.up hh))
    have eval2_homogeneous_scaling_compatible_embedding_lifting : φ (integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u, 0} (Fin mm)) Γ(X, U')
          (⟨s⟩ : ULift.{u, 0} (Fin mm))) =
        integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rw [h_forall_index_3, h_indexed]
      exact B.eval_pi_map_at_s
    have hout : ∀ i ∉ T,
        φ (integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i := by
      rintro ⟨i⟩ h_mem_subring
      rw [h_forall_index_3, h_indexed]
      exact B.eval_pi_map_not_in_S i (fun hh => h_mem_subring ((h_algebra_map_in_e ⟨i⟩).2 hh))
    have hnzd : integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
        (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
      rw [h_indexed]
      exact covering_nonzero_divisors h_is_affine_open B.local_deriv_bound s
    have hE : (ideal_sheaf_data_comap π Z).ideal ⟨B.domain, h_is_affine_open⟩
        = Ideal.span {B.local_deriv_bound.mv_polynomial_var_image s} := by
      rw [B.local_deriv_bound.ideal_sheaf_data_span h_is_affine_open _ {s} (B.comap_domain_singleton Z hs h_restrict_pullback)]
      simp
    have hL' : ∀ i ≤ m,
        Ideal.span {integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨s⟩ : ULift.{u, 0} (Fin mm)) ^ (m - i)} * (L i).ideal ⟨B.domain, h_is_affine_open⟩ =
          Ideal.map φ (jacobic_iterate k i (A.ideal ⟨U', is_affine_u_prime⟩)) := by
      intro i hi
      have hmul : (ideal_sheaf_data_comap π Z ^ (m - i) * L i).ideal ⟨B.domain, h_is_affine_open⟩ =
          (ideal_sheaf_data_comap π Z ^ (m - i)).ideal ⟨B.domain, h_is_affine_open⟩ *
            (L i).ideal ⟨B.domain, h_is_affine_open⟩ := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [h_indexed, ← Ideal.span_singleton_pow, ← hE, ← ideal_sheaf_power_on_affine_open, ← hmul,
        hL i hi,
        Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict _ π ⟨U', is_affine_u_prime⟩ ⟨B.domain, h_is_affine_open⟩ b_le_g_sub_u,
        iterated_integral_closure_ideal_apply]
      rfl
    have key : jacobic_iterate k n ((L 0).ideal ⟨B.domain, h_is_affine_open⟩) ≤
        ⨆ i, ⨆ _ : i ≤ n, colon_iterate k
          (Ideal.span {integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨t⟩ : ULift.{u, 0} (Fin mm))}) (n - i) ((L i).ideal ⟨B.domain, h_is_affine_open⟩) :=
      integral_closure_kahler_differential.le_sup_filtration_integral_closure_kahler_differential_3
        k (ULift.{u, 0} (Fin mm)) Γ(X, U') Γ(X₁, B.domain) φ T ⟨s⟩ ⟨t⟩
        h_mul_le_19 opaque_X_property_from_group_data eval2_homogeneous_scaling_compatible_embedding_lifting hout hnzd h_mem_t_3 h_total_degree (A.ideal ⟨U', is_affine_u_prime⟩)
        (fun i => (L i).ideal ⟨B.domain, h_is_affine_open⟩) m hL' n hn
    rw [h_indexed] at key
    rw [iterated_integral_closure_ideal_apply]
    refine le_trans key ?_
    refine iSup_le fun i => ?_
    refine iSup_le fun hi => ?_
    have hasFDeriv_re_of_hasDerivAt : colon_iterate k (Ideal.span {B.local_deriv_bound.mv_polynomial_var_image t}) (n - i)
          ((L i).ideal ⟨B.domain, h_is_affine_open⟩) =
        (iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (n - i) (L i)).ideal
          ⟨B.domain, h_is_affine_open⟩ := by
      rw [iterate_colon_ideal_apply, hP]
    rw [hasFDeriv_re_of_hasDerivAt]
    exact Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (n - l) (L l)) i hi) _

theorem smooth_pullback_ideal_approximation_global
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_regular_embedding_2 : locally_generated_by_chart p Z (H :: E)) (h_intro_var_35 : H ≤ Z) (hπ : normalized_blowup π Z)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      ideal_sheaf_data_comap π Z ^ (m - l) * L l = (iterated_integral_closure k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition h_regular_embedding_2 hπ
    iterated_integral_closure k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (n - l) (L l) := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition h_regular_embedding_2 hπ
  show iterated_integral_closure k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (n - l) (L l)
  have main : ∀ y : ↥X₁, ∃ V : X₁.affineOpens, y ∈ V.1 ∧
      (iterated_integral_closure k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (n - l) (L l)).ideal V := by
    intro y
    by_cases hy : π.base y ∈ Z.support
    · exact smooth_pullback_ideal_approximation_pointwise
        k p π Z H E h_regular_embedding_2 h_intro_var_35 hπ A m L hL n hn y hy
    · have hy_witness : y ∈ π ⁻¹ᵁ (Z.support.compl) := hy
      have : IsIso (π ∣_ (Z.support.compl)) :=
        restriction_is_iso_off_support hπ (Z.support.compl) (fun x hx => hx)
      obtain ⟨V, hyV, hVW, heq⟩ :=
        order_of_vanishing_commutes_with_pullback k p π (Z.support.compl) y hy_witness n A
      refine ⟨V, hyV, ?_⟩
      have h_proper_analytic_6 : (ideal_sheaf_data_comap π Z).ideal V = ⊤ :=
        ideal_sheaf_top_on_affine_open _ V.2
          (modified_sheaf_is_top_off_support π Z (V : X₁.Opens) hVW)
      have h_lv_zero : ∀ l, l ≤ m →
          (L l).ideal V = ((iterated_integral_closure k p l A).comap π).ideal V := by
        intro l hl
        have hx : (ideal_sheaf_data_comap π Z ^ (m - l) * L l).ideal V
            = ((iterated_integral_closure k p l A).comap π).ideal V := by rw [hL l hl]
        have hmul : (ideal_sheaf_data_comap π Z ^ (m - l) * L l).ideal V
            = (ideal_sheaf_data_comap π Z ^ (m - l)).ideal V * (L l).ideal V := by
          simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
        rw [hmul, ideal_sheaf_power_on_affine_open, h_proper_analytic_6, Ideal.top_pow, Ideal.top_mul] at hx
        exact hx
      have h0 : (L 0).ideal V = (A.comap π).ideal V := by
        have h_val_bound_17 := h_lv_zero 0 (Nat.zero_le m)
        rwa [iterated_integral_closure_zero] at h_val_bound_17
      have reduce_polynomial_identity_to_S : (iterated_integral_closure k (π ≫ p) n (L 0)).ideal V = (L n).ideal V := by
        rw [iterated_integral_closure_ideal_apply, h0,
          ← iterated_integral_closure_ideal_apply k (π ≫ p) n (A.comap π) V, ← heq, ← h_lv_zero n hn]
      rw [reduce_polynomial_identity_to_S]
      have hmono := Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
        iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (n - l) (L l)) n
        (le_refl n)) V
      rwa [Nat.sub_self, iterate_colon_zero] at hmono
  exact ideal_sheaf_le_local main

end ideal_sheaf_smooth_resolution
