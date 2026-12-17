module
public import Proofs.solution_fiber_decomposition
public import Proofs.coordinate_derivation_identities
public import Proofs.schwarz_lemma_construction
public import Proofs.valuation_extension_preservation
public import Proofs.kaehler_differential_rank
public import Proofs.kahler_zero_locus_infinite
public import Proofs.derivation_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.conditional_derivative_property
open MvPolynomial Module nondegeneracy_and_valuation_extension
variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

theorem infinite_additive_subgroup_polynomial_condition [CharZero k] (main_bound_applied : tensor_product_transcendence_degree) (hρ : aeval_scaling_coefficients ρ)
    {ω : gluing_data_structure_derivation_height_main ρ} (G : ω.group_structure_data) (hω : ω.derivation_vanishing_property_good_points_derivations) [Algebra k F] {σ : ι' → MvPolynomial (Fin (r + 1)) F}
    (hσ : aeval_scaling_coefficients σ) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {z : Fin (r + 1) → F} {P : G.pointed_stalk_hom E} (hP : P.compatibility_condition_extension_data_boundedness fun l => algebraMap F E (z l))
    (hs : (flatness_restrict (eqns_step_construction (poly_index_type σ) ω) (tree_eval k σ)).schneider_transcendence_height fun j => algebraMap F E (evaluate_point z (nonunit_coeff_extract σ) j)) :
    ∃ H : AddSubgroup (G.pointed_stalk_hom E), Infinite H ∧ ∀ b ∈ H, (P + b).is_pull_family σ := by
  classical
  obtain ⟨o', K, _, _, ξ, h_lambda_nonneg_2, hz_ne_zero, h_adjoint, hadj, sigma_left_inverse, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  haveI : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨o, κ⟩, rfl⟩ : ∃ p, o' = stab_sup_pi (poly_index_type σ) r p := ⟨_, ((stab_sup_pi (poly_index_type σ) r).apply_symm_apply o').symm⟩
  obtain ⟨hnone, h_nonvanishing_2⟩ := empty_fiber_implies_none_and_empty (S := poly_index_type σ) h_lambda_nonneg_2
  simp only [Equiv.symm_apply_apply] at hnone h_nonvanishing_2
  subst hnone
  have xi_comp_inl_eq : ∀ i, aeval ξ (eqns (S := poly_index_type σ) ρ i) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using sigma_left_inverse (Sum.inl i)
  have aeval_periodic_zero : ∀ i, aeval ξ (tree_eval k σ (o, i)) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using sigma_left_inverse (Sum.inr (o, i))
  set ω' := flatness_restrict (eqns_step_construction (poly_index_type σ) ω) (tree_eval k σ) with h_omega_ge_half
  have opaque_X_property_from_group_data : ω'.base_point_condition (stab_sup_pi (poly_index_type σ) r (o, none)) ξ :=
    ⟨h_lambda_nonneg_2, h_adjoint, fun i => by simpa [aeval_map_algebraMap] using sigma_left_inverse i⟩
  obtain ⟨m, e, he⟩ := kaehler_differential_rank_condition_nondegeneracy_and_valuation_extension (extend_preserves_nondegeneracy_and_valuation_extension_3 _ (preserve_under_construction_valuation_decomposition_conditions_2 hω)) opaque_X_property_from_group_data hadj hpos hrank
  have height_bound_bilinear : ∀ s : poly_index_type σ, ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 0))) ∈ (algebraMap E K).fieldRange := by
    intro s
    obtain ⟨h0, h1, h2⟩ := coordinate_identities_for_index xi_comp_inl_eq o s
    simp only [h_adjoint, one_pow] at h0 h1 h2
    set cs := ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 0)))
    have hw0 : ∀ D : Derivation E K K, ω'.gen_element_of_index_schanuel_main_existence (sum_equiv_fin (poly_index_type σ) ω.g (.inr (s, 0))) (stab_sup_pi (poly_index_type σ) r (o, none)) ξ D =
        ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 1))) * D cs := fun D => derivation_action_on_basis_element ω s 0 o h_adjoint (D.restrictScalars k)
    have hw1 : ∀ D : Derivation E K K, ω'.gen_element_of_index_schanuel_main_existence (sum_equiv_fin (poly_index_type σ) ω.g (.inr (s, 1))) (stab_sup_pi (poly_index_type σ) r (o, none)) ξ D =
        -(ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 3))) * cs) * (ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 1))) * D cs) := by
      intro D
      refine (derivation_action_on_basis_element ω s 1 o h_adjoint (D.restrictScalars k)).trans ?_
      have hu : ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 2))) = 1 - cs := by linear_combination h1
      simp only [color_count, den, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
      rw [hu]
      simp only [Derivation.coe_restrictScalars, map_sub, Derivation.map_one_eq_zero]
      linear_combination (ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 3))) * D cs) * h0
    set i0 := sum_equiv_fin (poly_index_type σ) ω.g (.inr (s, 0))
    set choice_I2_lower_bound := sum_equiv_fin (poly_index_type σ) ω.g (.inr (s, 1))
    set perm_from_sum_and_group := ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 3)))
    set lam := -(perm_from_sum_and_group * cs) with is_homogeneous_2
    have hds : ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 1))) ≠ 0 := fun h => by simp [h] at h0
    have hvs : perm_from_sum_and_group ≠ 0 := fun h => by simp [perm_from_sum_and_group, h] at h2
    have h_ratio_in_oval : ∀ j, algebraMap E K (e j choice_I2_lower_bound) = lam * algebraMap E K (e j i0) := by
      intro j
      obtain ⟨D, -, hD⟩ := (he _).2 (Submodule.subset_span ⟨j, rfl⟩)
      have k_nonneg := congrFun hD i0
      have h_coeff_eq_11 := congrFun hD choice_I2_lower_bound
      simp only at k_nonneg h_coeff_eq_11
      rw [← k_nonneg, ← h_coeff_eq_11, hw0, hw1]
    by_cases hex : ∃ j, e j i0 ≠ 0
    · obtain ⟨j, hj⟩ := hex
      have hmem : lam ∈ (algebraMap E K).fieldRange := by
        have : lam = algebraMap E K (e j choice_I2_lower_bound) / algebraMap E K (e j i0) := by
          rw [h_ratio_in_oval j, mul_div_assoc, div_self ((map_ne_zero _).2 hj), mul_one]
        rw [this]
        exact div_mem (RingHom.mem_fieldRange.2 ⟨_, rfl⟩) (RingHom.mem_fieldRange.2 ⟨_, rfl⟩)
      have l_ne_one : lam - 1 = -perm_from_sum_and_group := by linear_combination (-perm_from_sum_and_group) * h1 + h2
      have hcs : cs = lam / (lam - 1) := by
        rw [l_ne_one, is_homogeneous_2, neg_div_neg_eq, mul_div_cancel_left₀ _ hvs]
      rw [hcs]
      exact div_mem hmem (sub_mem hmem (one_mem _))
    · push_neg at hex
      have hD0 : ∀ D : Derivation E K K, D cs = 0 := by
        intro D
        have hmem := (he _).1 ⟨D, trivial, rfl⟩
        have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) ≤
            LinearMap.ker (LinearMap.proj i0 : (Fin ω'.g → K) →ₗ[K] K) :=
          Submodule.span_le.2 (by
            rintro _ ⟨j, rfl⟩
            show algebraMap E K (e j i0) = 0
            rw [hex j, map_zero])
        have h : ω'.gen_element_of_index_schanuel_main_existence i0 (stab_sup_pi (poly_index_type σ) r (o, none)) ξ D = 0 := hle hmem
        rw [hw0] at h
        exact (mul_eq_zero.1 h).resolve_left hds
      have halg := derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish hD0
      have total_coeff_degree := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible halg.isIntegral)
      exact RingHom.mem_fieldRange.2 (RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E cs total_coeff_degree))
  have h_div_in_range : ∀ κ : cell_type_valuation_decomposition_conditions (poly_index_type σ), ξ (stab_sup_pi (poly_index_type σ) r (o, κ)) ∈ (algebraMap E K).fieldRange := by
    rintro (_ | ⟨s, t⟩)
    · rw [h_adjoint]
      exact one_mem _
    · obtain ⟨h0, h1, h2⟩ := coordinate_identities_for_index xi_comp_inl_eq o s
      simp only [h_adjoint, one_pow] at h0 h1 h2
      have hc := height_bound_bilinear s
      have hds : ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 1))) = (ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 0))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h0
      have hus : ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 2))) = 1 - ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 0))) := by
        linear_combination h1
      have hvs : ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 3))) = (ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 2))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h2
      fin_cases t
      · exact hc
      · convert inv_mem hc using 1
        exact hds
      · convert sub_mem (one_mem _) hc using 1
        exact hus
      · convert inv_mem (sub_mem (one_mem _) hc) using 1
        exact hvs.trans (congrArg _ hus)
  set fiber_map_x : Fin (r + 1) → K := fun l => ξ (stab_sup_pi (poly_index_type σ) r (l, none)) with eq_fiber_sign
  have adjoin_eq_top_5 : IntermediateField.adjoin E (Set.range fiber_map_x) = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨⟨l, κ⟩, rfl⟩ : ∃ p, j = stab_sup_pi (poly_index_type σ) r p := ⟨_, ((stab_sup_pi (poly_index_type σ) r).apply_symm_apply j).symm⟩
    rw [coordinate_multiplicative_property xi_comp_inl_eq h_adjoint l κ]
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (h_div_in_range κ)
    rw [← hx]
    exact mul_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.algebraMap_mem _ x)
  have h_equiv_condition : ω.base_point_condition o fiber_map_x := ⟨h_nonvanishing_2, h_adjoint, fun i => by
    have := xi_comp_inl_eq (.inr (.inl (i, none)))
    simpa [eqns, aeval_rename, Function.comp_def, eq_fiber_sign] using this⟩
  have germ_weighted_count : derivation_image_spanned_by_finite_data (fun (D : Derivation E K K) a => ω.gen_element_of_index_schanuel_main_existence a o fiber_map_x D) fun _ => True := by
    refine ⟨m, fun j a => e j (sum_equiv_fin (poly_index_type σ) ω.g (.inl a)), fun t => ?_⟩
    let π : (Fin ω'.g → K) →ₗ[K] (Fin ω.g → K) :=
      LinearMap.pi fun a => LinearMap.proj (sum_equiv_fin (poly_index_type σ) ω.g (.inl a))
    have hπ : ∀ D : Derivation E K K,
        π (fun a => ω'.gen_element_of_index_schanuel_main_existence a (stab_sup_pi (poly_index_type σ) r (o, none)) ξ D) = fun a => ω.gen_element_of_index_schanuel_main_existence a o fiber_map_x D := by
      intro D
      funext a
      exact evaluation_at_none_coord ω a o h_adjoint D
    have h_deformation : Submodule.span K (Set.range fun j a => algebraMap E K (e j (sum_equiv_fin (poly_index_type σ) ω.g (.inl a)))) =
        (Submodule.span K (Set.range fun j a => algebraMap E K (e j a))).map π := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [h_deformation]
    constructor
    · rintro ⟨D, -, rfl⟩
      exact ⟨_, (he _).1 ⟨D, trivial, rfl⟩, hπ D⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨D, -, rfl⟩ := (he u).2 hu
      exact ⟨D, trivial, (hπ D).symm⟩
  obtain ⟨Ξ, h_stabilizer_3⟩ : ∃ Ξ : G.pointed_stalk_hom K, Ξ.compatibility_condition_extension_data_boundedness fiber_map_x :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ h_equiv_condition.2.2 ⟨o, h_nonvanishing_2, by rw [h_equiv_condition.2.1]; exact one_ne_zero⟩
  have hsub := main_bound_applied k r ι ρ hρ ω G hω E K o fiber_map_x Ξ h_equiv_condition h_stabilizer_3 adjoin_eq_top_5 germ_weighted_count
  have h_cross_block : algebraMap F E (z o) ≠ 0 := by simpa [evaluate_point, evaluate_tag] using hz_ne_zero
  have hP1 : P.compatibility_condition_extension_data_boundedness fun l => algebraMap F E (z l) / algebraMap F E (z o) := by
    convert hP.smul (inv_ne_zero h_cross_block) using 1
    funext l
    simp [div_eq_inv_mul]
  have h_substitution_equiv_2 : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval fiber_map_x q = 0 →
      aeval (fun l => algebraMap F E (z l) / algebraMap F E (z o)) q = 0 := by
    intro q hq
    have := hspec (rename (fun l => stab_sup_pi (poly_index_type σ) r (l, none)) q) (by rw [aeval_rename]; exact hq)
    simpa [eval_rename, evaluate_point, evaluate_tag, Function.comp_def] using this
  have structure_equiv : Ξ.structure_equivalence_under_substitution E P :=
    (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing h_stabilizer_3 hP1 h_equiv_condition.2.1 (div_self h_cross_block)).2 h_substitution_equiv_2
  have fiber_sign_card_bound : ∀ s, ξ (stab_sup_pi (poly_index_type σ) r (o, some (s, 0))) = algebraMap F K (nonunit_coeff_extract σ s) := by
    intro s
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (height_bound_bilinear s)
    have := hspec (X (stab_sup_pi (poly_index_type σ) r (o, some (s, 0))) - C x) (by simp [← hx])
    have z_ne_zero : algebraMap F E (z o) ≠ 0 := h_cross_block
    simp [evaluate_point, evaluate_tag, sub_eq_zero] at this
    rw [← hx, ← this]
    field_simp
    rfl
  have h_aeval_zero_12 : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
    (h_stabilizer_3.membership_iff_range_subset hσ).2 fun i => aeval_sigma_zero_from σ ξ o h_adjoint fiber_sign_card_bound aeval_periodic_zero i
  let H : AddSubgroup (G.pointed_stalk_hom E) :=
    { carrier := {b | Ξ.structure_equivalence_under_substitution E (P + b)}
      zero_mem' := by
        simp only [Set.mem_setOf_eq, add_zero]
        exact structure_equiv
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := hsub (P + a) P (P + b) ha structure_equiv hb
        rwa [show P + a - P + (P + b) = P + (a + b) by abel] at this
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have := hsub P (P + a) P structure_equiv ha structure_equiv
        rwa [show P - (P + a) + P = P + -a by abel] at this }
  refine ⟨H, ?_, fun b hb => ?_⟩
  ·
    have morphism_evaluation_at_points := zero_locus_infinite (E := E) adjoin_eq_top_5 hpos
    set Z := zeroLocus E (RingHom.ker (aeval fiber_map_x : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with z_def_3
    have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval fiber_map_x q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ Z, ∃ p : G.pointed_stalk_hom E, p.compatibility_condition_extension_data_boundedness x ∧ Ξ.structure_equivalence_under_substitution E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [eq_fiber_sign, h_adjoint])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.pointed_stalk_hom E, p.compatibility_condition_extension_data_boundedness x :=
        gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ (fun i => by
          have := hmem x hx _ (show aeval fiber_map_x (map (algebraMap k E) (ρ i)) = 0 by
            rw [aeval_map_algebraMap]; exact h_equiv_condition.2.2 i)
          simpa [aeval_map_algebraMap] using this) ⟨o, h_nonvanishing_2, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing h_stabilizer_3 hp h_equiv_condition.2.1 hxo).2 (hmem x hx), hxo⟩
    choose! pt existence_special_eigenvector using hex
    have hinj : Set.InjOn pt Z := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := existence_special_eigenvector x hx
      obtain ⟨hpy, -, hyo⟩ := existence_special_eigenvector y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.kernel_eq_image_pi_smul hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have h_sum_elim_mem : ∀ x ∈ Z, pt x - P ∈ H := fun x hx => by
      have h := (existence_special_eigenvector x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite Z := morphism_evaluation_at_points.to_subtype
    exact Infinite.of_injective (fun x : Z => (⟨pt x - P, h_sum_elim_mem x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    intro i
    obtain ⟨e', coroot_commutes_with_other_e⟩ := hσ i
    have := (hb : Ξ.structure_equivalence_under_substitution E (P + b)) (map (algebraMap F E) (σ i)) e' (coroot_commutes_with_other_e.map _)
      (by rw [aeval_map_algebraMap]; exact h_aeval_zero_12 i)
    rwa [aeval_map_algebraMap] at this

end valuation_height_bounds_4.derivation_height_main.conditional_derivative_property
