import Mathlib
import Proofs.elliptic_curve_torsion_height
import Proofs.frame_invariants_nonzero
import Proofs.namespace_membership
import Proofs.galois_conjugation_frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F.algebraic_closure_frame_properties

open elliptic_torsion_conjecture elliptic_torsion_conjecture.F Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K}

local notation "alg_closure" => AlgebraicClosure K
local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem is_algebraic_over_rat : @Algebra.IsAlgebraic ℚ alg_closure _ _ DivisionRing.toRatAlgebra := by
  have h := Algebra.IsAlgebraic.trans ℚ K alg_closure
  convert h

theorem is_alg_closure : @IsAlgClosure ℚ alg_closure _ _ DivisionRing.toRatAlgebra _ := ⟨inferInstance, is_algebraic_over_rat⟩

theorem normal_closure_is_normal_algebraic_closure_frame_properties (X : IntermediateField ℚ alg_closure) :
    Normal ℚ (IntermediateField.normalClosure ℚ X alg_closure) := by
  have := is_alg_closure (K := K)
  have hN : @Normal ℚ alg_closure _ _ DivisionRing.toRatAlgebra := IsAlgClosure.normal _ _
  exact normalClosure.normal ℚ X alg_closure

theorem normal_closure_is_galois_algebraic_closure_frame_properties (X : IntermediateField ℚ alg_closure) :
    IsGalois ℚ (IntermediateField.normalClosure ℚ X alg_closure) := by
  have := is_alg_closure (K := K)
  have hS : @Algebra.IsSeparable ℚ alg_closure _ _ DivisionRing.toRatAlgebra := IsAlgClosure.separable _ _
  have := Algebra.isSeparable_tower_bot_of_isSeparable ℚ (IntermediateField.normalClosure ℚ X alg_closure) alg_closure
  have := normal_closure_is_normal_algebraic_closure_frame_properties X
  exact IsGalois.mk

theorem adjoin_finite_set_finite_dimensional (S S' : Set alg_closure) (hS : S.Finite) (hS' : S'.Finite) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K alg_closure) ∪ S ∪ S')) := by
  have := is_algebraic_over_rat (K := K)
  have : Finite S := hS
  have : Finite S' := hS'
  rw [IntermediateField.adjoin_union, IntermediateField.adjoin_union]
  have h1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h_coeff_eq_13 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S') :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K alg_closure))) := by
    have e : IntermediateField.adjoin ℚ (Set.range (algebraMap K alg_closure)) =
        (algebraMap K alg_closure).toRatAlgHom.fieldRange := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      · rintro _ ⟨a, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    rw [e]
    exact LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField _).toLinearEquiv
  infer_instance

theorem gen_mem_span (fr : Frame W) (T : valuation_ring_structure W) {x : alg_closure}
    (hx : x ∈ Set.range (algebraMap K alg_closure) ∪ Set.range fr.e ∪ {fr.s, fr.frame_swap_01.s, fr.frame_swap_12.s,
      witt_index_inr_inr_inr_inl (fr.scaled_y0 T), point_y_coordinate (fr.scaled_y0 T), witt_index_inr_inr_inr_inl (fr.frame_swap_01.scaled_y0 T), point_y_coordinate (fr.frame_swap_01.scaled_y0 T), witt_index_inr_inr_inr_inl (fr.frame_swap_12.scaled_y0 T),
      point_y_coordinate (fr.frame_swap_12.scaled_y0 T)}) : x ∈ morphism_data_spectral_diophantine_framework fr T :=
  IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin _ _ hx)

theorem frame_field_finite_dimensional (fr : Frame W) (T : valuation_ring_structure W) : FiniteDimensional ℚ (morphism_data_spectral_diophantine_framework fr T) := by
  have := adjoin_finite_set_finite_dimensional (Set.range fr.e) ({fr.s, fr.frame_swap_01.s, fr.frame_swap_12.s, witt_index_inr_inr_inr_inl (fr.scaled_y0 T), point_y_coordinate (fr.scaled_y0 T),
    witt_index_inr_inr_inr_inl (fr.frame_swap_01.scaled_y0 T), point_y_coordinate (fr.frame_swap_01.scaled_y0 T), witt_index_inr_inr_inr_inl (fr.frame_swap_12.scaled_y0 T), point_y_coordinate (fr.frame_swap_12.scaled_y0 T)} : Set alg_closure)
    (Set.finite_range _) (Set.toFinite _)
  unfold morphism_data_spectral_diophantine_framework
  infer_instance

theorem frame_field_is_number_field (fr : Frame W) (T : valuation_ring_structure W) : NumberField (morphism_data_spectral_diophantine_framework fr T) :=
  { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (morphism_data_spectral_diophantine_framework fr T)).injective
    to_finiteDimensional := frame_field_finite_dimensional fr T }

theorem frame_field_is_galois (fr : Frame W) (T : valuation_ring_structure W) : IsGalois ℚ (morphism_data_spectral_diophantine_framework fr T) := by
  unfold morphism_data_spectral_diophantine_framework
  exact normal_closure_is_galois_algebraic_closure_frame_properties _

theorem root_of_unity_in_k (fr : Frame W) (y : alg_closure)
    (hy : y ∈ W.twoTorsionPolynomial.toPoly.rootSet alg_closure) : ∃ i, y = fr.e i := by
  have h := ((mem_rootSet).1 hy).2
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at h
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have h_vanishing_lift : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have h_last_component_28 : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  obtain ⟨v2, bound_g_by_beta_J, v6⟩ := elliptic_torsion_conjecture.C.frame_invariants.frame_invariants_a2_a4_a6 fr
  rw [hb2, h_vanishing_lift, h_last_component_28, v2, bound_g_by_beta_J, v6] at h
  have h3 : 4 * ((y - fr.e 0) * ((y - fr.e 1) * (y - fr.e 2))) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · norm_num at h4
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact ⟨0, sub_eq_zero.1 h5⟩
  rcases mul_eq_zero.1 h5 with reduction_coordinate_height_dichotomy | reduction_coordinate_height_dichotomy
  · exact ⟨1, sub_eq_zero.1 reduction_coordinate_height_dichotomy⟩
  · exact ⟨2, sub_eq_zero.1 reduction_coordinate_height_dichotomy⟩

theorem element_in_frame_field (fr : Frame W) (T : valuation_ring_structure W) (x : alg_closure) (hx : x ∈ peirce_condition W) : x ∈ morphism_data_spectral_diophantine_framework fr T := by
  let X := IntermediateField.adjoin ℚ (Set.range (algebraMap K alg_closure) ∪ Set.range fr.e ∪
    {fr.s, fr.frame_swap_01.s, fr.frame_swap_12.s, witt_index_inr_inr_inr_inl (fr.scaled_y0 T), point_y_coordinate (fr.scaled_y0 T), witt_index_inr_inr_inr_inl (fr.frame_swap_01.scaled_y0 T), point_y_coordinate (fr.frame_swap_01.scaled_y0 T),
      witt_index_inr_inr_inr_inl (fr.frame_swap_12.scaled_y0 T), point_y_coordinate (fr.frame_swap_12.scaled_y0 T)})
  let X' : IntermediateField K alg_closure := X.toSubfield.toIntermediateField
    (fun r => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨r, rfl⟩)))
  have h1 : ∀ y, y ∈ X → y ∈ X' := fun y h => h
  have h2 : ∀ y, y ∈ X' → y ∈ X := fun y h => h
  have hle : peirce_condition W ≤ X' := by
    unfold peirce_condition
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨i, rfl⟩ := root_of_unity_in_k fr y hy
    exact h1 _ (IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inr ⟨i, rfl⟩)))
  exact IntermediateField.le_normalClosure X (h2 _ (hle hx))

theorem exists_point_matching_t_coordinates [W.IsElliptic] (E : IntermediateField ℚ alg_closure) (fr' : Frame W) (T : valuation_ring_structure W)
    (hl : fr'.lam ∈ E) (hx : witt_index_inr_inr_inr_inl (fr'.scaled_y0 T) ∈ E) (hy : point_y_coordinate (fr'.scaled_y0 T) ∈ E) :
    ∃ tower_monotone_upper : (augmented_label (⟨fr'.lam, hl⟩ : E)).toAffine.Point, addOrderOf tower_monotone_upper = addOrderOf T ∧
      ((witt_index_inr_inr_inr_inl tower_monotone_upper : E) : alg_closure) = witt_index_inr_inr_inr_inl (fr'.scaled_y0 T) ∧ ((point_y_coordinate tower_monotone_upper : E) : alg_closure) = point_y_coordinate (fr'.scaled_y0 T) := by
  classical
  obtain ⟨_, height_sum_bound_root_of_unity_height, hbij⟩ := elliptic_torsion_conjecture.C.frame_nonsingular_additive_bijective_torsion_valuation_bounds_3 K W fr'
  have add_order_eq_n_2 : addOrderOf (fr'.scaled_y0 T) = addOrderOf T :=
    addOrderOf_injective (AddMonoidHom.mk' fr'.scaled_y0 height_sum_bound_root_of_unity_height) hbij.1 T
  obtain ⟨m, hm, hms⟩ := elliptic_torsion_conjecture.C.trivial_namespace_membership E alg_closure (algebraMap E alg_closure) ⟨fr'.lam, hl⟩
  rw [← add_order_eq_n_2]
  generalize fr'.scaled_y0 T = P at hx hy ⊢
  cases P with
  | zero =>
    refine ⟨0, ?_, rfl, rfl⟩
    show addOrderOf (0 : (augmented_label (⟨fr'.lam, hl⟩ : E)).toAffine.Point) = addOrderOf (0 : (augmented_label fr'.lam).toAffine.Point)
    simp
  | some x y h =>
    have hW : (augmented_label (⟨fr'.lam, hl⟩ : E)).toAffine.map (algebraMap E alg_closure) = (augmented_label fr'.lam).toAffine := by
      ext <;> simp [augmented_label, a_le_t_minus_invR_times_J_t_eq_one]
    have h' : (augmented_label (⟨fr'.lam, hl⟩ : E)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ := by
      refine ((augmented_label (⟨fr'.lam, hl⟩ : E)).toAffine.map_nonsingular (algebraMap E alg_closure).injective
        ⟨x, hx⟩ ⟨y, hy⟩).1 ?_
      rw [hW]
      exact h
    refine ⟨.some ⟨x, hx⟩ ⟨y, hy⟩ h', ?_, rfl, rfl⟩
    obtain ⟨_, he⟩ := hms ⟨x, hx⟩ ⟨y, hy⟩ h'
    rw [← addOrderOf_injective m hm, he]
    rfl

end

end elliptic_torsion_conjecture.F.algebraic_closure_frame_properties

namespace elliptic_torsion_conjecture.F

open elliptic_torsion_conjecture.F.algebraic_closure_frame_properties

theorem frame_field_contains_order_n_points_elliptic_curve_torsion_height_bounds_2 : frame_field_contains_order_n_points_elliptic_curve_torsion_height_bounds_3 := by
  intro K _ _ W _ N T hS fr
  refine ⟨frame_field_is_number_field fr T, frame_field_is_galois fr T, fun x hx => element_in_frame_field fr T x hx, ?_⟩
  intro fr' base_change_fiber
  have he : ∀ j, fr.e j ∈ morphism_data_spectral_diophantine_framework fr T := fun j => gen_mem_span fr T (Or.inl (Or.inr ⟨j, rfl⟩))
  have key : ∀ fr' : Frame W, (∀ j, fr'.e j ∈ morphism_data_spectral_diophantine_framework fr T) → witt_index_inr_inr_inr_inl (fr'.scaled_y0 T) ∈ morphism_data_spectral_diophantine_framework fr T →
      point_y_coordinate (fr'.scaled_y0 T) ∈ morphism_data_spectral_diophantine_framework fr T →
      ∃ (hl : fr'.lam ∈ morphism_data_spectral_diophantine_framework fr T) (tower_monotone_upper : (augmented_label (⟨fr'.lam, hl⟩ : morphism_data_spectral_diophantine_framework fr T)).toAffine.Point),
        addOrderOf tower_monotone_upper = N ∧ ((witt_index_inr_inr_inr_inl tower_monotone_upper : morphism_data_spectral_diophantine_framework fr T) : AlgebraicClosure K) = witt_index_inr_inr_inr_inl (fr'.scaled_y0 T) ∧
          ((point_y_coordinate tower_monotone_upper : morphism_data_spectral_diophantine_framework fr T) : AlgebraicClosure K) = point_y_coordinate (fr'.scaled_y0 T) := by
    intro fr' coroot_commutes_with_other_e hx hy
    have hl : fr'.lam ∈ morphism_data_spectral_diophantine_framework fr T := div_mem (sub_mem (coroot_commutes_with_other_e 2) (coroot_commutes_with_other_e 0)) (sub_mem (coroot_commutes_with_other_e 1) (coroot_commutes_with_other_e 0))
    obtain ⟨tower_monotone_upper, h1, h2, h3⟩ := exists_point_matching_t_coordinates (morphism_data_spectral_diophantine_framework fr T) fr' T hl hx hy
    exact ⟨hl, tower_monotone_upper, h1.trans hS.2.1, h2, h3⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at base_change_fiber
  rcases base_change_fiber with rfl | rfl | rfl
  · exact key _ he (gen_mem_span _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (gen_mem_span _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact key _ (fun j => he _) (gen_mem_span _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (gen_mem_span _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact key _ (fun j => he _)
      (gen_mem_span _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      (gen_mem_span _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))

theorem division_polynomial_sum_closed_elliptic_curve_torsion_height_bounds_2 : division_polynomial_sum_closed_elliptic_curve_torsion_height_bounds_3 := by
  intro K _ _ W _ N T hS fr n hn g hg
  have height_sum_bound_root_of_unity_height : elliptic_torsion_conjecture.F.galois_conjugation_frame_maps.frame_is_additive_galois_conjugation_frame_maps := fun K _ _ W _ fr => (elliptic_torsion_conjecture.C.frame_nonsingular_additive_bijective_torsion_valuation_bounds_3 K W fr).2.1
  rw [← InfiniteGalois.fixedField_fixingSubgroup (peirce_condition W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  have he : ∀ j, σ (fr.e j) = fr.e j := fun j => hσ _ (fr.embedding_image_in_univ_map j)
  have h_succ_embedding : g.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = g := by
    ext i
    rw [Polynomial.coeff_map]
    exact hσ _ (hg i)
  have key : ∀ a, σ (g.eval a) = g.eval (σ a) := fun a => by
    conv_rhs => rw [← h_succ_embedding]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (p := g) (σ : AlgebraicClosure K →+* AlgebraicClosure K) a).symm
  have e1 := AddEquiv.map_finsum_mem σ.toRingEquiv.toAddEquiv (fun Q => g.eval (witt_index_inr_inr_inr_inl Q))
    (elliptic_torsion_conjecture.F.galois_conjugation_frame_maps.torsion_poly_coeff_fixed_by_aut height_sum_bound_root_of_unity_height hS fr hn)
  change σ.toRingEquiv.toAddEquiv (∑ᶠ S ∈ nonzero_points_set fr.lam (fr.homogeneous_dynamical_system N T n), g.eval (witt_index_inr_inr_inr_inl S)) = _
  rw [e1]
  apply finsum_mem_eq_of_bijOn (elliptic_torsion_conjecture.F.galois_conjugation_frame_maps.conj σ (elliptic_torsion_conjecture.F.galois_conjugation_frame_maps.frame_lambda_fixed_by_galois fr σ he))
    (elliptic_torsion_conjecture.F.galois_conjugation_frame_maps.torsion_level_set_finite height_sum_bound_root_of_unity_height hS fr n σ he)
  intro Q _
  rw [elliptic_torsion_conjecture.F.galois_conjugation_frame_maps.conj_commutes_with_coordinate]
  exact key _

end elliptic_torsion_conjecture.F
