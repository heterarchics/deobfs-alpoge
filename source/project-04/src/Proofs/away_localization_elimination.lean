module
public import Proofs.proj_scheme_function_field

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev away_ring_indexed (i : Fin 2) : Type :=
  Away homogeneous_submodule_fin2 (X i : MvPolynomial (Fin 2) ℚ)

private abbrev away_localization_kahler_differential_scheme_theory (i : Fin 2) : Type :=
  Localization (Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))

private noncomputable abbrev rat_to_away (i : Fin 2) : ℚ →+* away_ring_indexed i :=
  (algebraMap (homogeneous_submodule_fin2 0) (away_ring_indexed i)).comp (algebraMap ℚ (homogeneous_submodule_fin2 0))

private noncomputable def away_transition_element (i j : Fin 2) : away_ring_indexed i :=
  Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) 1 (X j) (by simpa using variable_in_degree_one_kahler_differential_scheme_theory j)

private noncomputable def eval_to_away (i j : Fin 2) : MvPolynomial (Fin 1) ℚ →+* away_ring_indexed i :=
  eval₂Hom (rat_to_away i) fun _ ↦ away_transition_element i j

private noncomputable def eliminate_var (i : Fin 2) :
    MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 1) ℚ :=
  eval₂Hom C fun k ↦ if k = i then 1 else X 0

private noncomputable def lift_localization_to_poly1 (i : Fin 2) :
    away_localization_kahler_differential_scheme_theory i →+* MvPolynomial (Fin 1) ℚ :=
  IsLocalization.Away.lift (X i) (g := eliminate_var i) (by simp [eliminate_var])

private lemma lift_commutes_on_algebra_map (i : Fin 2) (a : MvPolynomial (Fin 2) ℚ) :
    lift_localization_to_poly1 i (algebraMap _ (away_localization_kahler_differential_scheme_theory i) a) = eliminate_var i a :=
  IsLocalization.Away.lift_eq _ _ _

private lemma rat_map_val_eq_algebra_map_C (i : Fin 2) (c : ℚ) :
    (rat_to_away i c).val = algebraMap (MvPolynomial (Fin 2) ℚ) (away_localization_kahler_differential_scheme_theory i) (C c) := by
  rfl

private lemma away_mk_xj_mul_xi_eq_xj (i j : Fin 2) :
    (away_transition_element i j).val * algebraMap (MvPolynomial (Fin 2) ℚ) (away_localization_kahler_differential_scheme_theory i) (X i) =
      algebraMap (MvPolynomial (Fin 2) ℚ) (away_localization_kahler_differential_scheme_theory i) (X j) := by
  rw [away_transition_element, Away.val_mk, Localization.mk_eq_mk']
  convert IsLocalization.mk'_spec (away_localization_kahler_differential_scheme_theory i) (X j : MvPolynomial (Fin 2) ℚ) _
    using 3
  simp

private lemma monomial_factorization_kahler_differential_scheme_theory {i j : Fin 2} (hij : j ≠ i) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    monomial m c = C c * X i ^ m i * X j ^ m j := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; ring)

private lemma degree_sum_split {i j : Fin 2} (hij : j ≠ i) {n : ℕ} {m : Fin 2 →₀ ℕ}
    (h : m 0 + m 1 = n) : m i + m j = n := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at h ⊢; omega)

private lemma round_trip_is_identity {i j : Fin 2} (hij : j ≠ i) :
    ((lift_localization_to_poly1 i).comp (algebraMap (away_ring_indexed i) (away_localization_kahler_differential_scheme_theory i))).comp (eval_to_away i j) =
      RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun (Subsingleton.elim (α := ℚ →+* MvPolynomial (Fin 1) ℚ)
      ((((lift_localization_to_poly1 i).comp (algebraMap _ _)).comp (eval_to_away i j)).comp C)
      ((RingHom.id _).comp C)) c
  · intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have h := congr(lift_localization_to_poly1 i $(away_mk_xj_mul_xi_eq_xj i j))
    rw [map_mul, lift_commutes_on_algebra_map, lift_commutes_on_algebra_map] at h
    simpa [eval_to_away, eliminate_var, hij] using h

private lemma eval_to_away_surjective {i j : Fin 2} (hij : j ≠ i) :
    Function.Surjective (eval_to_away i j) := by
  intro x
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) x
  refine ⟨∑ m ∈ a.support, C (a.coeff m) * X 0 ^ m j, val_injective _ ?_⟩
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin 2) ℚ) (away_localization_kahler_differential_scheme_theory i) (X i ^ n)) :=
    IsLocalization.map_units (away_localization_kahler_differential_scheme_theory i) (⟨X i ^ n, n, rfl⟩ : Submonoid.powers _)
  rw [← hunit.mul_left_inj]
  have main_conjunction_third_group_holds : (Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) n a ha).val *
      algebraMap (MvPolynomial (Fin 2) ℚ) (away_localization_kahler_differential_scheme_theory i) (X i ^ n) =
        algebraMap _ _ a := by
    rw [Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  rw [main_conjunction_third_group_holds, ← HomogeneousLocalization.algebraMap_apply]
  conv_rhs => rw [← a.support_sum_monomial_coeff]
  rw [map_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have total_coeff_degree : m i + m j = n := by
    refine degree_sum_split hij ?_
    have := ha (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [monomial_factorization_kahler_differential_scheme_theory hij, ← total_coeff_degree, pow_add]
  simp only [map_mul, map_pow, eval_to_away, eval₂Hom_C, eval₂Hom_X',
    HomogeneousLocalization.algebraMap_apply, rat_map_val_eq_algebra_map_C]
  rw [← away_mk_xj_mul_xi_eq_xj i j]
  ring

private lemma rat_to_away_smooth (i : Fin 2) :
    (rat_to_away i).IsStandardSmoothOfRelativeDimension 1 := by
  let := (rat_to_away i).toAlgebra
  have hij : i.rev ≠ i := by fin_cases i <;> decide
  have hinj : Function.Injective (eval_to_away i i.rev) := by
    intro a b h
    have ha := RingHom.congr_fun (round_trip_is_identity hij) a
    have hb := RingHom.congr_fun (round_trip_is_identity hij) b
    simp only [RingHom.comp_apply, RingHom.id_apply] at ha hb
    rw [← ha, ← hb, h]
  let e : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] away_ring_indexed i :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (eval_to_away i i.rev)
      ⟨hinj, eval_to_away_surjective hij⟩) fun c ↦ by
        change eval_to_away i i.rev (C c) = rat_to_away i c
        rw [eval_to_away, eval₂Hom_C]
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) e

private lemma sup_of_ideals_is_top : ⨆ i, basic_open_of_variable i = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  intro x hx
  have h0 : x.coeff 0 = 0 := by
    have h : homogeneousComponent 0 x = 0 := by
      have h' := (HomogeneousIdeal.mem_irrelevant_iff homogeneous_submodule_fin2 x).mp hx
      rw [GradedRing.proj_apply] at h'
      rw [← decomposition.decompose'_apply]
      exact h'
    rwa [homogeneousComponent_zero, C_eq_zero] at h
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp hm) h0
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hm0
  exact ⟨k, Set.mem_univ _, hk⟩

theorem main_morphism_smooth_rel_dim_1 : proj_to_spec_smooth_rel_dim_one := by
  unfold proj_to_spec_smooth_rel_dim_one proj_to_spec_map_kahler_differential_scheme_theory
  have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} 1) := hloc.1
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension.{0} 1) _
    sup_of_ideals_is_top]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension.{0} 1)
    (Proj.basicOpenIsoSpec homogeneous_submodule_fin2 (X i) (variable_in_degree_one_kahler_differential_scheme_theory i) one_pos).inv,
    ← Category.assoc, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι, Proj.awayι_toSpecZero,
    ← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{0} 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (rat_to_away_smooth i)

end bounded_height_framework.V.extended_scheme_height_properties
