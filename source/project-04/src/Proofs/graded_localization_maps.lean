module
public import Proofs.kahler_differential_scheme_2

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

section

attribute [-instance] V_structure.charZero_instance_V_K

private noncomputable def away_transition_element (i j : Fin 2) : Away homogeneous_submodule_fin2 (X i) :=
  Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) 1 (X j) (by simpa using variable_in_degree_one_kahler_differential_scheme_theory j)

private noncomputable def rational_to_away_ring_hom (i : Fin 2) : ℚ →+* Away homogeneous_submodule_fin2 (X i) :=
  (algebraMap (homogeneous_submodule_fin2 0) (Away homogeneous_submodule_fin2 (X i))).comp (algebraMap ℚ (homogeneous_submodule_fin2 0))

private noncomputable def poly_to_away_ring_hom (i : Fin 2) : Polynomial ℚ →+* Away homogeneous_submodule_fin2 (X i) :=
  Polynomial.eval₂RingHom (rational_to_away_ring_hom i) (away_transition_element i (i + 1))

private noncomputable def mv_poly_eval_to_poly (i : Fin 2) : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C fun k ↦ if k = i then 1 else Polynomial.X

private noncomputable def away_to_poly_lift (i : Fin 2) :
    Localization.Away (X i : MvPolynomial (Fin 2) ℚ) →+* Polynomial ℚ :=
  IsLocalization.Away.lift (X i) (g := mv_poly_eval_to_poly i) (by simp [mv_poly_eval_to_poly])

private lemma away_poly_lift_is_section (i : Fin 2) (p : Polynomial ℚ) :
    away_to_poly_lift i (algebraMap _ _ (poly_to_away_ring_hom i p)) = p := by
  have key : (away_to_poly_lift i).comp ((algebraMap (Away homogeneous_submodule_fin2 (X i))
      (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))).comp (poly_to_away_ring_hom i)) =
      RingHom.id _ := by
    refine Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_
    have h := IsLocalization.mk'_spec (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))
      (X (i + 1)) (⟨X i ^ 1, 1, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))
    have h2 := congrArg (away_to_poly_lift i) h
    simp only [map_mul, away_to_poly_lift, IsLocalization.Away.lift_eq] at h2
    simp only [RingHom.coe_comp, Function.comp_apply, poly_to_away_ring_hom, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, HomogeneousLocalization.algebraMap_apply, away_transition_element, Away.val_mk,
      Localization.mk_eq_mk', RingHom.id_apply, away_to_poly_lift]
    fin_cases i <;> simpa [mv_poly_eval_to_poly] using h2
  exact RingHom.congr_fun key p

private lemma poly_to_away_injective (i : Fin 2) : Function.Injective (poly_to_away_ring_hom i) :=
  Function.LeftInverse.injective (g := fun y ↦ away_to_poly_lift i (algebraMap _ _ y))
    (away_poly_lift_is_section i)

private lemma constant_coeff_recovers_rational (r : homogeneous_submodule_fin2 0) :
    r = algebraMap ℚ (homogeneous_submodule_fin2 0) ((r : MvPolynomial (Fin 2) ℚ).coeff 0) := by
  apply Subtype.ext
  have h : (r : MvPolynomial (Fin 2) ℚ).totalDegree = 0 :=
    (totalDegree_zero_iff_isHomogeneous _).2 r.2
  rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
  exact totalDegree_eq_zero_iff_eq_C.1 h

private lemma adjoin_variables_is_top_kahler_differential_scheme_theory :
    Algebra.adjoin (homogeneous_submodule_fin2 0) (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p ↦ ?_
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (C c : MvPolynomial (Fin 2) ℚ) ∈ homogeneous_submodule_fin2 0 := isHomogeneous_C _ c
    exact Subalgebra.algebraMap_mem _ (⟨C c, hc⟩ : homogeneous_submodule_fin2 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p n hp => exact mul_mem hp (Algebra.subset_adjoin ⟨n, rfl⟩)

private lemma away_mk_of_monomial (i j : Fin 2) (hij : i ≠ j) (a : ℕ) (independent_2 : Fin 2 → ℕ)
    (hai : ∑ k, independent_2 k • 1 = a • 1) (hmem : (∏ k, X k ^ independent_2 k : MvPolynomial (Fin 2) ℚ) ∈
      homogeneous_submodule_fin2 (a • 1)) :
    Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) a (∏ k, X k ^ independent_2 k) hmem =
      away_transition_element i j ^ independent_2 j := by
  apply val_injective
  simp only [Fin.sum_univ_two, smul_eq_mul, mul_one] at hai
  rw [val_pow, away_transition_element, Away.val_mk, Away.val_mk, Localization.mk_pow,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Fin.prod_univ_two, OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, pow_one]
  subst hai
  fin_cases i <;> fin_cases j <;> simp_all <;> ring

private lemma poly_to_away_surjective (i : Fin 2) : Function.Surjective (poly_to_away_ring_hom i) := by
  intro x
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have htop := Away.adjoin_mk_prod_pow_eq_top (variable_in_degree_one_kahler_differential_scheme_theory i) (Fin 2) X
    adjoin_variables_is_top_kahler_differential_scheme_theory (fun _ ↦ 1) variable_in_degree_one_kahler_differential_scheme_theory
  have hx : x ∈ Algebra.adjoin (homogeneous_submodule_fin2 0) _ := htop ▸ Algebra.mem_top
  change x ∈ (poly_to_away_ring_hom i).range
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, independent_2, hai, _, rfl⟩ := hy
    rw [away_mk_of_monomial i (i + 1) hij a independent_2 hai]
    exact ⟨Polynomial.X ^ independent_2 (i + 1), by simp [poly_to_away_ring_hom]⟩
  | algebraMap r =>
    rw [constant_coeff_recovers_rational r]
    exact ⟨Polynomial.C ((r : MvPolynomial (Fin 2) ℚ).coeff 0), by simp [poly_to_away_ring_hom, rational_to_away_ring_hom]⟩
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

private noncomputable def poly_away_ring_equiv (i : Fin 2) : Polynomial ℚ ≃+* Away homogeneous_submodule_fin2 (X i) :=
  RingEquiv.ofBijective (poly_to_away_ring_hom i) ⟨poly_to_away_injective i, poly_to_away_surjective i⟩

private noncomputable def away_to_function_field_ring_hom (i : Fin 2) :
    Away homogeneous_submodule_fin2 (X i) →+* proj_scheme.functionField :=
  haveI := all_chambers_nonempty i
  (proj_scheme.germToFunctionField (basic_open_of_variable i)).hom.comp
    (Proj.awayToSection homogeneous_submodule_fin2 (X i)).hom

private lemma equals_composed_map : function_field_element_from_localization = away_to_function_field_ring_hom 0 (away_transition_element 0 1) := rfl

private lemma affine_open_from_spec_mem {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma away_nontrivial {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away homogeneous_submodule_fin2 f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma basic_open_X0X1_nonempty_kahler_differential_scheme_theory_2 : Nonempty (Proj.basicOpen homogeneous_submodule_fin2 (X 0 * X 1)) := by
  have hf := SetLike.mul_mem_graded (variable_in_degree_one_kahler_differential_scheme_theory 0) (variable_in_degree_one_kahler_differential_scheme_theory 1)
  have := away_nontrivial (mul_ne_zero (X_ne_zero (R := ℚ) (0 : Fin 2)) (X_ne_zero 1))
  have hU := Proj.isAffineOpen_basicOpen homogeneous_submodule_fin2 _ hf (by norm_num)
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away homogeneous_submodule_fin2 (X 0 * X 1))) := inferInstance
  exact ⟨⟨_, affine_open_from_spec_mem hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway homogeneous_submodule_fin2 _ hf (by norm_num)).inv.hom q)⟩⟩

private lemma factorization_implies_isUnit_germ (i : Fin 2)
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ homogeneous_submodule_fin2 1) (hx : X 0 * X 1 = X i * g)
    (a : Away homogeneous_submodule_fin2 (X i)) :
    haveI := basic_open_X0X1_nonempty_kahler_differential_scheme_theory_2
    away_to_function_field_ring_hom i a = proj_scheme.germToFunctionField (Proj.basicOpen homogeneous_submodule_fin2 (X 0 * X 1))
      (Proj.awayToSection homogeneous_submodule_fin2 (X 0 * X 1) (awayMap homogeneous_submodule_fin2 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection homogeneous_submodule_fin2 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [away_to_function_field_ring_hom, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma away_map_product_is_one :
    awayMap homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory 1) (x := X 0 * X 1) rfl (away_transition_element 0 1) *
      awayMap homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory 0) (x := X 0 * X 1) (mul_comm _ _)
        (away_transition_element 1 0) = 1 := by
  apply val_injective
  rw [val_mul, away_transition_element, away_transition_element, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma inverse_equals_ratio : function_field_element_from_localization⁻¹ = away_to_function_field_ring_hom 1 (away_transition_element 1 0) := by
  have := basic_open_X0X1_nonempty_kahler_differential_scheme_theory_2
  rw [equals_composed_map]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [factorization_implies_isUnit_germ 0 (variable_in_degree_one_kahler_differential_scheme_theory 1) rfl,
    factorization_implies_isUnit_germ 1 (variable_in_degree_one_kahler_differential_scheme_theory 0) (mul_comm _ _), ← map_mul, ← map_mul,
    away_map_product_is_one, map_one, map_one]

private lemma recursive_ratio_identity (b : Fin 2) :
    away_to_function_field_ring_hom b (away_transition_element b (b + 1)) = coordinate_pair (b + 1) / coordinate_pair b := by
  fin_cases b
  · change away_to_function_field_ring_hom 0 (away_transition_element 0 1) = coordinate_pair 1 / coordinate_pair 0
    simp [coordinate_pair, equals_composed_map]
  · change away_to_function_field_ring_hom 1 (away_transition_element 1 0) = coordinate_pair 0 / coordinate_pair 1
    simp [coordinate_pair, ← inverse_equals_ratio]

theorem local_ring_iso_to_rat_poly_kahler_differential_scheme_theory_3 : local_ring_iso_to_rat_poly_kahler_differential_scheme_theory_2 := by
  intro b
  have := all_chambers_nonempty b
  let iso := Proj.basicOpenIsoAway homogeneous_submodule_fin2 (X b) (variable_in_degree_one_kahler_differential_scheme_theory b) one_pos
  refine ⟨iso.commRingCatIsoToRingEquiv.symm.trans (poly_away_ring_equiv b).symm, fun x hx ↦ ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := proj_scheme) hx, ← recursive_ratio_identity]
  simp only [RingEquiv.symm_trans_apply, RingEquiv.symm_symm, poly_away_ring_equiv,
    RingEquiv.ofBijective_apply, poly_to_away_ring_hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rfl

end

end bounded_height_framework.V.extended_scheme_height_properties
