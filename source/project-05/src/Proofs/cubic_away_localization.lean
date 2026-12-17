module
public import Proofs.kahler_differential_scheme_3

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

attribute [-instance] V_structure.adjoinRoot_charZero
attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable abbrev cubic_polynomial_x0_x1 : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)

private lemma cubic_polynomial_in_weight_three : cubic_polynomial_x0_x1 ∈ homogeneous_submodule_fin2 (3 • 1) := by
  have h0 := variable_in_degree_one_kahler_differential_scheme_theory 0
  have h1 := variable_in_degree_one_kahler_differential_scheme_theory 1
  have := SetLike.mul_mem_graded (SetLike.mul_mem_graded h0 h1) (Submodule.sub_mem _ h1 h0)
  simpa using this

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

private lemma proj_basic_open_nonempty {f : MvPolynomial (Fin 2) ℚ} {m : ℕ} (hf : f ∈ homogeneous_submodule_fin2 m)
    (hm : 0 < m) (rational_in_zmultiples_implies_zero : f ≠ 0) : Nonempty (Proj.basicOpen homogeneous_submodule_fin2 f) := by
  have := away_nontrivial rational_in_zmultiples_implies_zero
  have hU := Proj.isAffineOpen_basicOpen homogeneous_submodule_fin2 f hf hm
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away homogeneous_submodule_fin2 f)) := inferInstance
  exact ⟨⟨_, affine_open_from_spec_mem hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway homogeneous_submodule_fin2 f hf hm).inv.hom q)⟩⟩

private noncomputable def away_to_function_field_ring_hom (i : Fin 2) :
    Away homogeneous_submodule_fin2 (MvPolynomial.X i) →+* proj_scheme.functionField :=
  haveI : Nonempty (basic_open_of_variable i) := all_chambers_nonempty i
  (proj_scheme.germToFunctionField (basic_open_of_variable i)).hom.comp
    (Proj.awayToSection homogeneous_submodule_fin2 (MvPolynomial.X i)).hom

private noncomputable def away_transition_element (i j : Fin 2) : Away homogeneous_submodule_fin2 (MvPolynomial.X i) :=
  Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) 1 (MvPolynomial.X j)
    (by simpa using variable_in_degree_one_kahler_differential_scheme_theory j)

private noncomputable def away_element_via_cubic (i : Fin 2) : Away homogeneous_submodule_fin2 (MvPolynomial.X i) :=
  Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) 3 cubic_polynomial_x0_x1 cubic_polynomial_in_weight_three

private lemma equals_composed_map : function_field_element_from_localization = away_to_function_field_ring_hom 0 (away_transition_element 0 1) := rfl

private lemma away_unit_element_diagonal_is_one (i : Fin 2) : away_transition_element i i = 1 := by
  apply val_injective
  rw [away_transition_element, Away.val_mk, val_one, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp⟩

private lemma cross_product_identity_lemma (i : Fin 2) :
    away_element_via_cubic i + away_transition_element i 0 * away_transition_element i 1 * away_transition_element i 0 =
      away_transition_element i 0 * away_transition_element i 1 * away_transition_element i 1 := by
  apply val_injective
  simp only [val_add, val_mul, away_element_via_cubic, away_transition_element, Away.val_mk, Localization.mk_mul,
    Localization.add_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma basic_open_X0X1_nonempty_kahler_differential_scheme_theory_2 :
    Nonempty (Proj.basicOpen homogeneous_submodule_fin2 (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
  proj_basic_open_nonempty (SetLike.mul_mem_graded (variable_in_degree_one_kahler_differential_scheme_theory 0) (variable_in_degree_one_kahler_differential_scheme_theory 1))
    (by norm_num) (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))

private lemma factorization_implies_isUnit_germ (i : Fin 2) {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ homogeneous_submodule_fin2 1)
    (hx : MvPolynomial.X 0 * MvPolynomial.X 1 = MvPolynomial.X i * g)
    (a : Away homogeneous_submodule_fin2 (MvPolynomial.X i)) :
    haveI := basic_open_X0X1_nonempty_kahler_differential_scheme_theory_2
    away_to_function_field_ring_hom i a = proj_scheme.germToFunctionField
      (Proj.basicOpen homogeneous_submodule_fin2 (MvPolynomial.X 0 * MvPolynomial.X 1))
      (Proj.awayToSection homogeneous_submodule_fin2 (MvPolynomial.X 0 * MvPolynomial.X 1)
        (awayMap homogeneous_submodule_fin2 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection homogeneous_submodule_fin2 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [away_to_function_field_ring_hom, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma away_map_product_is_one :
    awayMap homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory 1) (x := MvPolynomial.X 0 * MvPolynomial.X 1) rfl
        (away_transition_element 0 1) *
      awayMap homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory 0) (x := MvPolynomial.X 0 * MvPolynomial.X 1)
        (mul_comm _ _) (away_transition_element 1 0) = 1 := by
  apply val_injective
  rw [val_mul, away_transition_element, away_transition_element, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma transition_product_eq_one :
    away_to_function_field_ring_hom 0 (away_transition_element 0 1) * away_to_function_field_ring_hom 1 (away_transition_element 1 0) = 1 := by
  have := basic_open_X0X1_nonempty_kahler_differential_scheme_theory_2
  rw [factorization_implies_isUnit_germ 0 (variable_in_degree_one_kahler_differential_scheme_theory 1) rfl,
    factorization_implies_isUnit_germ 1 (variable_in_degree_one_kahler_differential_scheme_theory 0) (mul_comm _ _), ← map_mul, ← map_mul,
    away_map_product_is_one, map_one, map_one]

private lemma inverse_equals_ratio : function_field_element_from_localization⁻¹ = away_to_function_field_ring_hom 1 (away_transition_element 1 0) := by
  rw [equals_composed_map]
  exact (eq_inv_of_mul_eq_one_right transition_product_eq_one).symm

private lemma aeval_cubic_polynomial (f : Fin 2 → proj_scheme.functionField) :
    @MvPolynomial.aeval ℚ proj_scheme.functionField (Fin 2) _ _ function_field_algebra_structure f
        (cubic_polynomial_kahler_differential_scheme_theory.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  let _ : Algebra ℚ proj_scheme.functionField := function_field_algebra_structure
  simp [cubic_polynomial_kahler_differential_scheme_theory]

private lemma zero_eq_product :
    @Eq proj_scheme.functionField (evaluate_polynomial_at_coordinates 0) (function_field_element_from_localization * (function_field_element_from_localization - 1)) := by
  refine (aeval_cubic_polynomial
    (fun i ↦ coordinate_pair i / coordinate_pair 0)).trans ?_
  simp [coordinate_pair]

private lemma one_eq_product :
    @Eq proj_scheme.functionField (evaluate_polynomial_at_coordinates 1) (function_field_element_from_localization⁻¹ * (1 - function_field_element_from_localization⁻¹)) := by
  have ht : (function_field_element_from_localization : proj_scheme.functionField) ≠ 0 := distinguished_element_nonzero_main_result
  refine (aeval_cubic_polynomial
    (fun i ↦ coordinate_pair i / coordinate_pair 1)).trans ?_
  simp [coordinate_pair, div_self ht]

private lemma transition_zero_eq_zero :
    away_to_function_field_ring_hom 0 (away_element_via_cubic 0) = evaluate_polynomial_at_coordinates 0 := by
  refine Eq.trans ?_ zero_eq_product.symm
  have h := congrArg (away_to_function_field_ring_hom 0) (cross_product_identity_lemma 0)
  simp only [map_add, map_mul, away_unit_element_diagonal_is_one, map_one, ← equals_composed_map] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma transition_one_eq_one :
    away_to_function_field_ring_hom 1 (away_element_via_cubic 1) = evaluate_polynomial_at_coordinates 1 := by
  refine Eq.trans ?_ one_eq_product.symm
  have h := congrArg (away_to_function_field_ring_hom 1) (cross_product_identity_lemma 1)
  simp only [map_add, map_mul, away_unit_element_diagonal_is_one, map_one, ← inverse_equals_ratio] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma transition_eq_all (b : Fin 2) :
    away_to_function_field_ring_hom b (away_element_via_cubic b) = evaluate_polynomial_at_coordinates b := by
  fin_cases b
  exacts [transition_zero_eq_zero, transition_one_eq_one]

private lemma germ_away_to_section_eq_transition (i : Fin 2) (x : proj_scheme)
    (hx : x ∈ basic_open_of_variable i) (a : Away homogeneous_submodule_fin2 (MvPolynomial.X i)) :
    algebraMap (proj_scheme.presheaf.stalk x) proj_scheme.functionField
      (proj_scheme.presheaf.germ (basic_open_of_variable i) x hx
        (Proj.awayToSection homogeneous_submodule_fin2 (MvPolynomial.X i) a)) = away_to_function_field_ring_hom i a := by
  have : Nonempty (basic_open_of_variable i) := all_chambers_nonempty i
  exact Scheme.algebraMap_germ_eq_germToFunctionField (X := proj_scheme) hx _

private def projective_spectrum_coe (x : proj_scheme) : ProjectiveSpectrum homogeneous_submodule_fin2 := x

private instance proj_ideal_is_prime (x : ProjectiveSpectrum homogeneous_submodule_fin2) :
    x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma germ_away_is_unit_iff (i : Fin 2) (x : proj_scheme) (hx : x ∈ basic_open_of_variable i) {n : ℕ}
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ homogeneous_submodule_fin2 (n • 1)) :
    IsUnit (proj_scheme.presheaf.germ (basic_open_of_variable i) x hx
      (Proj.awayToSection homogeneous_submodule_fin2 (MvPolynomial.X i)
        (Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) n g hg))) ↔
      g ∉ (projective_spectrum_coe x).asHomogeneousIdeal := by
  have hxi : MvPolynomial.X i ∈ (projective_spectrum_coe x).asHomogeneousIdeal.toIdeal.primeCompl := hx
  have hs : Proj.stalkIso' homogeneous_submodule_fin2 (projective_spectrum_coe x)
      (proj_scheme.presheaf.germ (basic_open_of_variable i) x hx
        (Proj.awayToSection homogeneous_submodule_fin2 (MvPolynomial.X i)
          (Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) n g hg))) =
      mapId homogeneous_submodule_fin2 (Submonoid.powers_le.mpr hxi)
        (Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) n g hg) :=
    Proj.stalkIso'_germ homogeneous_submodule_fin2 _ (projective_spectrum_coe x) hx _
  have h2 : (mapId homogeneous_submodule_fin2 (Submonoid.powers_le.mpr hxi)
        (Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) n g hg)).val =
      IsLocalization.mk' (Localization.AtPrime (projective_spectrum_coe x).asHomogeneousIdeal.toIdeal) g
        (⟨MvPolynomial.X i ^ n, Submonoid.pow_mem _ hxi n⟩ :
          (projective_spectrum_coe x).asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  have boolean_component_weight : IsUnit (mapId homogeneous_submodule_fin2 (Submonoid.powers_le.mpr hxi)
        (Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) n g hg)) ↔
      g ∉ (projective_spectrum_coe x).asHomogeneousIdeal := by
    rw [← isUnit_iff_isUnit_val, h2, IsLocalization.AtPrime.isUnit_mk'_iff]
    exact Iff.rfl
  refine (MulEquiv.isUnit_map (Proj.stalkIso' homogeneous_submodule_fin2 (projective_spectrum_coe x))).symm.trans ?_
  convert boolean_component_weight using 2

private lemma mem_iff_germ_in_homogeneous_ideal (x : proj_scheme) :
    x ∈ (zero_locus_closed_set : Set proj_scheme) ↔ cubic_polynomial_x0_x1 ∈ (projective_spectrum_coe x).asHomogeneousIdeal :=
  (ProjectiveSpectrum.mem_zeroLocus homogeneous_submodule_fin2 (projective_spectrum_coe x) {cubic_polynomial_x0_x1}).trans
    Set.singleton_subset_iff

private lemma zero_locus_and_radical_conditions (b : Fin 2) (h : Γ(proj_scheme, basic_open_of_variable b))
    (delta_bound_hypothesis : (Ideal.span {h}).IsRadical)
    (complex_sign_to_zmod2 : ∀ (x : proj_scheme) (hx : x ∈ basic_open_of_variable b),
      algebraMap _ proj_scheme.functionField
          (proj_scheme.presheaf.germ (basic_open_of_variable b) x hx h) =
        evaluate_polynomial_at_coordinates b) :
    (affine_open_cover b).2.fromSpec ⁻¹' (zero_locus_closed_set : Set proj_scheme) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : proj_scheme) (hx : x ∈ basic_open_of_variable b),
        algebraMap _ proj_scheme.functionField
            (proj_scheme.presheaf.germ (basic_open_of_variable b) x hx h) =
          evaluate_polynomial_at_coordinates b := by
  refine ⟨?_, delta_bound_hypothesis, complex_sign_to_zmod2⟩
  ext q
  have hU : IsAffineOpen (basic_open_of_variable b) := (affine_open_cover b).2
  have hx : hU.fromSpec q ∈ basic_open_of_variable b := affine_open_from_spec_mem hU q
  have germ_eq_f : proj_scheme.presheaf.germ (basic_open_of_variable b) _ hx h =
      proj_scheme.presheaf.germ (basic_open_of_variable b) _ hx
        (Proj.awayToSection homogeneous_submodule_fin2 (MvPolynomial.X b) (away_element_via_cubic b)) := by
    apply IsFractionRing.injective (proj_scheme.presheaf.stalk _) proj_scheme.functionField
    rw [complex_sign_to_zmod2, germ_away_to_section_eq_transition]
    exact (transition_eq_all b).symm
  have hb : hU.fromSpec q ∈ proj_scheme.basicOpen h ↔ h ∉ q.asIdeal := by
    have e := congrArg (fun V : (Spec Γ(proj_scheme, basic_open_of_variable b)).Opens ↦ q ∈ V)
      (hU.fromSpec_preimage_basicOpen h)
    exact (iff_of_eq e).trans (PrimeSpectrum.mem_basicOpen _ _)
  have hA := (germ_away_is_unit_iff b _ hx cubic_polynomial_in_weight_three).not_left.symm
  have hG := (iff_of_eq (congrArg (fun z ↦ ¬ IsUnit z) germ_eq_f)).symm
  have hT : hU.fromSpec q ∈ (zero_locus_closed_set : Set proj_scheme) ↔ h ∈ q.asIdeal :=
    (mem_iff_germ_in_homogeneous_ideal _).trans (hA.trans (hG.trans
      ((Scheme.mem_basicOpen _ _ _ hx).not.symm.trans (hb.not.trans not_not))))
  exact hT.trans ((PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff).symm

private lemma span_X_X_minus_one_is_radical :
    (Ideal.span {(Polynomial.X * (Polynomial.X - 1) : Polynomial ℚ)}).IsRadical := by
  refine isRadical_iff_span_singleton.mp (Polynomial.Separable.squarefree ?_).isRadical
  refine Polynomial.separable_X.mul (by simpa using Polynomial.separable_X_sub_C (x := (1 : ℚ)))
    ?_
  simpa using Polynomial.isCoprime_X_sub_C_of_isUnit_sub (R := ℚ) (a := 0) (b := 1)
    (isUnit_iff_ne_zero.mpr (by norm_num))

private lemma radical_preserved_under_ring_iso {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {p : S}
    (hp : (Ideal.span {p}).IsRadical) : (Ideal.span {e.symm p}).IsRadical := by
  have h1 := Ideal.IsRadical.comap (f := e) hp
  rwa [← Ideal.map_symm, Ideal.map_span, Set.image_singleton] at h1

theorem implies_principal_ideal_on_two_opens_holds : implies_principal_ideal_on_two_opens := by
  intro coefficients_realizable_as_mvpolynomials
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := coefficients_realizable_as_mvpolynomials 0
    refine ⟨e.symm (Polynomial.X * (Polynomial.X - 1)), zero_locus_and_radical_conditions 0 _
      (radical_preserved_under_ring_iso e span_X_X_minus_one_is_radical) fun x hx ↦ ?_⟩
    refine Eq.trans ?_ zero_eq_product.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [coordinate_pair]
  · obtain ⟨e, he⟩ := coefficients_realizable_as_mvpolynomials 1
    refine ⟨e.symm (Polynomial.X * (1 - Polynomial.X)), zero_locus_and_radical_conditions 1 _
      (radical_preserved_under_ring_iso e ?_) fun x hx ↦ ?_⟩
    · rw [show (Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ) =
          -(Polynomial.X * (Polynomial.X - 1)) by ring, Ideal.span_singleton_neg]
      exact span_X_X_minus_one_is_radical
    refine Eq.trans ?_ one_eq_product.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [coordinate_pair]

end bounded_height_framework.V.extended_scheme_height_properties
