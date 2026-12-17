module
public import Proofs.kahler_differential_scheme_2

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory

attribute [-instance] V_structure.charZero_instance_V_K

private lemma prime_ideal_factorization_kahler_differential_scheme_theory {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (p : Ideal R) [hprime : p.IsPrime] {h : R} (h0 : h ≠ 0)
    (delta_bound_hypothesis : (Ideal.span {h}).IsRadical) :
    ∃ (n : ℕ) (π : Fin n → R) (J : Finset (Fin n)) (g : R), g ∉ p ∧
      h = (∏ i ∈ J, π i) * g ∧ p = Ideal.span (Set.range π) ∧ p.height = n := by
  by_cases hp : p = ⊥
  · subst hp
    exact ⟨0, Fin.elim0, ∅, h, by simpa using h0, by simp, by simp,
      by simp [Ideal.height_bot]⟩
  obtain ⟨π, hπ'⟩ := Submodule.IsPrincipal.principal p
  have hπ : p = Ideal.span {π} := hπ'
  have hmax : p.IsMaximal := IsPrime.to_maximal_ideal hp
  have bounded_integer_matrix_span : ¬ IsField R := fun hf ↦ by
    let := hf.toField
    exact hp ((Ideal.eq_bot_or_top p).resolve_right hprime.ne_top)
  have h_log_height_sum : p.height = 1 := IsPrincipalIdealRing.height_eq_one_of_isMaximal p bounded_integer_matrix_span
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    exact hp (by rw [hπ]; simp)
  have h_not_unit_2 : ¬ IsUnit π := fun hu ↦
    hprime.ne_top (by rw [hπ]; exact Ideal.span_singleton_eq_top.2 hu)
  have h_deformation : p = Ideal.span (Set.range fun _ : Fin 1 ↦ π) := by
    rw [Set.range_const, hπ]
  by_cases hh : h ∈ p
  · rw [hπ, Ideal.mem_span_singleton] at hh
    obtain ⟨g, rfl⟩ := hh
    refine ⟨1, fun _ ↦ π, Finset.univ, g, ?_, by simp, h_deformation, by simp [h_log_height_sum]⟩
    intro hg
    rw [hπ, Ideal.mem_span_singleton] at hg
    obtain ⟨c, rfl⟩ := hg
    have hc : c ≠ 0 := by
      rintro rfl
      simp at h0
    have hmem : π * c ∈ Ideal.span {π * (π * c)} :=
      delta_bound_hypothesis ⟨2, Ideal.mem_span_singleton.2 ⟨c, by ring⟩⟩
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hmem
    have left_cancellation_x : π * c * (π * d) = π * c * 1 := by linear_combination hd.symm
    exact h_not_unit_2 (isUnit_of_dvd_one ⟨d, (mul_left_cancel₀ (mul_ne_zero pi_ne_zero_2 hc) left_cancellation_x).symm⟩)
  · exact ⟨1, fun _ ↦ π, ∅, h, hh, by simp, h_deformation, by simp [h_log_height_sum]⟩

private lemma basicOpen_iff_not_mem_prime {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) (g : Γ(X, U)) :
    x ∈ X.basicOpen g ↔ g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  rw [Scheme.mem_basicOpen X g x hx]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) _ g

private lemma function_field_ne_one (coefficients_realizable_as_mvpolynomials : local_ring_iso_to_rat_poly_kahler_differential_scheme_theory_2) :
    (function_field_element_from_localization : proj_scheme.functionField) ≠ 1 := by
  obtain ⟨e, he⟩ := coefficients_realizable_as_mvpolynomials 0
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty (basic_open_of_variable 0))
  intro h1
  have hX := he x hx
  have key : proj_scheme.germToFunctionField (basic_open_of_variable 0) (e.symm (Polynomial.X - 1)) =
      proj_scheme.germToFunctionField (basic_open_of_variable 0) 0 := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := proj_scheme) hx, map_sub,
      map_one, map_sub, map_one, map_sub, map_one, hX, map_zero]
    simp [coordinate_pair, h1]
  have h2 := Scheme.germToFunctionField_injective proj_scheme (basic_open_of_variable 0) key
  rw [map_eq_zero_iff _ e.symm.injective] at h2
  exact Polynomial.X_sub_C_ne_zero (1 : ℚ) (by simpa using h2)

private lemma aeval_two_var_polynomial {A : Type*} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
          MvPolynomial (Fin 2) ℚ) = f 0 * f 1 * (f 1 - f 0) := by
  simp

private lemma nonzero_kahler_differential_scheme_theory (coefficients_realizable_as_mvpolynomials : local_ring_iso_to_rat_poly_kahler_differential_scheme_theory_2) (b : Fin 2) :
    evaluate_polynomial_at_coordinates b ≠ 0 := by
  have height_of_finite_family_nonneg : (function_field_element_from_localization : proj_scheme.functionField) ≠ 0 := distinguished_element_nonzero_main_result
  have height_eq_one_when_in_ring := function_field_ne_one coefficients_realizable_as_mvpolynomials
  have exp_nilpotent_intertiner : evaluate_polynomial_at_coordinates b = coordinate_pair 0 / coordinate_pair b *
      (coordinate_pair 1 / coordinate_pair b) *
        (coordinate_pair 1 / coordinate_pair b - coordinate_pair 0 / coordinate_pair b) := by
    unfold evaluate_polynomial_at_coordinates cubic_polynomial_kahler_differential_scheme_theory
    simp only [map_mul, map_sub, MvPolynomial.map_X]
    exact aeval_two_var_polynomial _
  have h1 : (function_field_element_from_localization : proj_scheme.functionField) * (function_field_element_from_localization - 1) ≠ 0 :=
    mul_ne_zero height_of_finite_family_nonneg (sub_ne_zero.2 height_eq_one_when_in_ring)
  have h2 : (function_field_element_from_localization : proj_scheme.functionField)⁻¹ * (1 - function_field_element_from_localization⁻¹) ≠ 0 :=
    mul_ne_zero (inv_ne_zero height_of_finite_family_nonneg) (sub_ne_zero.2 fun h ↦ height_eq_one_when_in_ring (inv_eq_one.1 h.symm))
  intro hz
  rw [hz] at exp_nilpotent_intertiner
  fin_cases b
  · simp only [coordinate_pair, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_one, one_mul] at exp_nilpotent_intertiner
    exact h1 exp_nilpotent_intertiner.symm
  · simp only [coordinate_pair, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_self height_of_finite_family_nonneg, one_div, mul_one] at exp_nilpotent_intertiner
    exact h2 exp_nilpotent_intertiner.symm

theorem stalk_finite_generation_implication : implies_stalk_finite_gen_chain := by
  intro coefficients_realizable_as_mvpolynomials heq y
  obtain ⟨b, hb⟩ : ∃ b, y ∈ (affine_open_cover b).1 :=
    (projective_scheme_covered_by_two_chambers y).elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩
  obtain ⟨e, -⟩ := coefficients_realizable_as_mvpolynomials b
  obtain ⟨h, h_ideal_vanishes, germ_eq_f⟩ := heq b
  have h0 : h ≠ 0 := by
    rintro rfl
    have := germ_eq_f y hb
    rw [map_zero, map_zero] at this
    exact nonzero_kahler_differential_scheme_theory coefficients_realizable_as_mvpolynomials b this.symm
  have h_bound_39 : IsAffineOpen (affine_open_cover b).1 := (affine_open_cover b).2
  have e' : Γ(proj_scheme, (affine_open_cover b).1) ≃+* Polynomial ℚ := e
  have : IsDomain Γ(proj_scheme, (affine_open_cover b).1) :=
    e'.toMulEquiv.isDomain (Polynomial ℚ)
  have : IsPrincipalIdealRing Γ(proj_scheme, (affine_open_cover b).1) :=
    IsPrincipalIdealRing.of_surjective e'.symm e'.symm.surjective
  let h' : Γ(proj_scheme, (affine_open_cover b).1) := h
  have h_ideal_eq_2 : vanishing_ideal_sheaf_data.ideal (affine_open_cover b) = Ideal.span {h'} := h_ideal_vanishes
  have k_nonneg : h' ≠ 0 := h0
  have delta_bound_hypothesis : (Ideal.span {h'}).IsRadical := by
    rw [← h_ideal_eq_2, vanishing_ideal_sheaf_data, Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  obtain ⟨n, π, J, g, hg, hh, hp, hn⟩ :=
    prime_ideal_factorization_kahler_differential_scheme_theory (h_bound_39.primeIdealOf ⟨y, hb⟩).asIdeal k_nonneg delta_bound_hypothesis
  have hy : y ∈ proj_scheme.basicOpen g := (basicOpen_iff_not_mem_prime h_bound_39 hb g).2 hg
  let res := proj_scheme.presheaf.map (homOfLE (proj_scheme.basicOpen_le g)).op
  let _ : Algebra Γ(proj_scheme, (affine_open_cover b).1) (proj_scheme.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk proj_scheme.presheaf ⟨y, hb⟩
  have hloc := h_bound_39.isLocalization_stalk ⟨y, hb⟩
  have hy' : y ∈ (proj_scheme.affineBasicOpen g).1 := hy
  refine ⟨proj_scheme.affineBasicOpen g, hy', n, fun i ↦ res (π i), J, ⟨?_, ?_⟩, ?_⟩
  · have h_germ_eq : (fun i ↦ proj_scheme.presheaf.germ _ y hy' (res (π i))) =
        algebraMap Γ(proj_scheme, (affine_open_cover b).1) (proj_scheme.presheaf.stalk y) ∘
          π := by
      funext i
      exact proj_scheme.presheaf.germ_res_apply _ _ _ _
    rw [h_germ_eq, Set.range_comp, ← Ideal.map_span, ← hp,
      IsLocalization.AtPrime.map_eq_maximalIdeal]
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height (h_bound_39.primeIdealOf ⟨y, hb⟩).asIdeal
      (proj_scheme.presheaf.stalk y), hn]
    rfl
  · rw [← vanishing_ideal_sheaf_data.map_ideal_basicOpen (affine_open_cover b) g, h_ideal_eq_2, Ideal.map_span,
      Set.image_singleton, hh, map_mul, map_prod]
    exact Ideal.span_singleton_mul_right_unit
      (proj_scheme.toRingedSpace.isUnit_res_basicOpen g) _

end bounded_height_framework.V.extended_scheme_height_properties
