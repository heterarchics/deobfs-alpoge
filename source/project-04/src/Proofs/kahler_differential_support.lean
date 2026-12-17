module

public import Proofs.kahler_differential_scheme_2

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry

attribute [-instance] V_structure.charZero_instance_V_K

private lemma mv_polynomial_aeval_discriminant {A : Type*} [CommRing A] [Algebra ℚ A]
    (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (cubic_polynomial_kahler_differential_scheme_theory.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [cubic_polynomial_kahler_differential_scheme_theory]

private lemma zero_eq_product :
    evaluate_polynomial_at_coordinates 0 = second_coordinate_kahler_differential_scheme_theory * (second_coordinate_kahler_differential_scheme_theory - 1) := by
  refine (mv_polynomial_aeval_discriminant (A := instance_kahler_differential_scheme_theory_2.K)
    (fun i => coordinate_pair i / coordinate_pair 0)).trans ?_
  change (1 : instance_kahler_differential_scheme_theory_2.K) / 1 * (second_coordinate_kahler_differential_scheme_theory / 1) * (second_coordinate_kahler_differential_scheme_theory / 1 - 1 / 1) = _
  ring

private lemma residue_hom_torsion_relation (q_exists : principal_ideal_on_two_opens)
    (y : proj_scheme) (hy : y ∈ vanishing_ideal_sheaf_data.support)
    (s : proj_scheme.presheaf.stalk y)
    (hs : algebraMap (proj_scheme.presheaf.stalk y) proj_scheme.functionField s =
      function_field_element_from_localization) :
    (proj_scheme.residue y).hom s * ((proj_scheme.residue y).hom s - 1) = 0 := by
  have eventually_near_zero_2 : y ∈ basic_open_of_variable 0 := (main_result_holds_2 y).1.2 ⟨s, hs⟩
  obtain ⟨h, h_deformation, germ_eq_f⟩ := q_exists 0
  have hh : h ∈ vanishing_ideal_sheaf_data.ideal (affine_open_cover 0) := by
    rw [h_deformation]
    exact Ideal.subset_span rfl
  have house_zero_eq_zero_house_function_and_theta_polynomials := (Scheme.IdealSheafData.mem_support_iff_of_mem
    (U := affine_open_cover 0) eventually_near_zero_2).1 hy
  have norm_sq_eq_4 : ¬ IsUnit (proj_scheme.presheaf.germ (basic_open_of_variable 0) y eventually_near_zero_2 h) :=
    fun hu => (Scheme.mem_zeroLocus_iff _ _ _).1 house_zero_eq_zero_house_function_and_theta_polynomials h hh
      ((Scheme.mem_basicOpen proj_scheme h y eventually_near_zero_2).2 hu)
  have hg : proj_scheme.presheaf.germ (basic_open_of_variable 0) y eventually_near_zero_2 h = s * (s - 1) := by
    apply IsFractionRing.injective (proj_scheme.presheaf.stalk y)
      proj_scheme.functionField
    rw [germ_eq_f, zero_eq_product, map_mul, map_sub, map_one, hs]
    rfl
  rw [← map_one (proj_scheme.residue y).hom, ← map_sub, ← map_mul, ← hg]
  exact (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 norm_sq_eq_4)

theorem principal_ideal_implies_point_outside_support_kahler_differential_scheme_theory_2 : principal_ideal_implies_point_outside_support_kahler_differential_scheme_theory_3 := by
  intro q_exists F _ _ P s x hs hx hx0 hx1 hmem
  have hres : (instance_kahler_differential_scheme_theory_2.X.residue P.pt).hom s *
      ((instance_kahler_differential_scheme_theory_2.X.residue P.pt).hom s - 1) = 0 :=
    residue_hom_torsion_relation q_exists P.pt hmem s hs
  have complex_sign_to_zmod2 := congrArg P.iso hres
  rw [map_mul, map_sub, map_one, hx, map_zero] at complex_sign_to_zmod2
  rcases mul_eq_zero.1 complex_sign_to_zmod2 with h0 | h1
  · exact hx0 h0
  · exact hx1 (sub_eq_zero.1 h1)

end bounded_height_framework.V.extended_scheme_height_properties
