module
public import Proofs.kahler_differential_scheme_2
public import Proofs.proj_basic_open_nonempty
public import Proofs.projective_chamber_cover
public import Proofs.distinguished_localization
public import Proofs.two_var_rational_field

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry V_structure

attribute [-instance] V_structure.charZero_instance_V_K

private lemma exterior_power_scalar_commute {k K : Type} [Field k] [Field K] [Algebra k K] (c : K)
    (v : Ω[K⁄k]) :
    c • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => v) =
      exteriorPower.ιMulti K 1 (fun _ : Fin 1 => c • v) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]

private lemma kaehler_diff_scale_t_t_minus_one {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (height_eq_one_when_in_ring : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (1 : K) • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [exterior_power_scalar_commute, exterior_power_scalar_commute, smul_smul, mul_inv_cancel₀ (mul_ne_zero ht height_eq_one_when_in_ring)]

private lemma kaehler_diff_scale_t_minus_one {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (height_eq_one_when_in_ring : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      t • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [exterior_power_scalar_commute, exterior_power_scalar_commute, smul_smul, mul_assoc, mul_inv_cancel₀ height_eq_one_when_in_ring, mul_one]

private lemma kaehler_diff_inversion_t {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (height_eq_one_when_in_ring : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (-t⁻¹) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [exterior_power_scalar_commute, exterior_power_scalar_commute, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma kaehler_diff_inversion_t_minus_one {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (height_eq_one_when_in_ring : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      (-1 : K) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [exterior_power_scalar_commute, exterior_power_scalar_commute, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma second_coordinate_minus_one_nonzero : second_coordinate_kahler_differential_scheme_theory - 1 ≠ 0 := by
  intro h
  have h1 : second_coordinate_kahler_differential_scheme_theory = 1 := sub_eq_zero.mp h
  apply kaehler_differential_nonzero_instance
  change KaehlerDifferential.D ℚ instance_kahler_differential_scheme_theory_2.K second_coordinate_kahler_differential_scheme_theory = 0
  rw [h1]
  exact Derivation.map_one_eq_zero _

private lemma aeval_cubic_polynomial {A : Type} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (cubic_polynomial_kahler_differential_scheme_theory.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [cubic_polynomial_kahler_differential_scheme_theory]

private lemma zero_eq_product :
    evaluate_polynomial_at_coordinates 0 = second_coordinate_kahler_differential_scheme_theory * (second_coordinate_kahler_differential_scheme_theory - 1) := by
  refine (aeval_cubic_polynomial (A := instance_kahler_differential_scheme_theory_2.K)
    (fun i => coordinate_pair i / coordinate_pair 0)).trans ?_
  change (1 : instance_kahler_differential_scheme_theory_2.K) / 1 * (second_coordinate_kahler_differential_scheme_theory / 1) * (second_coordinate_kahler_differential_scheme_theory / 1 - 1 / 1) = _
  ring

private lemma one_eq_product :
    evaluate_polynomial_at_coordinates 1 = second_coordinate_kahler_differential_scheme_theory⁻¹ * (1 - second_coordinate_kahler_differential_scheme_theory⁻¹) := by
  have ht : second_coordinate_kahler_differential_scheme_theory ≠ 0 := distinguished_element_nonzero_main_result
  refine (aeval_cubic_polynomial (A := instance_kahler_differential_scheme_theory_2.K)
    (fun i => coordinate_pair i / coordinate_pair 1)).trans ?_
  change (1 : instance_kahler_differential_scheme_theory_2.K) / second_coordinate_kahler_differential_scheme_theory * (second_coordinate_kahler_differential_scheme_theory / second_coordinate_kahler_differential_scheme_theory) *
    (second_coordinate_kahler_differential_scheme_theory / second_coordinate_kahler_differential_scheme_theory - 1 / second_coordinate_kahler_differential_scheme_theory) = _
  rw [div_self ht, one_div, mul_one]

theorem principal_ideal_implies_vanishing_kahler_differential_scheme_theory_3 : principal_ideal_implies_vanishing_kahler_differential_scheme_theory_2 := by
  intro heq i x
  have ht : second_coordinate_kahler_differential_scheme_theory ≠ 0 := distinguished_element_nonzero_main_result
  have height_eq_one_when_in_ring : second_coordinate_kahler_differential_scheme_theory - 1 ≠ 0 := second_coordinate_minus_one_nonzero
  rcases projective_scheme_covered_by_two_chambers x with hx | hx
  · obtain ⟨h, hI, hg⟩ := heq 0
    obtain ⟨s, hs⟩ : formally_rational_at_point (X := proj_scheme) x function_field_element_from_localization :=
      (main_result_holds_3 x).1.1 hx
    have hs' : algebraMap (instance_kahler_differential_scheme_theory_2.X.presheaf.stalk x) instance_kahler_differential_scheme_theory_2.K s =
        second_coordinate_kahler_differential_scheme_theory := hs
    refine ⟨0, hx, affine_open_cover 0, hx, h, hI, ?_⟩
    have hg' : algebraMap (instance_kahler_differential_scheme_theory_2.X.presheaf.stalk x) instance_kahler_differential_scheme_theory_2.K
        (instance_kahler_differential_scheme_theory_2.X.presheaf.germ (affine_open_cover 0).1 x hx h) =
        second_coordinate_kahler_differential_scheme_theory * (second_coordinate_kahler_differential_scheme_theory - 1) := (hg x hx).trans zero_eq_product
    rw [hg', pow_zero, mul_one]
    fin_cases i
    · refine ⟨1, fun _ => 1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_one, hs']
      exact kaehler_diff_scale_t_t_minus_one (k := ℚ) second_coordinate_kahler_differential_scheme_theory ht height_eq_one_when_in_ring
    · refine ⟨1, fun _ => s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hs']
      exact kaehler_diff_scale_t_minus_one (k := ℚ) second_coordinate_kahler_differential_scheme_theory height_eq_one_when_in_ring
  · obtain ⟨h, hI, hg⟩ := heq 1
    obtain ⟨s, hs⟩ : formally_rational_at_point (X := proj_scheme) x function_field_element_from_localization⁻¹ :=
      (main_result_holds_3 x).2.1 hx
    have hs' : algebraMap (instance_kahler_differential_scheme_theory_2.X.presheaf.stalk x) instance_kahler_differential_scheme_theory_2.K s =
        second_coordinate_kahler_differential_scheme_theory⁻¹ := hs
    refine ⟨1, hx, affine_open_cover 1, hx, h, hI, ?_⟩
    have hg' : algebraMap (instance_kahler_differential_scheme_theory_2.X.presheaf.stalk x) instance_kahler_differential_scheme_theory_2.K
        (instance_kahler_differential_scheme_theory_2.X.presheaf.germ (affine_open_cover 1).1 x hx h) =
        second_coordinate_kahler_differential_scheme_theory⁻¹ * (1 - second_coordinate_kahler_differential_scheme_theory⁻¹) := (hg x hx).trans one_eq_product
    rw [hg', pow_zero, mul_one]
    have hns : algebraMap (instance_kahler_differential_scheme_theory_2.X.presheaf.stalk x) instance_kahler_differential_scheme_theory_2.K (-s) =
        -second_coordinate_kahler_differential_scheme_theory⁻¹ :=
      ((algebraMap (instance_kahler_differential_scheme_theory_2.X.presheaf.stalk x) instance_kahler_differential_scheme_theory_2.K).map_neg
        s).trans (congrArg Neg.neg hs')
    fin_cases i
    · refine ⟨1, fun _ => -s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hns, hs']
      exact kaehler_diff_inversion_t (k := ℚ) second_coordinate_kahler_differential_scheme_theory ht height_eq_one_when_in_ring
    · refine ⟨1, fun _ => -1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_neg, map_one, hs']
      exact kaehler_diff_inversion_t_minus_one (k := ℚ) second_coordinate_kahler_differential_scheme_theory ht height_eq_one_when_in_ring

end bounded_height_framework.V.extended_scheme_height_properties
