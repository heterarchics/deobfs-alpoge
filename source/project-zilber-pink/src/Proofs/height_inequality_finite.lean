module
public import Proofs.field_conductor_bound
public import Proofs.lattice_height_bound
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_congruence
public import Proofs.step_projection_volume
public import Proofs.filtration_step_pairings
public import Proofs.step_sequence_approximation
public import Proofs.antitone_valuation_integral

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem degree_bound_with_pair {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) {y : M.F} {n : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y n) (V : Finset (OnePoint (algebraic_closure_zmod P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) :
    𝔟.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y n - 𝔟.digit_weighted_with_piecewise_gamma + ∑ x ∈ V, Z.prime_exponent_existence 𝔟 x q ≤
      fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((Z.restrict_basis 𝔟).box_sum_over_finite_set p)) (Z.field_map y) := by
  obtain ⟨hfd, -, -, -⟩ := Z.restrict_basis_properties h
  set g : Matrix (Fin 2) (Fin 2) O := !![0, 1; -1, 0] with g_def
  have hg : g.det = 1 := by simp [g_def, Matrix.det_fin_two]
  have hgx : g.map ι = one_point_matrix_matrix_step_filtration_foundations OnePoint.infty := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g_def, one_point_matrix_matrix_step_filtration_foundations]
  have squared_polynomial_bound : toF g = one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint 𝔽) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g_def, one_point_matrix_matrix_step_filtration_foundations, toF]
  set q' := max q (2 * n) with hq'
  have hG := Z.basis_height_bound_det_one h hg hgx hy (q := q') (le_max_right _ _)
  rw [squared_polynomial_bound] at hG
  classical
  have hB := Z.sum_of_ratios_bound h (insert OnePoint.infty V) q'
  rw [Finset.sum_insert hV] at hB
  have hO : ∑ x ∈ V, Z.prime_exponent_existence 𝔟 x q ≤ ∑ x ∈ V, Z.prime_exponent_existence 𝔟 x q' :=
    Finset.sum_le_sum fun x _ => Z.monotone_scaled_section_coefficient_bounds h x (le_max_left _ _)
  have det_ne_zero_3 : (one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint (algebraic_closure_zmod P))).det ≠ 0 := by
    rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  let D : matrix_step_function_data_structure R 1 :=
    { g := fun _ => one_point_matrix_matrix_step_filtration_foundations OnePoint.infty
      det := fun _ => det_ne_zero_3
      reduced_matrix_construction := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => Z.field_map y
      R := fun _ => n
      int := fun _ => Z.preserves_congruence hy }
  have hD := D.limit_upper_bound_step_submodule_rank_defects hfd hp
  rw [eval_at_pair_k1 D p hp] at hD
  have total_coeff_degree : D.basis_defect_sum (Z.restrict_basis 𝔟) =
      (Z.restrict_basis 𝔟).local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) (Z.field_map y) n - (Z.restrict_basis 𝔟).digit_weighted_with_piecewise_gamma := by
    simp [matrix_step_function_data_structure.basis_defect_sum, D]
  rw [total_coeff_degree] at hD
  linarith

theorem height_inequality_variant (c : step_function_structure_matrix_step_filtration_foundations M) {y : M.F} {n : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y n) (V : Finset (OnePoint (algebraic_closure_zmod P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) :
    c.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y n - c.digit_weighted_with_piecewise_gamma + ∑ x ∈ V, Z.integrated c x q ≤ fin_sum_inclusion (Z.field_map y) (Z.filtration_from_basis c p) := by
  have hg : (one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint 𝔽)).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y n - if a < 0 then y.step_mean else 0 :=
    filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 c (fun 𝔟 => 𝔟.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y n)
      (by rw [filtration_step_bounds_pairings.const_step_matrix_action hg hy, step_integral_minimizer.bottom_valuation_zero])
      (by rw [filtration_step_bounds_pairings.const_step_matrix_action hg hy, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm])
  have hD : MeasureTheory.Integrable fun a => (c.step a).digit_weighted_with_piecewise_gamma := step_approximation_integrability.integrable_cocycle c
  have hO : ∀ x ∈ V, MeasureTheory.Integrable fun a => Z.prime_exponent_existence (c.step a) x q :=
    fun x _ => Z.integrated_integrable c x q
  obtain ⟨hG, hip⟩ := filtration_step_bounds_pairings.pairing_integral_formula_orthogonal_pair_lattice_steps (Z.filtration_from_basis c p) (Z.field_map y)
  have hm : (Z.field_map y).step_mean = y.step_mean := (Z.map_preserves_lattice_configuration_box_element_3 y).1
  have reduce_polynomial_identity_to_S : ∀ a, (Z.filtration_from_basis c p).step a = (Z.restrict_basis (c.step a)).box_sum_over_finite_set p := fun a => by
    simp only [filtration_from_basis, step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, step_function_props.step_eval_eq, field_construction_from_M]
  have existence_special_eigenvector : ∀ a, ((c.step a).local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y n - if a < 0 then y.step_mean else 0) -
      (c.step a).digit_weighted_with_piecewise_gamma + ∑ x ∈ V, Z.prime_exponent_existence (c.step a) x q ≤
      fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((Z.filtration_from_basis c p).step a)) (Z.field_map y) - if a < 0 then (Z.field_map y).step_mean else 0 := by
    intro a
    have h := Z.degree_bound_with_pair (c.deg a) hy V hV q hp
    rw [reduce_polynomial_identity_to_S a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ x ∈ V, Z.prime_exponent_existence (c.step a) x q = ∑ x ∈ V, Z.integrated c x q :=
    MeasureTheory.integral_finsetSum _ hO
  rw [hermitian_trace_form_symmetric]
  calc c.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y n - c.digit_weighted_with_piecewise_gamma + ∑ x ∈ V, Z.integrated c x q
      = ∫ a, (((c.step a).local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y n - if a < 0 then y.step_mean else 0) -
          (c.step a).digit_weighted_with_piecewise_gamma + ∑ x ∈ V, Z.prime_exponent_existence (c.step a) x q) := by
        have e1 := MeasureTheory.integral_add (hF.sub hD) (MeasureTheory.integrable_finsetSum V hO)
        have e2 := MeasureTheory.integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have g_inverse_lipschitz : c.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y n =
            ∫ a, ((c.step a).local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y n - if a < 0 then y.step_mean else 0) := rfl
        have eventually_property_c_at_top : c.digit_weighted_with_piecewise_gamma = ∫ a, (c.step a).digit_weighted_with_piecewise_gamma := rfl
        rw [e1, e2, hsum, g_inverse_lipschitz, eventually_property_c_at_top]
    _ ≤ ∫ a, (fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((Z.filtration_from_basis c p).step a)) (Z.field_map y) - if a < 0 then (Z.field_map y).step_mean else 0) :=
        MeasureTheory.integral_mono ((hF.sub hD).add (MeasureTheory.integrable_finsetSum V hO)) hG existence_special_eigenvector
    _ = fin_sum_inclusion (Z.filtration_from_basis c p) (Z.field_map y) := hip.symm

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
