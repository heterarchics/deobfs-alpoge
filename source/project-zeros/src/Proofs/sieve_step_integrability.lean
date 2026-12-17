module
public import Proofs.unipotent_lattice_error
public import Proofs.step_function_subunit
public import Proofs.step_function_matrix_poly
public import Proofs.infimum_def_properties
public import Proofs.step_range_basis_inequality
public import Proofs.bregman_convexity_bound
public import Proofs.continuous_lub_selection
public import Proofs.height_limit_bound
public import Proofs.lattice_measure_bounds
public import Proofs.step_function_integral
public import Proofs.projection_orth_decomp
public import Proofs.lattice_step_functions
public import Proofs.filtration_step_pairings
public import Proofs.rank_filtration_monotone

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace field_bridge_data
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓)

theorem b_step_integrable (c : step_function_structure_matrix_step_filtration_foundations M) (s : O) (E : ℝ) :
    MeasureTheory.Integrable fun a => B.infimum_def (c.step a) s E := by
  have h := matrix_step_filtration_foundations.filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 c (fun 𝔟 => B.infimum_def 𝔟 s E) (B.infimum_trivial_bot s E)
    (B.infimum_trivial_top s E)
  simpa using h

theorem sieve_step_inequality (c : step_function_structure_matrix_step_filtration_foundations M) {s u : O} (transcendence_basis_implies_intermediate_field_generation : s ≠ u) (hP : s - u ∈ 𝔓) {z : M.F} {R : ℕ}
    (hz : is_step_function_matrix_step_filtration_foundations z R) :
    c.local_energy_density (toF (upper_unipotent_matrix_field_valuation_galois u)) z R - z.step_mean * (c.support_pair (algebraMap O 𝔽 s, 1)).step_mean -
        ∫ a, B.infimum_def (c.step a) s (2 * R) ≤
      B.pair_equiv_fin_mul.b (c.support_pair (algebraMap O 𝔽 s, 1)) (B.pair_equiv_fin_mul.base_point z) := by
  classical
  set p : 𝔽 × 𝔽 := (algebraMap O 𝔽 s, 1) with poly_map_exists
  have hp : p ≠ 0 := by simp [poly_map_exists, Prod.ext_iff]
  have valuation_ring_eq : s - u ≠ 0 := sub_ne_zero.2 transcendence_basis_implies_intermediate_field_generation
  have hw1 : 1 ≤ B.val (s - u) := (B.val_residue_exists (s - u) valuation_ring_eq 1).1 (by simpa using hP)
  set prime_power_norm : ℝ≥0 := (B.val (s - u) : ℝ≥0) with ext_implies_cohomological_dimension_growth_bound
  set w : ℝ := (B.val (s - u) : ℝ) with hw
  have h_ne_zero_3 : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((prime_power_norm : ℝ≥0) : ℝ) = w := by simp [ext_implies_cohomological_dimension_growth_bound, hw]
  have hm : top_val (M.Sub Unit) = 1 := B.sub_unit_trivial
  set y := c.support_pair p with hy
  have reduce_polynomial_identity_to_S : ∀ a, y.step a = (c.step a).support_pair p := fun a => step_function_props.step_eval_eq _ a
  have h_y_exists : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : integral_element_structure M => 𝔟.support_pair p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (reduce_polynomial_identity_to_S a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := B.pair_equiv_fin_mul.base_point (prime_power_norm • z) with quadratic_form_real_part_nonnegativity
  have h_lub_value_zero : B.pair_equiv_fin_mul.lub_value n0 = 0 := (B.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (prime_power_norm • z) 0).2.1
  have hg : (toF (upper_unipotent_matrix_field_valuation_galois u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
  set f : integral_element_structure M → ℝ := fun 𝔟 =>
    𝔟.local_energy_density (toF (upper_unipotent_matrix_field_valuation_galois u)) z R - z.step_mean * 𝔟.rank_in_subset - B.infimum_def 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).local_energy_density (toF (upper_unipotent_matrix_field_valuation_galois u)) z R - if a < 0 then z.step_mean else 0 :=
    matrix_step_filtration_foundations.filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 c (fun 𝔟 => 𝔟.local_energy_density (toF (upper_unipotent_matrix_field_valuation_galois u)) z R)
      (by simp only [matrix_step_filtration_foundations.filtration_step_bounds_pairings.const_step_matrix_action hg hz, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties])
      (by simp only [matrix_step_filtration_foundations.filtration_step_bounds_pairings.const_step_matrix_action hg hz, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm])
  have hI2 := step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_3 y
  have I_cubed_eq_neg_I := B.b_step_integrable c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).local_energy_density (toF (upper_unipotent_matrix_field_valuation_galois u)) z R - if a < 0 then z.step_mean else 0) -
        z.step_mean * (valued_lattice.val (y.step a) - if a < 0 then top_val (M.Sub Unit) else 0) -
          B.infimum_def (c.step a) s (2 * R) := by
    funext a
    rw [reduce_polynomial_identity_to_S a, finite_strict_complete_distance.val_unfold, integral_element_structure.norm_of_eq_step_size _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have left_kernel_of_one_minus_eps : MeasureTheory.Integrable fun a =>
      ((c.step a).local_energy_density (toF (upper_unipotent_matrix_field_valuation_galois u)) z R - if a < 0 then z.step_mean else 0) -
        z.step_mean * (valued_lattice.val (y.step a) - if a < 0 then top_val (M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have h_integral_step : ∫ a, f (c.step a) =
      c.local_energy_density (toF (upper_unipotent_matrix_field_valuation_galois u)) z R - z.step_mean * y.step_mean - ∫ a, B.infimum_def (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub left_kernel_of_one_minus_eps I_cubed_eq_neg_I,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← step_function_structure_entropy_decomposition_determinant.as_integral_orthogonal_pair_lattice_steps]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact left_kernel_of_one_minus_eps.sub I_cubed_eq_neg_I
  have hgint : MeasureTheory.Integrable fun a => B.pair_equiv_fin_mul.T.limit_under_at_top_def (B.pair_equiv_fin_mul.stab_preserved_under ((c.step a).support_pair p)) n0.pt.1 := by
    have h' := matrix_step_filtration_foundations.filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 (r := 0) c (fun 𝔟 => B.pair_equiv_fin_mul.T.limit_under_at_top_def (B.pair_equiv_fin_mul.stab_preserved_under (𝔟.support_pair p)) n0.pt.1)
      (by
        simp only [integral_element_structure.const_eq_set]
        rw [B.pair_equiv_fin_mul.bot_eq_bot]
        exact ring_like_structure_on_relation.height_of_bot_is_zero n0.pt.2)
      (by
        simp only [integral_element_structure.const_eq_set]
        rw [B.pair_equiv_fin_mul.top_equals_T_o, ring_like_structure_on_relation.pure_filter_structure.equals_on_l_elements n0.pt.2]
        exact h_lub_value_zero)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have existence_special_eigenvector : ∀ a, w * f (c.step a) ≤ B.pair_equiv_fin_mul.T.limit_under_at_top_def (B.pair_equiv_fin_mul.stab_preserved_under ((c.step a).support_pair p)) n0.pt.1 :=
    fun a => B.basis_shift_inequality (c.deg a) transcendence_basis_implies_intermediate_field_generation hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, B.pair_equiv_fin_mul.T.limit_under_at_top_def (B.pair_equiv_fin_mul.stab_preserved_under ((c.step a).support_pair p)) n0.pt.1 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint existence_special_eigenvector
  rw [MeasureTheory.integral_const_mul, h_integral_step] at hmono
  have hby : B.pair_equiv_fin_mul.b y n0 = ∫ a, B.pair_equiv_fin_mul.T.limit_under_at_top_def (B.pair_equiv_fin_mul.stab_preserved_under ((c.step a).support_pair p)) n0.pt.1 := by
    rw [B.pair_equiv_fin_mul.b_as_integral_over_steps y h_y_exists n0 h_lub_value_zero]
    simp_rw [reduce_polynomial_identity_to_S]
  rw [← hby] at hmono
  have h_shift_equiv_2 : ∀ n, B.pair_equiv_fin_mul.b y n = B.pair_equiv_fin_mul.b y.is_rat_of n := fun n => by
    have h' := B.pair_equiv_fin_mul.b_scales_linearly 1 (-y.step_mean) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have norm_sq_eq_3 : ∀ (x : M.F) (t : ℝ≥0), B.pair_equiv_fin_mul.base_point (t • x) = B.pair_equiv_fin_mul.base_point (t • x.is_rat_of) := by
    intro x t
    show B.pair_equiv_fin_mul.step_function_map (t • x).is_rat_of = B.pair_equiv_fin_mul.step_function_map (t • x.is_rat_of).is_rat_of
    rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.valuation_idempotent hm]
  have hy0 : y.is_rat_of.step_mean = 0 := step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm y
  have hx0 : (prime_power_norm • z.is_rat_of).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm, mul_zero]
  have integral_valued_implies_bounded_denominator : (1 : ℝ≥0) ≤ prime_power_norm := by rw [ext_implies_cohomological_dimension_growth_bound]; exact_mod_cast hw1
  have h_q_inv_le_j : prime_power_norm⁻¹ ≤ 1 := inv_le_one_of_one_le₀ integral_valued_implies_bounded_denominator
  have eval2_homogeneous_scaling_compatible_embedding_lifting := convex_scalar_mul_bound B.pair_equiv_fin_mul hy0 hx0 h_q_inv_le_j
  have zero_character_bounded_denominator : prime_power_norm ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos integral_valued_implies_bounded_denominator)
  have h_eq_q : prime_power_norm⁻¹ • prime_power_norm • z.is_rat_of = z.is_rat_of := by rw [smul_smul, inv_mul_cancel₀ zero_character_bounded_denominator, one_smul]
  rw [h_eq_q] at eval2_homogeneous_scaling_compatible_embedding_lifting
  have e1 : B.pair_equiv_fin_mul.b y n0 = B.pair_equiv_fin_mul.b y.is_rat_of (B.pair_equiv_fin_mul.base_point (prime_power_norm • z.is_rat_of)) := by
    rw [h_shift_equiv_2, quadratic_form_real_part_nonnegativity, norm_sq_eq_3]
  have e2 : B.pair_equiv_fin_mul.b y (B.pair_equiv_fin_mul.base_point z) = B.pair_equiv_fin_mul.b y.is_rat_of (B.pair_equiv_fin_mul.base_point z.is_rat_of) := by
    rw [h_shift_equiv_2]
    have h' := norm_sq_eq_3 z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have h_inv_norm_eq : ((prime_power_norm⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [h_inv_norm_eq, ← e1] at eval2_homogeneous_scaling_compatible_embedding_lifting
  calc _ = 1 / w * (w * (c.local_energy_density (toF (upper_unipotent_matrix_field_valuation_galois u)) z R - z.step_mean * y.step_mean -
          ∫ a, B.infimum_def (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * B.pair_equiv_fin_mul.b y n0 := by gcongr
    _ ≤ _ := eval2_homogeneous_scaling_compatible_embedding_lifting

end field_bridge_data
end additive_combinatorics_sieve.Field
