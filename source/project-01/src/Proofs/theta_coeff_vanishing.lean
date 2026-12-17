module
public import Proofs.character_fourier_theta
public import Proofs.theta_transform_degree
public import Proofs.localized_ring_degree_bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

private theorem abs_coeff_bounded_by_norm {m : upper_triangle_indices g → ℤ} (hm : subadditivity_condition_gaussian_theta_transformations m) (p : upper_triangle_indices g) :
    |m p| ≤ diagonal_sum_gaussian_theta_transformations_3 m := by
  have hdiag : ∀ j, 0 ≤ m (diagonal_index_gaussian_theta_transformations j) := fun j => by
    have h := hm (diagonal_index_gaussian_theta_transformations j)
    change 2 * |m (diagonal_index_gaussian_theta_transformations j)| ≤ m (diagonal_index_gaussian_theta_transformations j) + m (diagonal_index_gaussian_theta_transformations j) at h
    linarith [abs_nonneg (m (diagonal_index_gaussian_theta_transformations j)), le_abs_self (m (diagonal_index_gaussian_theta_transformations j))]
  have hle : ∀ j, m (diagonal_index_gaussian_theta_transformations j) ≤ diagonal_sum_gaussian_theta_transformations_3 m := fun j =>
    Finset.single_le_sum (f := fun k => m (diagonal_index_gaussian_theta_transformations k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem bounded_coefficients_finite (D B : ℕ) :
    {q : {q : ℕ × (upper_triangle_indices g → ℤ) | subadditivity_condition_gaussian_theta_transformations q.2} |
      q.1.1 ≤ D ∧ diagonal_sum_gaussian_theta_transformations_3 q.1.2 ≤ B}.Finite := by
  have hfin : (Set.Iic D ×ˢ Set.pi Set.univ fun _ : upper_triangle_indices g => Set.Icc (-(B : ℤ)) B).Finite :=
    (Set.finite_Iic D).prod (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨d, m⟩, hm⟩ ⟨hd, hB⟩
  exact ⟨hd, fun p _ => abs_le.mp ((abs_coeff_bounded_by_norm hm p).trans hB)⟩

private theorem degree_function_additive (m m' : upper_triangle_indices g → ℤ) :
    diagonal_sum_gaussian_theta_transformations_3 (m + m') = diagonal_sum_gaussian_theta_transformations_3 m + diagonal_sum_gaussian_theta_transformations_3 m' := by
  simp [diagonal_sum_gaussian_theta_transformations_3, Finset.sum_add_distrib]

private theorem multiplicativity_in_degree (M d d' : ℕ) (m m' : upper_triangle_indices g → ℤ) (x : extended_domain_as_option g → ℂ) :
    theta_exponential_factor M (d + d') (m + m') x = theta_exponential_factor M d m x * theta_exponential_factor M d' m' x := by
  simp only [theta_exponential_factor, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem vanishing_product_modulus {M : ℕ} (hM : 0 < M) {F G : localized_ring_gaussian_theta_transformations g} (hF : admissible_series_representability ⊤ M F)
    (hG : admissible_series_representability ⊤ M G) {B : ℤ} (h : ∀ d m, diagonal_sum_gaussian_theta_transformations_3 m < B → fourier_transform_linear_map M d m F = 0) :
    ∀ d m, diagonal_sum_gaussian_theta_transformations_3 m < B → fourier_transform_linear_map M d m (F * G) = 0 := by
  intro d₀ m₀ hm₀
  obtain ⟨J, corrected_q_module_map, h_aux_4, lift_to_q_module_via_pi, -, cardinality_bound_3, h_q_module_lift, h_q_6⟩ := hG
  let S : Set (ℕ × (upper_triangle_indices g → ℤ)) := {q | subadditivity_condition_gaussian_theta_transformations q.2}
  have hfin : ∀ D B : ℕ, {i : S × J | i.1.1.1 + corrected_q_module_map i.2 ≤ D ∧ diagonal_sum_gaussian_theta_transformations_3 (i.1.1.2 + h_aux_4 i.2) ≤ B}.Finite := by
    intro D B
    refine ((bounded_coefficients_finite D B).prod (h_q_module_lift D B)).subset ?_
    rintro ⟨q, j⟩ ⟨hd, hB⟩
    have h1 := valid_index_nonneg_degree q.2
    have h2 := valid_index_nonneg_degree (cardinality_bound_3 j)
    rw [degree_function_additive] at hB
    exact ⟨⟨by omega, by linarith⟩, by omega, by linarith⟩
  have hsum : ∀ x : invertible_matrix_opens g,
      HasSum (fun i : S × J => fourier_transform_linear_map M i.1.1.1 i.1.1.2 F * lift_to_q_module_via_pi i.2 *
        theta_exponential_factor M (i.1.1.1 + corrected_q_module_map i.2) (i.1.1.2 + h_aux_4 i.2) x.1) ((F * G).1 x) ∧
      Summable fun i : S × J => ‖fourier_transform_linear_map M i.1.1.1 i.1.1.2 F * lift_to_q_module_via_pi i.2 *
        theta_exponential_factor M (i.1.1.1 + corrected_q_module_map i.2) (i.1.1.2 + h_aux_4 i.2) x.1‖ := by
    intro x
    obtain ⟨h_nonzero_9, hFn⟩ := hF.fourier_series_converges_to_F hM x
    obtain ⟨scaled_denominator_result, h_gap_strict⟩ := h_q_6 x
    have hsupp : Function.support
        (fun q : ℕ × (upper_triangle_indices g → ℤ) => fourier_transform_linear_map M q.1 q.2 F * theta_exponential_factor M q.1 q.2 x.1) ⊆ S := by
      intro q hq
      by_contra q_in_set
      refine hq ?_
      change fourier_transform_linear_map M q.1 q.2 F * theta_exponential_factor M q.1 q.2 x.1 = 0
      rw [hF.fourier_coefficient_vanishes_for_non_admissible hM q.1 q_in_set, zero_mul]
    let main_upper_bound_expression : S → ℂ := fun q => fourier_transform_linear_map M q.1.1 q.1.2 F * theta_exponential_factor M q.1.1 q.1.2 x.1
    let energy_function_graded_submodule_complex_bounds : J → ℂ := fun j => lift_to_q_module_via_pi j * theta_exponential_factor M (corrected_q_module_map j) (h_aux_4 j) x.1
    have h_main_bound_has_sum : HasSum main_upper_bound_expression (F.1 x) := (hasSum_subtype_iff_of_support_subset hsupp).mpr h_nonzero_9
    have summable_main_bound : Summable fun q => ‖main_upper_bound_expression q‖ := hFn.subtype S
    have log_height_bound_2 : ∀ i : S × J, fourier_transform_linear_map M i.1.1.1 i.1.1.2 F * lift_to_q_module_via_pi i.2 *
        theta_exponential_factor M (i.1.1.1 + corrected_q_module_map i.2) (i.1.1.2 + h_aux_4 i.2) x.1 =
        fourier_transform_linear_map M i.1.1.1 i.1.1.2 F * theta_exponential_factor M i.1.1.1 i.1.1.2 x.1 *
          (lift_to_q_module_via_pi i.2 * theta_exponential_factor M (corrected_q_module_map i.2) (h_aux_4 i.2) x.1) := by
      intro i
      rw [multiplicativity_in_degree]
      ring
    have hmul : HasSum (fun i : S × J => fourier_transform_linear_map M i.1.1.1 i.1.1.2 F * theta_exponential_factor M i.1.1.1 i.1.1.2 x.1 *
        (lift_to_q_module_via_pi i.2 * theta_exponential_factor M (corrected_q_module_map i.2) (h_aux_4 i.2) x.1)) (F.1 x * G.1 x) :=
      HasSum.mul (f := main_upper_bound_expression) (g := energy_function_graded_submodule_complex_bounds) h_main_bound_has_sum scaled_denominator_result (summable_mul_of_summable_norm (f := main_upper_bound_expression) (g := energy_function_graded_submodule_complex_bounds) summable_main_bound h_gap_strict)
    have hnorm : Summable fun i : S × J => ‖fourier_transform_linear_map M i.1.1.1 i.1.1.2 F * theta_exponential_factor M i.1.1.1 i.1.1.2 x.1 *
        (lift_to_q_module_via_pi i.2 * theta_exponential_factor M (corrected_q_module_map i.2) (h_aux_4 i.2) x.1)‖ := Summable.mul_norm (f := main_upper_bound_expression) (g := energy_function_graded_submodule_complex_bounds) summable_main_bound h_gap_strict
    have ratio_le_sum_cross : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [log_height_bound_2, ratio_le_sum_cross]
    exact ⟨hmul, hnorm⟩
  rw [fourier_coefficient_extraction (I := S × J) hM (fun i => (i.1.2 : subadditivity_condition_gaussian_theta_transformations i.1.1.2).add (cardinality_bound_3 i.2))
    hfin hsum d₀ m₀]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  split_ifs with hi
  · obtain ⟨-, hm⟩ := hi
    have h2 := valid_index_nonneg_degree (cardinality_bound_3 i.2)
    have pred_trace := degree_function_additive i.1.1.2 (h_aux_4 i.2)
    rw [hm] at pred_trace
    rw [h _ _ (by linarith), zero_mul]
  · rfl

theorem non_degree_coefficients_vanish {M : ℕ} (hM : 0 < M) {F : localized_ring_gaussian_theta_transformations g} {d : ℕ}
    (hF : admissible_series_representability ⊤ M F) (hd : is_polynomial_of_degree d F) {d' : ℕ} (h : d' ≠ d) (m : upper_triangle_indices g → ℤ) :
    fourier_transform_linear_map M d' m F = 0 := by
  obtain ⟨f, hf⟩ := hd
  set c : ℂ := ((d : ℂ) - d') * I with h_c_def
  have existence_special_eigenvector : ∀ v : ℝ × (upper_triangle_indices g → ℝ), fourier_integrand M d' m F v =
      exp (c * v.1) * (f (matrix_from_extended_function (fourier_exponent_map ((0 : ℝ), v.2))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + half_indicator_diag g p * I) / (M : ℂ) ^ 2))) := by
    intro v
    have hx := hf ⟨_, fourier_exponent_in_space v⟩
    have group_morphism_eq_of_hom_eq : smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F (fourier_exponent_map v) = F.1 ⟨fourier_exponent_map v, fourier_exponent_in_space v⟩ :=
      smooth_function_subalgebra_ring_localization_derivation.extend_coe_x F ⟨_, fourier_exponent_in_space v⟩
    have exp_nilpotent_intertiner : exp (c * v.1) = exp (v.1 * I) ^ d * exp (-(d' * v.1 * I)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, h_c_def]
      congr 1
      ring
    rw [fourier_integrand, group_morphism_eq_of_hom_eq, hx, exp_nilpotent_intertiner]
    have hb : matrix_from_extended_function (fourier_exponent_map v) = matrix_from_extended_function (fourier_exponent_map ((0 : ℝ), v.2)) := rfl
    change exp (v.1 * I) ^ d * f (matrix_from_extended_function (fourier_exponent_map v)) * _ * _ = _
    rw [hb]
    ring
  have hθ : ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), exp (c * θ) = 0 := by
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne h.symm)) I_ne_zero
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_exp_mul_complex hc]
    have h1 : exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I ((d : ℤ) - d'), h_c_def]
      congr 1
      push_cast
      ring
    rw [h1]
    simp
  simp only [fourier_transform_linear_map, LinearMap.coe_mk, AddHom.coe_mk]
  refine mul_eq_zero_of_right _ ?_
  simp_rw [existence_special_eigenvector]
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.integral_prod_mul (fun θ : ℝ => exp (c * θ)) (fun X : upper_triangle_indices g → ℝ =>
      f (matrix_from_extended_function (fourier_exponent_map ((0 : ℝ), X))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (X p + half_indicator_diag g p * I) / (M : ℂ) ^ 2))), hθ, zero_mul]

end bounded_height_framework_2.gaussian_theta_transformations
