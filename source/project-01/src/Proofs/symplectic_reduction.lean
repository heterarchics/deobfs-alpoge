import Proofs.reduced_triangular_bound
import Proofs.block_matrix_construction
import Proofs.symplectic_integer_matrix
import Proofs.theta_frame_nonvanishing
import Proofs.symplectic_action_blocks
import Proofs.cholesky_quadratic_forms

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.N
open bounded_height_framework_2.gaussian_theta_transformations Matrix Complex

variable {g : ℕ}

theorem corner_pair {ν : Matrix (Fin g) (Fin g) ℝ} (d : Fin g → ℝ) (h1 : ∀ i, ν i i = 1) (h2 : ∀ i j, j < i → ν i j = 0)
    {i : Fin g} (hi : (i : ℕ) = 0) : (νᵀ * diagonal d * ν) i i = d i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [h1]
  · intro k _ hk
    rw [h2 k i (Fin.lt_def.2 (by have := Fin.val_ne_of_ne hk; omega)), mul_zero]
  · simp

theorem unit_existence_for_update (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) : ∃ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ τ : valuation_ring_structure g, fractional_linear_transformation γ τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  refine ⟨fromBlocks 1 B 0 1, ?_, fun τ => ?_⟩
  · rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, hB.eq]
    simp
  · simp [fractional_linear_transformation, upper_block_linear_action, lower_block_linear_action]

theorem membership_implies_reduction (τ : valuation_ring_structure g) (hτ : τ ∈ symm_implies g) : ∃ γ : multiplicative_submultiplicative g, reduced_triangular_form_membership (H_det_one γ.1 τ) := by
  have hA := symplectic_action_well_definedness_instance g
  obtain ⟨γ₀, m₀, hmax⟩ := symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_3 g τ hτ
  have s₀ := (hA γ₀ m₀ τ hτ).2.1
  obtain ⟨U, hU, ν, d, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, commutator_prop_imp, h_exponential_bound, h_mul_le_14⟩ := iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.lll_decomposition_exists_lattice_reduction_congruence_2 g _ s₀.2
  obtain ⟨γ₁, m₁, e₁⟩ := iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.witt_vector_has_unit_coefficient g U hU
  have m₁' := mul_mem m₁ m₀
  have s₁ := (hA _ m₁' τ hτ).2.1
  obtain ⟨γ₂, m₂, e₂⟩ := unit_existence_for_update (Matrix.of fun i j => -round (fractional_linear_transformation (γ₁ * γ₀) τ i j).re)
    (Matrix.IsSymm.ext fun i j => by simp only [Matrix.of_apply, s₁.1.apply i j])
  have m₂' := mul_mem m₂ m₁'
  have s₂ := (hA _ m₂' τ hτ).2.1
  have f₂ := ((hA _ m₁' τ hτ).2.2 γ₂ m₂).trans (e₂ _)
  have i₂ : (fractional_linear_transformation (γ₂ * (γ₁ * γ₀)) τ).map im = iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.congr U ((fractional_linear_transformation γ₀ τ).map im) := by
    have f₁ : fractional_linear_transformation (γ₁ * γ₀) τ = _ := ((hA _ m₀ τ hτ).2.2 γ₁ m₁).trans (e₁ _)
    ext i j
    rw [f₂, Matrix.map_apply, Matrix.add_apply, add_im, Matrix.map_apply, intCast_im, add_zero, f₁]
    simp [iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.congr, Matrix.mul_apply, im_sum]
  have r₂ : ∀ i j, |(fractional_linear_transformation (γ₂ * (γ₁ * γ₀)) τ i j).re| ≤ 1 / 2 := fun i j => by
    rw [f₂, Matrix.add_apply, add_re, Matrix.map_apply, intCast_re, Matrix.of_apply, Int.cast_neg, ← sub_eq_add_neg]
    exact abs_sub_round _
  refine ⟨⟨_, m₂'⟩, s₂, r₂, ν, d, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, commutator_prop_imp, h_exponential_bound, fun i hi => ?_, i₂.trans h_mul_le_14⟩
  obtain ⟨g, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by have := i.2; omega⟩
  obtain rfl : i = 0 := Fin.ext hi
  obtain ⟨γ₃, m₃, e₃⟩ := iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.symplectic_schur_complement_action_lattice_reduction_congruence_2 g
  have h1 := symplectic_transform_det_identity m₃ s₂
  rw [show (matrix_lower_left_times_tau_plus_lower_right γ₃ (fractional_linear_transformation (γ₂ * (γ₁ * γ₀)) τ)).det = _ from (e₃ _).1] at h1
  have h2 := hmax _ (mul_mem m₃ m₂')
  rw [(hA _ m₂' τ hτ).2.2 γ₃ m₃] at h2
  have h3 : ((fractional_linear_transformation (γ₂ * (γ₁ * γ₀)) τ).map im).det = ((fractional_linear_transformation γ₀ τ).map im).det := by
    have hd : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := (Int.cast_det U).symm
    have hu : (U.det : ℝ) * U.det = 1 := by exact_mod_cast Int.isUnit_mul_self hU
    rw [i₂, iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2.congr, det_mul, det_mul, det_transpose, hd, mul_right_comm, hu, one_mul]
  have h4 := s₂.2.det_pos
  have h5 : d 0 = (fractional_linear_transformation (γ₂ * (γ₁ * γ₀)) τ 0 0).im :=
    (corner_pair d aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay rfl).symm.trans (congrFun (congrFun (i₂.trans h_mul_le_14) 0) 0).symm
  have reduction_coordinate_height_dichotomy := abs_le.1 (r₂ 0 0)
  have h7 := commutator_prop_imp 0
  rw [← h3] at h2
  change ((symplectic_action γ₃ _).map im).det ≤ _ at h2
  rw [Complex.sq_norm, normSq_apply, ← h5] at h1
  generalize (fractional_linear_transformation (γ₂ * (γ₁ * γ₀)) τ 0 0).re = x at h1 reduction_coordinate_height_dichotomy
  have z_sub_x_ne_zero : 1 ≤ x * x + d 0 * d 0 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right h2 (add_nonneg (mul_self_nonneg x) (mul_self_nonneg (d 0)))
    nlinarith
  nlinarith

theorem valuation_bound_by_inverse {τ : valuation_ring_structure g} (h : reduced_triangular_form_membership τ) : hermite_reduction_conditions (1 / subgroup_map g) τ := by
  obtain ⟨hs, hr, ν, d, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, commutator_prop_imp, h_exponential_bound, ring_int_embedding, h_mul_le_14⟩ := h
  obtain ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.satisfies_cholesky_decomposition.cholesky_decomposition_bounds ⟨ν, d, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, commutator_prop_imp, h_exponential_bound, h_mul_le_14⟩
  have e : 1 / (subgroup_map g : ℝ) = 1 / (bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.bounding_constant_formula g : ℝ) / 2 := by
    rw [show subgroup_map g = 2 * bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.bounding_constant_formula g from rfl]; push_cast; ring
  have hp : (0 : ℝ) ≤ 1 / (bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.bounding_constant_formula g : ℝ) := by positivity
  rw [e]
  generalize 1 / (bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.bounding_constant_formula g : ℝ) = c at box_power box_scalar_multiple card_le_two_pow_threshold hp
  simp only [Matrix.map_apply] at box_power box_scalar_multiple card_le_two_pow_threshold
  refine ⟨hs, fun i => ?_, fun i j => ?_, fun m => ?_, hr⟩
  · have h0 : (τ ⟨0, i.pos⟩ ⟨0, i.pos⟩).im = d ⟨0, i.pos⟩ :=
      (congrFun (congrFun h_mul_le_14 _) _).trans (corner_pair d aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay rfl)
    have := box_scalar_multiple ⟨0, i.pos⟩ i (Nat.zero_le _)
    nlinarith [ring_int_embedding ⟨0, i.pos⟩ rfl]
  · nlinarith [card_le_two_pow_threshold i j, mul_nonneg hp (abs_nonneg (τ i j).im)]
  · have h0 : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hs.2.diag_pos (i := i)).le (sq_nonneg _)
    nlinarith [box_power m, mul_nonneg hp h0]

theorem reduction_main_conjunction_holds_siegel_theta_bound_2 : reduction_main_conjunction := fun _ => ⟨membership_implies_reduction, fun _ => valuation_bound_by_inverse⟩

end matrix_quadratic_form_bounds.N
