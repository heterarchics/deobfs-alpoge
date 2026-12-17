module
public import Proofs.gaussian_theta_subfield

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

def half_indicator_diag (g : ℕ) (p : upper_triangle_indices g) : ℝ := if p.1.1 = p.1.2 then 1 / 2 else 0

def fourier_exponent_map (v : ℝ × (upper_triangle_indices g → ℝ)) : extended_domain_as_option g → ℂ :=
  fun t => t.elim (exp (v.1 * I)) fun p => v.2 p + half_indicator_diag g p * I

theorem fourier_exponent_in_space (v : ℝ × (upper_triangle_indices g → ℝ)) : fourier_exponent_map v ∈ invertible_matrix_opens g := by
  change symmetric_positive_definite_complex_matrix (matrix_from_symmetric_function fun p => fourier_exponent_map v (some p))
  refine ⟨symmetric_matrix_construction_is_symmetric _, ?_⟩
  have h1 : (matrix_from_symmetric_function fun p => fourier_exponent_map v (some p)).map Complex.im = 1 := by
    ext i j
    rw [Matrix.map_apply, matrix_entry_formula_gaussian_theta_transformations_3]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [fourier_exponent_map, half_indicator_diag, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne]
    · simp only [le_refl, dite_true, fourier_exponent_map, half_indicator_diag, Option.elim, ite_true, Matrix.one_apply_eq]
      simp
      norm_num
    · simp [fourier_exponent_map, half_indicator_diag, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne']
  rw [h1]
  exact PosDef.one

def fourier_integrand (M d : ℕ) (m : upper_triangle_indices g → ℤ) (F : localized_ring_gaussian_theta_transformations g) (v : ℝ × (upper_triangle_indices g → ℝ)) : ℂ :=
  smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F (fourier_exponent_map v) * exp (-(d * v.1 * I)) *
    exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + half_indicator_diag g p * I) / (M : ℂ) ^ 2))

private theorem fourier_integrand_continuous (M d : ℕ) (m : upper_triangle_indices g → ℤ) (F : localized_ring_gaussian_theta_transformations g) :
    Continuous (fourier_integrand M d m F) := by
  have hP : Continuous (fourier_exponent_map (g := g)) := by
    refine continuous_pi fun t => ?_
    cases t with
    | none => exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
    | some p => exact (Complex.continuous_ofReal.comp ((continuous_apply p).comp continuous_snd)).add continuous_const
  have hE : Continuous fun v => smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F (fourier_exponent_map v) :=
    (smooth_function_subalgebra_ring_localization_derivation.extend_contDiff F).continuousOn.comp_continuous hP fourier_exponent_in_space
  unfold fourier_integrand
  fun_prop

private theorem fourier_integrand_additive (M d : ℕ) (m : upper_triangle_indices g → ℤ) (F G : localized_ring_gaussian_theta_transformations g) (v) :
    fourier_integrand M d m (F + G) v = fourier_integrand M d m F v + fourier_integrand M d m G v := by
  have h := smooth_function_subalgebra_ring_localization_derivation.extend_coe_x (F + G) ⟨fourier_exponent_map v, fourier_exponent_in_space v⟩
  simp only [fourier_integrand, h, smooth_function_subalgebra_ring_localization_derivation.extend_coe_x F ⟨fourier_exponent_map v, fourier_exponent_in_space v⟩,
    smooth_function_subalgebra_ring_localization_derivation.extend_coe_x G ⟨fourier_exponent_map v, fourier_exponent_in_space v⟩]
  change ((F : invertible_matrix_opens g → ℂ) _ + (G : invertible_matrix_opens g → ℂ) _) * _ * _ = _
  ring

private theorem fourier_integrand_smul (M d : ℕ) (m : upper_triangle_indices g → ℤ) (c : ℂ) (F : localized_ring_gaussian_theta_transformations g) (v) :
    fourier_integrand M d m (c • F) v = c * fourier_integrand M d m F v := by
  have h := smooth_function_subalgebra_ring_localization_derivation.extend_coe_x (c • F) ⟨fourier_exponent_map v, fourier_exponent_in_space v⟩
  simp only [fourier_integrand, h, smooth_function_subalgebra_ring_localization_derivation.extend_coe_x F ⟨fourier_exponent_map v, fourier_exponent_in_space v⟩]
  change (c * (F : invertible_matrix_opens g → ℂ) _) * _ * _ = _
  ring

def fourier_transform_linear_map (M d : ℕ) (m : upper_triangle_indices g → ℤ) : localized_ring_gaussian_theta_transformations g →ₗ[ℂ] ℂ where
  toFun F := ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (upper_triangle_indices g)) : ℝ) : ℂ)⁻¹ *
    ∫ v in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : upper_triangle_indices g → ℝ) (fun _ => (M : ℝ) ^ 2),
      fourier_integrand M d m F v
  map_add' F G := by
    have hK : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : upper_triangle_indices g → ℝ) (fun _ => (M : ℝ) ^ 2)) :=
      isCompact_Icc.prod isCompact_Icc
    simp only [fourier_integrand_additive]
    rw [MeasureTheory.integral_add ((fourier_integrand_continuous M d m F).continuousOn.integrableOn_compact hK)
      ((fourier_integrand_continuous M d m G).continuousOn.integrableOn_compact hK), mul_add]
  map_smul' c F := by
    simp only [fourier_integrand_smul, MeasureTheory.integral_const_mul, RingHom.id_apply, smul_eq_mul]
    ring

end bounded_height_framework_2.gaussian_theta_transformations
