import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

namespace bilinear_form_shift_operator

private lemma q_param_norm_formula (x : ℝ) : ‖e_anticommutation x‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e_anticommutation, h, Complex.norm_exp_ofReal_mul_I]

private lemma computable_function_family_norm_bound {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (y : ι → ℝ)
    {f : (ι → ℝ) → ℂ} {β : ℝ} (hb : ∀ x, ‖f x‖ ≤ β) (p : ι → ℝ) : ‖periodicity_data_structure E y f p‖ ≤ β := by
  rw [periodicity_data_structure, norm_mul, q_param_norm_formula, one_mul]
  exact hb _

private lemma complexification_scalar_matrix_eq_smul {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) (t : ℝ)
    (w : ι → ℝ) : cons_bit J (t : ℂ) w = t • w := by
  simp [cons_bit]

theorem index_type_option_implies_zero_count_bound : index_type_option → coeff_map_ideal_image := by
  intro hA2 ι _ _ E J f β q w hf hb hs hz t
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => periodicity_data_structure E (q + (⌊t⌋ : ℝ) • w) f (cons_bit J z w) *
      Complex.exp ((Real.pi * ‖z‖ ^ 2 * squared_norm_vector E J w / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have h_exists_f_2 : Differentiable ℂ F := hF ▸ hf.zero_adjoined_range (q + (⌊t⌋ : ℝ) • w) w
  have h_norm_bound_4 : ∀ z, ‖F z‖ ≤ β * Real.exp (Real.pi * ‖z‖ ^ 2 * squared_norm_vector E J w / 2) := by
    intro z
    rw [hF, norm_mul, Complex.norm_exp_ofReal]
    exact mul_le_mul_of_nonneg_right (computable_function_family_norm_bound E _ hb _) (Real.exp_pos _).le
  have hF0 : ∀ j : ℤ, F j = 0 := by
    intro j
    have hc : cons_bit J ((j : ℤ) : ℂ) w = (j : ℝ) • w := by
      rw [← complexification_scalar_matrix_eq_smul J (j : ℝ) w]; norm_cast
    have hp : (j : ℝ) • w + (q + (⌊t⌋ : ℝ) • w) = q + (((j + ⌊t⌋ : ℤ) : ℝ)) • w := by
      push_cast; rw [add_smul]; abel
    rw [hF]
    simp only [hc, periodicity_data_structure, hp, hz, mul_zero, zero_mul]
  have key := hA2 F β (squared_norm_vector E J w) hs h_exists_f_2 h_norm_bound_4 hF0 (Int.fract t) (Int.fract_nonneg t)
    (Int.fract_lt_one t).le
  have chi_in_weighted_set : ‖F ((Int.fract t : ℝ) : ℂ)‖ =
      ‖f (q + t • w)‖ * Real.exp (Real.pi * Int.fract t ^ 2 * squared_norm_vector E J w / 2) := by
    have hp : Int.fract t • w + (q + (⌊t⌋ : ℝ) • w) = q + t • w := by
      rw [add_left_comm, ← add_smul, Int.fract_add_floor]
    rw [hF]
    simp only [complexification_scalar_matrix_eq_smul, periodicity_data_structure, hp, norm_mul, q_param_norm_formula, one_mul, Complex.norm_exp_ofReal,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [chi_in_weighted_set] at key
  exact le_of_mul_le_mul_right key (Real.exp_pos _)

end bilinear_form_shift_operator
