import Proofs.lattice_congruence_quadratic
import Proofs.computable_function_closure

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix

open NumberField Height Module multivariable_power_series_bounds

variable {g N M : ℕ}

theorem height_bound_from_period_matrix_condition (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (hC : theta_nonvanishing_matrix_quadratic_forms_4) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ) l χ u w (α β : ℂ),
      symmetric_positive_definite_imaginary Ω → covering_condition_matrix_quadratic_forms_2 χ → α ≠ 0 → auxiliary_finset N M (scaled_lattice_vector_matrix_quadratic_forms_2 M l) χ (truncation_submodule Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      auxiliary_finset N M (scaled_lattice_vector_matrix_quadratic_forms_2 M l) χ (truncation_submodule Ω) ∘ .inr ∘ .inr = β • (i ∘ w) → logHeight u ≤ logHeight w + c * finrank ℚ L) :
    height_comparison_bound_matrix_quadratic_forms_2 g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, kappa_witness_2, hy⟩ := z.polarization_condition_dual_rational_subgroup
  obtain ⟨χ, m, n⟩ := exists_character_nonvanishing_mod_M hP hC hM h₄ z.symm_implies
  have sc_nnreal (b) : gaussian_lattice_product z.Ω (scaled_base_point b) = κ * z.i (z.y b) := congrFun hy b
  have derivation_ideal_power (b) : truncation_submodule z.Ω (scaled_base_point b) none = κ * z.i (z.y b) := (hP g _ z.symm_implies _).1.trans (sc_nnreal b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [sc_nnreal, o, map_zero, mul_zero])
  have norm_quotient_bound : four_times_four_pow_g g ≠ 0 := by
    unfold four_times_four_pow_g
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * four_times_four_pow_g g + 1)) (fun x => (w ^ four_times_four_pow_g g) x.1 * z.y x.2)
    ((∏ c, gaussian_lattice_product z.Ω (scaled_base_point (χ c))) ^ 4 * κ ^ ((g + 2) * four_times_four_pow_g g + 1)) ((M ^ g * μ) ^ four_times_four_pow_g g * κ) z.symm_implies m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ kappa_witness_2))
    (funext fun b => by simp [auxiliary_finset, derivation_ideal_power, sc_nnreal, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * base_to_add_hom N z.Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M l) I) ^ four_times_four_pow_g g * truncation_submodule z.Ω (scaled_base_point b) none = _
      simp only [hw, derivation_ideal_power, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply, map_pow, mul_pow]
      ring)
  have residual_vector := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ four_times_four_pow_g g) x.1 * z.y x.2) ≤ four_times_four_pow_g g * logHeight w + logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ four_times_four_pow_g g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using residual_vector
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ four_times_four_pow_g g := Nat.one_le_cast.2 norm_quotient_bound.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem computable_composition_of_three_functions {α : Type} [Primcodable α] {g M R : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => auxiliary_total_count (g x) (M x) (R x) := by
  unfold auxiliary_total_count exponential_bound_parameter aux_bound_g aux_power_bound_g_M_R linear_times_four_times_four_pow_g_plus_one four_times_four_pow_g
  fun_prop

end matrix_quadratic_forms
