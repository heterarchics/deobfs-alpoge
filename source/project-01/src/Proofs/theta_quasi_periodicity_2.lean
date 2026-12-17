module
public import Proofs.gaussian_theta_transformations_8

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private lemma bilinear_form_shift_invariance_first_arg (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ)
    (k : Fin g → ℤ) : theta_series_with_shift_gaussian_theta_transformations_2 τ (α + fun j => (k j : ℝ)) β = theta_series_with_shift_gaussian_theta_transformations_2 τ α β := by
  unfold theta_series_with_shift_gaussian_theta_transformations_2
  conv_rhs => rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (n j : ℂ) + (((α + fun j => (k j : ℝ)) j : ℝ) : ℂ)) =
      fun j => (((Equiv.addRight k n) j : ℤ) : ℂ) + (α j : ℂ) := by
    ext j
    simp only [Pi.add_apply, Equiv.coe_addRight, Int.cast_add, ofReal_add, ofReal_intCast]
    ring
  rw [hu]

private lemma bilinear_form_shift_second_arg (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ)
    (k : Fin g → ℤ) : theta_series_with_shift_gaussian_theta_transformations_2 τ α (β + fun j => (k j : ℝ)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (k j : ℝ) : ℝ)) * theta_series_with_shift_gaussian_theta_transformations_2 τ α β := by
  unfold theta_series_with_shift_gaussian_theta_transformations_2
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have psi_single_dot_v_eq_psi_v : ((fun j => (n j : ℂ) + α j) ⬝ᵥ
      fun j => (((β + fun j => (k j : ℝ)) j : ℝ) : ℂ)) =
      ((fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) +
        (((∑ j, n j * k j : ℤ)) : ℂ) + ((α ⬝ᵥ fun j => (k j : ℝ) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.add_apply, ofReal_add, ofReal_intCast, Int.cast_sum, Int.cast_mul,
      ofReal_sum, ofReal_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [psi_single_dot_v_eq_psi_v]
  set A := Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ) + α j)
  set B := (fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)
  set r : ℂ := ((α ⬝ᵥ fun j => (k j : ℝ) : ℝ) : ℂ)
  have hsplit : A + 2 * Real.pi * I * (B + ((∑ j, n j * k j : ℤ) : ℂ) + r) =
      (2 * Real.pi * I * r + (A + 2 * Real.pi * I * B)) +
        ((∑ j, n j * k j : ℤ) : ℂ) * (2 * Real.pi * I) := by ring
  rw [hsplit, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_add]

private lemma bilinear_form_negation_symmetry (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) :
    theta_series_with_shift_gaussian_theta_transformations_2 τ (-α) (-β) = theta_series_with_shift_gaussian_theta_transformations_2 τ α β := by
  unfold theta_series_with_shift_gaussian_theta_transformations_2
  conv_lhs => rw [← (Equiv.neg (Fin g → ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (((Equiv.neg (Fin g → ℤ) n) j : ℤ) : ℂ) + (((-α) j : ℝ) : ℂ)) =
      -fun j => (n j : ℂ) + α j := by
    ext j
    simp only [Equiv.neg_apply, Pi.neg_apply, Int.cast_neg, ofReal_neg]
    ring
  have hb : (fun j => (((-β) j : ℝ) : ℂ)) = -fun j => (β j : ℂ) := by
    ext j
    simp
  rw [hu, hb, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg, neg_dotProduct, dotProduct_neg,
    neg_neg]

private lemma as_bilinear_form_gaussian_theta_transformations (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : derivation_rank_kernel_structure g M) : theta_series_zero_linear_term M τ c =
      theta_series_with_shift_gaussian_theta_transformations_2 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ((c.2 j : ℕ) : ℝ) / M) := by
  unfold theta_series_zero_linear_term theta_series_with_shift_gaussian_theta_transformations_3 theta_series_with_shift_gaussian_theta_transformations_2
  refine tsum_congr fun n => ?_
  simp only [Pi.zero_apply, zero_add, ofReal_div, ofReal_natCast]

theorem theta_quasi_periodicity_and_lattice_sum_holds : theta_quasi_periodicity_and_lattice_sum := fun _ =>
  ⟨fun τ α β k => ⟨bilinear_form_shift_invariance_first_arg τ α β k, bilinear_form_shift_second_arg τ α β k⟩,
    bilinear_form_negation_symmetry, as_bilinear_form_gaussian_theta_transformations⟩

end bounded_height_framework_2.gaussian_theta_transformations
