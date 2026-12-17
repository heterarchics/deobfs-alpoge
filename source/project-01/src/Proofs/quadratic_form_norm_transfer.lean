import Proofs.bilinear_form_scaling
import Proofs.matrix_quadratic_forms_5
import Proofs.theta_quadratic_form

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem matrix_reduction_relation.symm_implies (s : matrix_reduction_relation Ω W) (h : symmetric_positive_definite_imaginary Ω) : symmetric_positive_definite_imaginary W := by
  cases s with
  | translate S hS => exact positive_def_add_symm_integer h hS
  | rotate U hU => exact congruence_preserves_positive_definite h hU
  | invert i => exact schur_complement_preserves_property h i

theorem exists_norm_eq_symmetric_shift (h : symmetric_positive_definite_imaginary Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm) (c : V ν) :
    ∃ a, ‖relation_data_fast_growing_bounds_algebraic (Ω + S.map (↑)) c‖ = ‖relation_data_fast_growing_bounds_algebraic Ω a‖ := by
  obtain ⟨T, hT⟩ := hermitian_form_equiv_symm_shift hS
  obtain ⟨a, ha⟩ := (hT Ω h).norm_scaling_existence c
  exact ⟨a, by simp [ha]⟩

theorem exists_norm_eq_unit_congruence (h : symmetric_positive_definite_imaginary Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) (c : V ν) :
    ∃ a, ‖relation_data_fast_growing_bounds_algebraic ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖relation_data_fast_growing_bounds_algebraic Ω a‖ := by
  obtain ⟨T, hT⟩ := hermitian_form_equiv_congruence hU
  obtain ⟨a, ha⟩ := (hT Ω h).norm_scaling_existence c
  exact ⟨a, by simp [ha]⟩

theorem exists_norm_eq_diagonal_entry (h : symmetric_positive_definite_imaginary Ω) (i : ν) (c : V ν) :
    ∃ a, ‖relation_data_fast_growing_bounds_algebraic (matrix_invert_step i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖relation_data_fast_growing_bounds_algebraic Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (automorphic_factor_for_theta h i).norm_scaling_existence c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using positive_diagonal_imaginary_part h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc, mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end matrix_quadratic_forms_2
