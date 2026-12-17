import Proofs.gl_reduction_positive_definite
import Proofs.matrix_quadratic_forms_5
import Proofs.quadratic_form_norm_transfer
import Proofs.theta_transform_coefficients

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem norm_lower_bound_one_matrix_quadratic_forms (h : symmetric_positive_definite_imaginary Ω) {t : ℝ} (k : ∀ a, ‖gaussian_lattice_product Ω a‖ ≤ t) : 1 ≤ t := by
  have e := periodic_function_fourier.co_one_formula h 0
  have z : periodic_function_fourier.int_to_complex_embedding_periodic_function_fourier (0 : Fin g → ℤ) = 0 := funext fun i => by simp [periodic_function_fourier.int_to_complex_embedding_periodic_function_fourier]
  simp only [periodic_function_fourier.co, periodic_function_fourier.zero_periodic_function_fourier, z, zero_dotProduct, mul_zero, add_zero, neg_zero, periodic_function_fourier.ex_zero, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := periodic_function_fourier.box_set 0) (f := fun x => gaussian_lattice_product Ω (0, x))
    (by simp [periodic_function_fourier.atom_2]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, periodic_function_fourier.atom_2] using this

theorem norm_bounded_exists (h : symmetric_positive_definite_imaginary Ω) : ∃ t : ℝ, ∀ a, ‖gaussian_lattice_product Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := pos_def_implies_exists_K h.2
  simp only [← theta_at_none_equals_base h.1, as_matrix_quadratic_forms]
  exact ⟨_, fun a => k.product_of_shifted_vectors_bound (option_elim_has_property none) a (m := 0) fun l => by
    simpa [imaginary_quadratic_form_matrix_quadratic_forms] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem existence_of_solution_coefficients (h : symmetric_positive_definite_imaginary Ω) : ∃ W, ReflTransGen matrix_reduction_relation Ω W ∧ symmetric_positive_definite_imaginary W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    reduced_form_condition (W.map im) ∧ ∀ c, ∃ a, ‖gaussian_lattice_product W c‖ = ‖gaussian_lattice_product Ω a‖ := by
  obtain ⟨U, hU⟩ := exists_gl_positive_definite_property h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := matrix_reduction_relation.rotate Ω _ u
  have n₁ := exists_norm_eq_unit_congruence h _ u
  have e : gl_transform U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [gl_transform, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.symm_implies h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := matrix_reduction_relation.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.symm_implies h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := exists_norm_eq_symmetric_shift h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem exists_scaling_with_height_bound (h : symmetric_positive_definite_imaginary Ω) : ∃ W, witt_polynomial_data W ∧ ReflTransGen matrix_reduction_relation Ω W := by
  obtain ⟨t, ht⟩ := norm_bounded_exists h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖gaussian_lattice_product Ω a‖ ^ 4 ≤ 2 ^ k := fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := norm_lower_bound_one_matrix_quadratic_forms h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, positive_definite_lattice_reduction_holds, n⟩ := existence_of_solution_coefficients h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, positive_definite_lattice_reduction_holds⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((matrix_reduction_relation.invert W i).symm_implies hW) fun c => by
      obtain ⟨a, ha⟩ := exists_norm_eq_diagonal_entry hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), positive_diagonal_imaginary_part hW i]
      have := hk b
      rw [show ‖gaussian_lattice_product (matrix_invert_step i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖gaussian_lattice_product Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (gaussian_lattice_product Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (matrix_reduction_relation.invert W i)).trans s'⟩

end matrix_quadratic_forms
