import Proofs.empty_module_27
import Proofs.theta_series_quadratic_forms
import Proofs.matrix_quadratic_forms_bound

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ}

def pair_product_from_option (t : Option (upper_triangle_indices g)) (x : Fin g → ℝ) : ℂ := t.elim 1 fun p => x p.1.1 * x p.1.2

noncomputable def matrix_entry_with_option (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (t : Option (upper_triangle_indices g)) : ℂ :=
  power_sum_x Ω a (pair_product_from_option t)

noncomputable def determinant_of_option_matrix (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Option (upper_triangle_indices g) → V (Fin g)) : ℂ :=
  (of fun s t => matrix_entry_with_option Ω (A s) t).det

noncomputable def bilinear_form_evaluation_matrix_quadratic_forms (b : connected_decomposition_group_action (Fin g) M) : ℂ := ex (embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point b).1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_base_point b).2)

@[ext] structure phase_map_structure_matrix_quadratic_forms_2 (g M : ℕ) where
  map : connected_decomposition_group_action (Fin g) M → connected_decomposition_group_action (Fin g) M
  phase : connected_decomposition_group_action (Fin g) M → ℂ
  surjective : Function.Surjective map
  root_of_unity_inner_product : ∀ b, phase b ^ (4 * M ^ 2) = 1
  symmetric_approximation_existence : ∀ χ, covering_condition_matrix_quadratic_forms_2 χ → covering_condition_matrix_quadratic_forms_2 (map ∘ χ)

namespace phase_map_structure_matrix_quadratic_forms_2

variable (s : phase_map_structure_matrix_quadratic_forms_2 g M)

noncomputable def null (Ω : Matrix (Fin g) (Fin g) ℂ) (b : connected_decomposition_group_action (Fin g) M) : ℂ :=
  s.phase b * theta_series_zero_linear_term M Ω (s.map b)

noncomputable def eval_2 (Ω : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  ((∏ i, s.phase (f i)) * extended_frame_determinant M Ω (s.map ∘ f)) ^ 4

def perm_preserves_agreement_sets (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ theta_series_zero_linear_term M Ω = c • s.null W ∧
  (fun f => extended_frame_determinant M Ω f ^ 4) = c ^ (4 * dimension_formula_g g) • s.eval_2 W

def twist_surjectivity : Prop := (∀ Ω, symmetric_positive_definite_imaginary Ω → ∃ W, symmetric_positive_definite_imaginary W ∧ s.perm_preserves_agreement_sets Ω W) ∧ ∀ W, symmetric_positive_definite_imaginary W → ∃ Ω, symmetric_positive_definite_imaginary Ω ∧ s.perm_preserves_agreement_sets Ω W

end phase_map_structure_matrix_quadratic_forms_2

end matrix_quadratic_forms
