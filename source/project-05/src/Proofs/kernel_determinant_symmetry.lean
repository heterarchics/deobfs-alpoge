import Proofs.theta_function_exp_sum_bound
import Proofs.theta_series_modular_deriv
import Proofs.phase_equivalence_matrices

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ}

def pair_product_complex (t : Option (upper_triangle_indices g)) (x : Fin g → ℝ) : ℂ :=
  t.elim 1 fun p => x p.1.1 * x p.1.2

noncomputable def kernel_function_matrix_quadratic_forms (Ω : Matrix (Fin g) (Fin g) ℂ) (a : phase_space_pair (Fin g))
    (t : Option (upper_triangle_indices g)) : ℂ :=
  bilinear_phase_function Ω a (pair_product_complex t)

noncomputable def kernel_determinant (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Option (upper_triangle_indices g) →
    phase_space_pair (Fin g)) : ℂ :=
  (of fun s t => kernel_function_matrix_quadratic_forms Ω (A s) t).det

noncomputable def phase_root_of_unity (b : pair_of_fin_functions (Fin g) M) : ℂ :=
  complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities (scale_lattice_point b).1 ⬝ᵥ embed_real_to_complex_gaussian_sum_identities (scale_lattice_point b).2)

@[ext] structure symmetry_data_matrix_quadratic_forms_4 (g M : ℕ) where
  map : pair_of_fin_functions (Fin g) M → pair_of_fin_functions (Fin g) M
  phase : pair_of_fin_functions (Fin g) M → ℂ
  surjective : Function.Surjective map
  root_of_unity_inner_product : ∀ b, phase b ^ (4 * M ^ 2) = 1
  symmetric_approximation_existence : ∀ χ, covering_condition_matrix_quadratic_forms_3 χ → covering_condition_matrix_quadratic_forms_3 (map ∘ χ)

namespace symmetry_data_matrix_quadratic_forms_4

variable (s : symmetry_data_matrix_quadratic_forms_4 g M)

noncomputable def null (Ω : Matrix (Fin g) (Fin g) ℂ) (b : pair_of_fin_functions (Fin g) M) : ℂ :=
  s.phase b * theta_series_zero_linear_term M Ω (s.map b)

noncomputable def submodule_x (Ω : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  ((∏ i, s.phase (f i)) * determinant_via_basis M Ω (s.map ∘ f)) ^ 4

def perm_preserves_agreement_sets (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ theta_series_zero_linear_term M Ω = c • s.null W ∧
  (fun f => determinant_via_basis M Ω f ^ 4) = c ^ (4 * dimension_formula_g g) • s.submodule_x W

def bidirectional_relation : Prop :=
  (∀ Ω, valid_kahler_potential Ω → ∃ W, valid_kahler_potential W ∧ s.perm_preserves_agreement_sets Ω W) ∧ ∀ W, valid_kahler_potential W → ∃ Ω,
  valid_kahler_potential Ω ∧ s.perm_preserves_agreement_sets Ω W

end symmetry_data_matrix_quadratic_forms_4

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem index_unwrapped (t : Option (upper_triangle_indices g)) : exp_growth_bound_matrix_quadratic_forms (pair_product_complex t) := by
  cases t with
  | none => exact option_elim_has_property (none : Option (Fin g))
  | some p =>
    intro x
    have h := bounded_matrix_quadratic_form_matrix_quadratic_forms_3 (D := single p.1.1 p.1.2 (1 : ℂ)) (fun i j => by
      rw [single_apply]
      split_ifs <;> simp) x
    simpa [pair_product_complex, single_mulVec, embed_real_to_complex_gaussian_sum_identities, dotProduct, Function.update_apply] using h

theorem kernel_series_expansion (a : phase_space_pair (Fin g)) (t : Option (upper_triangle_indices g)) : kernel_function_matrix_quadratic_forms Ω a t =
    ∑' l, (t.elim 1 fun p => shifted_polynomial_map a l p.1.1 * shifted_polynomial_map a l p.1.2) * term Ω a l := by
  rw [kernel_function_matrix_quadratic_forms, theta_series_expansion_matrix_quadratic_forms_8]
  refine tsum_congr fun l => ?_
  cases t <;> simp [pair_product_complex, shifted_polynomial_map]

theorem kernel_none_symm (h : Ω.IsSymm) (a : phase_space_pair (Fin g)) :
    kernel_function_matrix_quadratic_forms Ω a none = gauss_sum_shifted Ω a := by
  rw [kernel_series_expansion, ← theta_none_identity h, series_expansion_identity]
  rfl

theorem kernel_shift_identity (a : phase_space_pair (Fin g)) (l : (Fin g → ℤ) × (Fin g →
    ℤ)) (t : Option (upper_triangle_indices g)) :
    kernel_function_matrix_quadratic_forms Ω (a + cast_integer_to_real_pair l) t = complex_exponential_factor ((l.1 ⬝ᵥ l.2 : ℤ) + symplectic_form_gaussian_sum_identities a
      (cast_integer_to_real_pair l)) * kernel_function_matrix_quadratic_forms Ω a t := by
  rw [kernel_series_expansion, kernel_series_expansion, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    (t.elim 1 fun p => shifted_polynomial_map a n p.1.1 * shifted_polynomial_map a n p.1.2) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : shifted_polynomial_map (a + cast_integer_to_real_pair l) n = shifted_polynomial_map a (n + l.1) := by
    funext i; simp [shifted_polynomial_map, cast_integer_to_real_pair]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + cast_integer_to_real_pair l).1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities
    (a + cast_integer_to_real_pair l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + symplectic_form_gaussian_sum_identities a (cast_integer_to_real_pair l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, symplectic_form_gaussian_sum_identities, embed_real_to_complex_gaussian_sum_identities, cast_integer_to_real_pair, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← is_additive_to_multiplicative, ← add_assoc,
    is_additive_to_multiplicative _ (2 * _),
    complex_exp_even_integer, mul_one, add_left_comm]

theorem kernel_norm_bound_matrix_quadratic_forms {R : ℕ} (hR : R ≠ 0) (h : imaginary_part_coercivity (1 / R) Ω) (a : phase_space_pair (Fin g))
    (t : Option (upper_triangle_indices g)) : ‖kernel_function_matrix_quadratic_forms Ω a t‖ ≤ 12 ^ (R * g) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have k : imaginary_form_dominates R Ω := fun x => by
    have h1 := h x
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hR'] at h1
    simpa [dotProduct, sq, imaginary_quadratic_form_matrix_quadratic_forms] using h1
  have h2 := k.product_term_growth_bound (index_unwrapped t) a (m := 0) fun l =>
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).trans (h _)
  simpa [kernel_function_matrix_quadratic_forms] using h2

theorem phase_is_root_of_unity (b : pair_of_fin_functions (Fin g) M) : phase_root_of_unity b ^ (2 * M ^ 2) = 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [phase_root_of_unity, complex_exponential_factor, ← exp_nat_mul, ← complex_exp_even_integer (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)),
    complex_exponential_factor]
  congr 1
  simp only [dotProduct, embed_real_to_complex_gaussian_sum_identities, scale_lattice_point]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

private theorem auxiliary_function_factorization_matrix_quadratic_forms_3 (b : pair_of_fin_functions (Fin g) M) :
    theta_series_zero_linear_term M Ω b = phase_root_of_unity b * gaussian_sum_kernel Ω (scale_lattice_point b) none := by
  rw [series_expansion_identity, theta_series_zero_linear_term, theta_series_shifted_gaussian_theta_transformations, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = shifted_polynomial_map (scale_lattice_point b) l := by
    funext j; simp [shifted_polynomial_map, scale_lattice_point]
  simp only [e]
  rw [Option.elim_none, one_mul, phase_root_of_unity, term, ← is_additive_to_multiplicative, complex_exponential_factor, mul_add, mul_add,
    add_left_comm, ← mul_add,
    mul_assoc 2, mul_right_comm 2, mul_comm _ (Real.pi * I : ℂ)]
  congr 3
  simp only [dotProduct, shifted_polynomial_map, embed_real_to_complex_gaussian_sum_identities, scale_lattice_point, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; simp; ring

theorem auxiliary_function_symm (h : Ω.IsSymm) (b : pair_of_fin_functions (Fin g) M) :
    theta_series_zero_linear_term M Ω b = phase_root_of_unity b * gauss_sum_shifted Ω (scale_lattice_point b) := by
  rw [auxiliary_function_factorization_matrix_quadratic_forms_3, theta_none_identity h]

private theorem indexed_kernel_factorization (h : valid_kahler_potential Ω) (b : pair_of_fin_functions (Fin g) M)
    (p : upper_triangle_indices g) :
    theta_derivative_in_modular_direction M Ω b p = phase_root_of_unity b * kernel_function_matrix_quadratic_forms Ω (scale_lattice_point b) (some p) := by
  have e : ∀ x : Fin g → ℂ, x ⬝ᵥ symmetric_single_entry_matrix p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := fun x => by
    simp [symmetric_single_entry_matrix, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := ((theta_directional_derivative h.2 (symmetric_single_entry_matrix p) (scale_lattice_point b)).const_mul
    (phase_root_of_unity b)).deriv
  simp only [e, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [theta_derivative_in_modular_direction, auxiliary_function_factorization_matrix_quadratic_forms_3, h1, kernel_series_expansion,
    Option.elim_some]
  field_simp

theorem frame_product_decomposition (h : valid_kahler_potential Ω) (f : Frame g M) :
    determinant_via_basis M Ω f = (∏ i, phase_root_of_unity (f i)) * kernel_determinant Ω fun i =>
      scale_lattice_point (f i) := by
  rw [determinant_via_basis, kernel_determinant, ← det_mul_column]
  congr 1
  ext s t
  cases t with
  | none => simp [auxiliary_function_symm h.1, kernel_none_symm h.1]
  | some p => simp [indexed_kernel_factorization h]

end matrix_quadratic_forms

end
