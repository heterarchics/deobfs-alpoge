module
public import Proofs.automorphism_uniform_density
public import Proofs.graded_finite_sum_closure
public import Proofs.fourier_transform_linear

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.additive_pair_structure

open MvPolynomial

def main_estimates_and_descent (s : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ s ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ s

variable {g M : ℕ}

def simultaneous_vanishing_simultaneous_vanishing_lift (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ main_estimates_and_descent s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def frame_dependent_vanishing (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  simultaneous_vanishing_simultaneous_vanishing_lift s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | symmetric_positive_definite_imag d.2} fun (o : Option (Option (upper_triangle_indices g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * theta_series_zero_linear_term M d.2 (f i)

def multi_level_vanishing (g M s : ℕ) : Prop := (∀ a : derivation_rank_kernel_structure g M, frame_dependent_vanishing s M 1 fun τ => theta_series_zero_linear_term M τ a) ∧
  (∀ f : Frame g M, frame_dependent_vanishing s M (dimension_formula_g g) fun τ => extended_frame_determinant M τ f) ∧
  (∀ E : Fin g → derivation_rank_kernel_structure g M, frame_dependent_vanishing s M (g + 2) fun τ => determinant_of_column_matrix M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → derivation_rank_kernel_structure g M),
    simultaneous_vanishing_simultaneous_vanishing_lift s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | symmetric_positive_definite_imag d.2.1}
      (Sum.elim (fun i d => d.1.1 * theta_series_zero_linear_term M d.2.1 (f i)) fun j d => d.1.2 * theta_series_with_shift_gaussian_theta_transformations_3 M d.2.1 d.2.2 (c j))

def growth_bound_vanishing (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → multi_level_vanishing g M (G (g + M))

def vanishing_implies_zero_frame_existence_vanishing_bounds (g M C : ℕ) : Prop :=
  ∀ (d : ℕ) (F : mv_polynomial_over_mv g), F ∈ homogeneous_submodule_image g M d →
    (∀ (Γ : automorphism_data_structure g M) (G : mv_polynomial_over_mv g), G ∈ homogeneous_submodule_image g M d → Γ.comap_alg_hom G = F →
      ∀ m, diagonal_sum_gaussian_theta_transformations_3 m ≤ (C : ℤ) * (d + 1) → fourier_transform_linear_map M d m G = 0) → F = 0

def slope_condition_holds (level : ℕ → ℕ) (slope : ℕ → ℕ → ℕ) : Prop :=
  ∀ g, 0 < level g ∧ 4 ∣ level g ∧ ∀ M, 0 < M → level g ∣ M → vanishing_implies_zero_frame_existence_vanishing_bounds g M (slope g M)

abbrev data_tuple_type (g M : ℕ) : Type :=
  Equiv.Perm (derivation_rank_kernel_structure g M) × (derivation_rank_kernel_structure g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2)

def triangular_number_frame_existence_vanishing_bounds (g : ℕ) : ℕ := g * (g + 1) / 2

def factorial_power_bound_frame_existence_vanishing_bounds_2 (g M : ℕ) : ℕ := (M ^ (2 * g)).factorial * (8 * M ^ 2) ^ (M ^ (2 * g)) * (8 * M ^ 2) ^ 2

def exponential_base (g M r k C : ℕ) : ℕ := 2 * factorial_power_bound_frame_existence_vanishing_bounds_2 g M * (8 * M ^ 2) * (3 * C * k * r) ^ triangular_number_frame_existence_vanishing_bounds g

def exponent_count_frame_existence_vanishing_bounds (g M r k C : ℕ) : ℕ := r * k * (exponential_base g M r k C - 1)

def tower_bound_frame_existence_vanishing_bounds (g M r k H E C : ℕ) : ℕ :=
  2 ^ (triangular_number_frame_existence_vanishing_bounds g * r) * (2 ^ triangular_number_frame_existence_vanishing_bounds g * H) ^ exponent_count_frame_existence_vanishing_bounds g M r k C *
    (C * (exponent_count_frame_existence_vanishing_bounds g M r k C + 1) + 1) ^ ((E + triangular_number_frame_existence_vanishing_bounds g) * exponent_count_frame_existence_vanishing_bounds g M r k C + triangular_number_frame_existence_vanishing_bounds g * r)

def aux_product_bound (g M r k H E C : ℕ) : ℕ :=
  exponential_base g M r k C ^ (r - 1) * exponential_base g M r k C ^ (r - 1) * (tower_bound_frame_existence_vanishing_bounds g M r k H E C + 1)

def aux_sum_bound (g M k H E C δ : ℕ) : ℕ :=
  exponent_count_frame_existence_vanishing_bounds g M (triangular_number_frame_existence_vanishing_bounds g + 2) k C +
    aux_product_bound g M (triangular_number_frame_existence_vanishing_bounds g + 2) k H E C * δ ^ exponent_count_frame_existence_vanishing_bounds g M (triangular_number_frame_existence_vanishing_bounds g + 2) k C

def factorial_power_bound_frame_existence_vanishing_bounds_3 (g : ℕ) : ℕ := g.factorial * 2 ^ ((triangular_number_frame_existence_vanishing_bounds g + g + 1) * (2 * g + 4))

def exponent_factor_a (g : ℕ) : ℕ := (triangular_number_frame_existence_vanishing_bounds g + 1) * (2 * g + 4)

def exponent_factor_b (g : ℕ) : ℕ := triangular_number_frame_existence_vanishing_bounds g + 1 + 2 * (g + 1)

def factorial_power_bound_b (g : ℕ) : ℕ := (triangular_number_frame_existence_vanishing_bounds g + 1).factorial * 2 ^ ((triangular_number_frame_existence_vanishing_bounds g + g + 1) * (2 * exponent_factor_b g + 2 * triangular_number_frame_existence_vanishing_bounds g + 4))

def exponent_factor_c (g : ℕ) : ℕ := (triangular_number_frame_existence_vanishing_bounds g + 1) * (2 * exponent_factor_b g + 2 * triangular_number_frame_existence_vanishing_bounds g + 4)

def iterate_Q (slope : ℕ → ℕ → ℕ) (g M : ℕ) : ℕ :=
  aux_sum_bound g M 1 (2 ^ g) 0 (max 1 (slope g M)) 1 +
    aux_sum_bound g M (exponent_factor_b g) (factorial_power_bound_b g) (exponent_factor_c g) (max 1 (slope g M)) (M ^ (2 * triangular_number_frame_existence_vanishing_bounds g)) +
    aux_sum_bound g M (g + 2) (factorial_power_bound_frame_existence_vanishing_bounds_3 g) (exponent_factor_a g) (max 1 (slope g M)) (M ^ g) +
    aux_sum_bound (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (slope (g + 1) M)) 1

def level_product (level : ℕ → ℕ) (g : ℕ) : ℕ := level g * level (g + 1)

def double_sum_bound_frame_existence_vanishing_bounds (slope : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ g ∈ Finset.range (t + 2), ∑ M ∈ Finset.range (t + 1), iterate_Q slope g M

end bounded_height_framework.gaussian_theta_transformations.additive_pair_structure
