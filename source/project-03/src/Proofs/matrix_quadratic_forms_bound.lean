import Proofs.theta_determinant_equiv

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix

def four_times_four_pow_g (g : ℕ) : ℕ := 4 * 4 ^ g

def linear_times_four_times_four_pow_g_plus_one (g : ℕ) : ℕ := (g + 3) * four_times_four_pow_g g + 1

abbrev extended_index_type_matrix_quadratic_forms_2 (g N M : ℕ) : Type :=
  connected_decomposition_group_action (Fin g) M ⊕ connected_decomposition_group_action (Fin g) M ⊕ (Option (Fin g) → connected_decomposition_group_action (Fin g) N) × connected_decomposition_group_action (Fin g) M

variable {g : ℕ}

noncomputable def equivalence_transform_data.phase_weighted_matrix_entry_matrix_quadratic_forms_2 (γ : equivalence_transform_data (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * truncation_submodule Ω (γ.map a) j

noncomputable def auxiliary_finset (N M : ℕ) (a : V (Fin g)) (χ : connected_decomposition_group_action (Fin g) 2 → connected_decomposition_group_action (Fin g) M)
    (ρ : V (Fin g) → Option (Fin g) → ℂ) : extended_index_type_matrix_quadratic_forms_2 g N M → ℂ
  | .inl b => ρ (scaled_base_point b) none ^ linear_times_four_times_four_pow_g_plus_one g
  | .inr (.inl b) => (∏ c, ρ (scaled_base_point (χ c)) none) ^ 4 * ρ (scaled_base_point b) none ^ ((g + 2) * four_times_four_pow_g g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => ex (sym (scaled_base_point (I i)) a) * ρ (a + scaled_base_point (I i)) j).det) ^ four_times_four_pow_g g * ρ (scaled_base_point b) none

def covering_condition_matrix_quadratic_forms_2 {M : ℕ} (χ : connected_decomposition_group_action (Fin g) 2 → connected_decomposition_group_action (Fin g) M) : Prop :=
  ∀ q : V (Fin g), congruent_mod_lattice_matrix_quadratic_forms_2 4 q 0 → ∃ c, congruent_mod_lattice_matrix_quadratic_forms_2 2 (scaled_base_point (χ c)) q

def exponential_bound_parameter (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def aux_bound_g (g : ℕ) : ℕ := linear_times_four_times_four_pow_g_plus_one g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def aux_power_bound_g_M_R (g M R : ℕ) : ℕ := ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ linear_times_four_times_four_pow_g_plus_one g

def auxiliary_total_count (g M R : ℕ) : ℕ := exponential_bound_parameter g M + aux_bound_g g + 2 ^ linear_times_four_times_four_pow_g_plus_one g * aux_power_bound_g_M_R g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end matrix_quadratic_forms
