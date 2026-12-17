import Proofs.diophantine_growth
import Proofs.witt_null_space_membership
import Proofs.weight_function_inequality
import Proofs.height_bound_weak_weight
import Proofs.shift_map_composition

namespace bounded_height_framework.power_of_two_bounds_2
open witt_vector_weighted_frobenius

def scaled_quadratic_bound_power_of_two_bounds (d t : ℕ) : ℕ := (17 + 3 * height_bound_monomial_system.rank_bound_height_bound_monomial_system d t ^ 2) * d
def auxiliary_computation (d t : ℕ) : ℕ := multivariate_polynomial_homogeneous.number_field_height_witt.combined_degree_bound_number_field_height_witt (auxiliary_nat_computation 4 half_power_of_two witt_vector_dimension d t)
def parameter_composition (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  B (scaled_quadratic_bound_power_of_two_bounds d t) (d + 1) (half_power_of_two (height_bound_monomial_system.s_eq_lam 4 d t) + 1) (auxiliary_computation d t)
def cubed_degree_constant (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  height_bound_monomial_system.degree_bound_height_bound_monomial_system multivariate_polynomial_homogeneous.weil_height_bounds_2.cubic_bound_constant_scaled d t (parameter_composition B d t) ((parameter_composition B d t + 1) * auxiliary_computation d t)

def uniform_bound_conjecture : Prop := ∀ d t : ℕ, cubed_degree_constant (lifted_function_power_of_two_bounds exponential_growth_bound_power_of_two_bounds) d t ≤ diophantine_approximation_height_bounds.sub_fin_succ 2 (2500 * 2 ^ d * (t + 2))

theorem approximation_theorem_power_of_two_bounds (hc : uniform_bound_holds_bounded_height_framework 4 half_power_of_two witt_vector_dimension) {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : adelic_transcendence_setup.multisorted_complexity_property witt_vector_submodule_bounds B)
    (d t : ℕ) : diophantine_approximation_height_bounds.good_point_structure_auxiliary_data_good_points d (1 / (t + 1)) (cubed_degree_constant B d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact indicator_prop_linear_zero _ _
  refine height_bound_monomial_system.piSum_of_families multivariate_polynomial_homogeneous.weil_height_bounds_2.cubic_bound_constant_scaled multivariate_polynomial_homogeneous.weil_height_bounds_2.height_bound_property_combined_bound multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds.combine_conjectures_to_existence 4 _ _ d t _ _ hd (hc (height_bound_monomial_system.s_eq_lam 4 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := lower_bounds_bounded_height_framework 4 (height_bound_monomial_system.s_eq_lam 4 d t) (half_power_of_two (height_bound_monomial_system.s_eq_lam 4 d t)) (witt_vector_dimension (height_bound_monomial_system.s_eq_lam 4 d t)) hd (at_least_two_bounded_height_framework d t)
  have hcard : Fintype.card (height_bound_monomial_system.index_type_convenience (height_bound_monomial_system.rank_bound_height_bound_monomial_system d t)) = 17 + 3 * height_bound_monomial_system.rank_bound_height_bound_monomial_system d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ scaled_quadratic_bound_power_of_two_bounds d t := fun c hc =>
    Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))
  have one : 1 ≤ scaled_quadratic_bound_power_of_two_bounds d t := le_trans (by omega) (hmul 1 (by norm_num))
  unfold parameter_composition auxiliary_computation auxiliary_nat_computation
  generalize height_bound_monomial_system.threshold_k d (height_bound_monomial_system.rank_bound_height_bound_monomial_system d t) 4 (height_bound_monomial_system.s_eq_lam 4 d t) (half_power_of_two (height_bound_monomial_system.s_eq_lam 4 d t)) (witt_vector_dimension (height_bound_monomial_system.s_eq_lam 4 d t)) = k at h1 h2 h3 h4 ⊢
  have hs := multivariate_polynomial_homogeneous.number_field_height_witt.shift_map_composition_number_field_height_witt.1 k
  have degree_le_x : k ≤ multivariate_polynomial_homogeneous.number_field_height_witt.combined_degree_bound_number_field_height_witt k := le_trans (by nlinarith) hs
  have hle : scaled_quadratic_bound_power_of_two_bounds d t ≤ multivariate_polynomial_homogeneous.number_field_height_witt.combined_degree_bound_number_field_height_witt k := by
    unfold scaled_quadratic_bound_power_of_two_bounds
    rw [← hcard]
    calc Fintype.card (height_bound_monomial_system.index_type_convenience (height_bound_monomial_system.rank_bound_height_bound_monomial_system d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ multivariate_polynomial_homogeneous.number_field_height_witt.combined_degree_bound_number_field_height_witt k := hs
  exact multivariate_polynomial_homogeneous.number_field_height_witt.shift_map_composition_number_field_height_witt.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (scaled_quadratic_bound_power_of_two_bounds d t) (multivariate_polynomial_homogeneous.number_field_height_witt.combined_degree_bound_number_field_height_witt k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact one) one hle (Nat.succ_pos _) (h4.trans degree_le_x) (h3.trans degree_le_x))

end bounded_height_framework.power_of_two_bounds_2
