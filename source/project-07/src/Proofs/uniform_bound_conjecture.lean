import Proofs.power_two_bound_existence
import Proofs.monomial_null_submodule
import Proofs.height_lower_bound_instance
import Proofs.oracle_degree_bound_2

namespace bounded_height_framework.power_of_two_bounds_2
open height_bound_monomial_system witt_vector_weighted_frobenius

def dim_param_a (d t : ℕ) : ℕ := (17 + 3 * rank_bound_height_bound_monomial_system d t ^ 2) * d
def dim_param_b_definition (d t : ℕ) : ℕ := combined_degree_bound_bounded_height_framework (auxiliary_bound_computation 4 half_power_of_two witt_vector_dimension d t)
def bound_function_argument (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  B (dim_param_a d t) (d + 1) (half_power_of_two (s_eq_lam 4 d t) + 1) (dim_param_b_definition d t)
def complexity_bound_with_B (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  linear_factor_bound_expression_positivity F.extended_degree_bound d t (bound_function_argument B d t) ((bound_function_argument B d t + 1) * dim_param_b_definition d t)

def uniform_bound_conjecture : Prop := ∀ d t : ℕ, complexity_bound_with_B (base_5ary_function exponential_growth_bound_power_of_two_bounds) d t ≤ diophantine_approximation_height_bounds.sub_fin_succ 2 (2500 * 2 ^ d * (t + 2))

theorem approximation_rate_bound (hc : uniform_bound_holds_bounded_height_framework 4 half_power_of_two witt_vector_dimension) {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : adelic_transcendence_setup.multi_type_ramsey_bound witt_vector_submodule_bounds B)
    (d t : ℕ) : diophantine_approximation_height_bounds.extended_graph_type d (1 / (t + 1)) (complexity_bound_with_B B d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact indicator_prop_linear_zero _ _
  refine piSum_of_families F.extended_degree_bound F.height_lower_bound_instance A.main_theorem_statement_instance_weight_bound_inductive_estimates 4 _ _ d t _ _ hd (hc (s_eq_lam 4 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := lower_bounds_bounded_height_framework 4 (s_eq_lam 4 d t) (half_power_of_two (s_eq_lam 4 d t)) (witt_vector_dimension (s_eq_lam 4 d t)) hd (at_least_two_bounded_height_framework d t)
  have hcard : Fintype.card (index_type_convenience (rank_bound_height_bound_monomial_system d t)) = 17 + 3 * rank_bound_height_bound_monomial_system d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ dim_param_a d t := fun c hc =>
    Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))
  have one : 1 ≤ dim_param_a d t := le_trans (by omega) (hmul 1 (by norm_num))
  unfold bound_function_argument dim_param_b_definition auxiliary_bound_computation
  generalize threshold_k d (rank_bound_height_bound_monomial_system d t) 4 (s_eq_lam 4 d t) (half_power_of_two (s_eq_lam 4 d t)) (witt_vector_dimension (s_eq_lam 4 d t)) = k at h1 h2 h3 h4 ⊢
  have hs := oracle_property_combined_degree_bound_relation.1 k
  have degree_le_x : k ≤ combined_degree_bound_bounded_height_framework k := le_trans (by nlinarith) hs
  have hle : dim_param_a d t ≤ combined_degree_bound_bounded_height_framework k := by
    unfold dim_param_a
    rw [← hcard]
    calc Fintype.card (index_type_convenience (rank_bound_height_bound_monomial_system d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ combined_degree_bound_bounded_height_framework k := hs
  exact oracle_property_combined_degree_bound_relation.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (dim_param_a d t) (combined_degree_bound_bounded_height_framework k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact one) one hle (Nat.succ_pos _) (h4.trans degree_le_x) (h3.trans degree_le_x))

end bounded_height_framework.power_of_two_bounds_2
