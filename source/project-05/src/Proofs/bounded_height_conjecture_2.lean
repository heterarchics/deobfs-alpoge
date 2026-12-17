import Proofs.ramsey_density_complexity
import Proofs.computable_convergence
import Proofs.monomial_null_submodule
import Proofs.height_lower_bound_instance
import Proofs.oracle_degree_bound_2

namespace bounded_height_framework.tower_data_probabilistic_independence_bounds
open E height_bound_monomial_system

theorem bounded_height_conjecture_implication : implication_prop_d := by
  intro B hB d t
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact indicator_prop_linear_zero _ _
  refine piSum_of_families F.extended_degree_bound F.height_lower_bound_instance A.final_result_instance witt_approximation_core.Q_times_opaque_zero_le_J _ _ d t _ _ hd (witt_approximation_core.e_convergence_property_holds (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := lower_bounds_bounded_height_framework witt_approximation_core.Q_times_opaque_zero_le_J (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t) (witt_approximation_core.specialized_power_bound (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t))
    (witt_approximation_core.main_bound_power_sum_bounds (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t)) hd (at_least_two_bounded_height_framework d t)
  have hcard : Fintype.card (lt_2 (rank_bound_height_bound_monomial_system d t)) = 17 + 3 * rank_bound_height_bound_monomial_system d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ degree_threshold_bound d t := fun c hc =>
    le_trans (Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))) (le_max_left _ _)
  show number_field_smoothness d (lt_2 (rank_bound_height_bound_monomial_system d t)) (Fin 7) (witt_approximation_core.specialized_power_bound (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t) + 1) (d + 1)
    (threshold_k d (rank_bound_height_bound_monomial_system d t) witt_approximation_core.Q_times_opaque_zero_le_J (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t) (witt_approximation_core.specialized_power_bound (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t)) (witt_approximation_core.main_bound_power_sum_bounds (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t)))
    (B (degree_threshold_bound d t) (block_size_eq (threshold_k d (rank_bound_height_bound_monomial_system d t) witt_approximation_core.Q_times_opaque_zero_le_J (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t) (witt_approximation_core.specialized_power_bound (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t))
      (witt_approximation_core.main_bound_power_sum_bounds (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t)))))
    ((B (degree_threshold_bound d t) (block_size_eq (threshold_k d (rank_bound_height_bound_monomial_system d t) witt_approximation_core.Q_times_opaque_zero_le_J (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t) (witt_approximation_core.specialized_power_bound (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t))
      (witt_approximation_core.main_bound_power_sum_bounds (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t)))) + 1) *
      block_size_eq (threshold_k d (rank_bound_height_bound_monomial_system d t) witt_approximation_core.Q_times_opaque_zero_le_J (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t) (witt_approximation_core.specialized_power_bound (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t)) (witt_approximation_core.main_bound_power_sum_bounds (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t))))
  generalize threshold_k d (rank_bound_height_bound_monomial_system d t) witt_approximation_core.Q_times_opaque_zero_le_J (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t) (witt_approximation_core.specialized_power_bound (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t)) (witt_approximation_core.main_bound_power_sum_bounds (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t)) = k
    at h1 h2 h3 h4 ⊢
  have hs := oracle_property_combined_degree_bound_relation.1 k
  have degree_le_x : k ≤ block_size_eq k := le_trans (by nlinarith) hs
  have hle : degree_threshold_bound d t ≤ block_size_eq k := by
    refine max_le ?_ (h4.trans degree_le_x)
    rw [← hcard]
    calc Fintype.card (lt_2 (rank_bound_height_bound_monomial_system d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ block_size_eq k := hs
  exact oracle_property_combined_degree_bound_relation.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (degree_threshold_bound d t) (block_size_eq k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_max_left _ _)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _))
      (Nat.succ_pos _) (le_max_right _ _) (le_trans (by omega) (hmul 2 (by norm_num))) hle)

end bounded_height_framework.tower_data_probabilistic_independence_bounds
