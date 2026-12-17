module
public import Proofs.squarefree_counting_bound

@[expose] public section

namespace valuation_height_bounds_4.residue_field_derivations

open Finset Real

private theorem opaque_function_lower_bound_local_density_root_counting (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) :
    1 ≤ unit_dimension_bound K a b := by
  unfold unit_dimension_bound aux_with_k_parameter aux_power_sum_bound
  exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem half_less_than_six_over_pi_squared : (1 : ℝ) / 2 < 6 / π ^ 2 := by
  have hpi := Real.pi_lt_d2
  have hpos := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem implication_chain_b_holds_local_density_root_counting : implication_squarefree_counting_to_squarefree_bound := by
  intro h_factorization_7 K hK a N L hN h_intro_16 h_shift_integrality
  have hbound := h_factorization_7 K hK a 1 N L hN h_intro_16 h_shift_integrality
  have hN1 : 1 ≤ N := le_trans (opaque_function_lower_bound_local_density_root_counting K a 1) hN
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0
      rw [zero_pow (Nat.succ_ne_zero a)] at h_intro_16
      omega
    · exact h0
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have hempty : {m ∈ Ioc N (N + L) | Squarefree m} = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun m hm hsq => kernel_nonzero m hm hsq
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_pos (by positivity)] at hbound
  have hlt : (1 : ℝ) / 2 * L < 6 / π ^ 2 * L :=
    mul_lt_mul_of_pos_right half_less_than_six_over_pi_squared hLr
  have hb : (L : ℝ) / ((1 : ℕ) + 1) = 1 / 2 * L := by norm_num; ring
  rw [hb] at hbound
  linarith

end valuation_height_bounds_4.residue_field_derivations
