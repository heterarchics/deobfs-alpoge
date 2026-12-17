import Proofs.lattice_interpolation_height

section

namespace multivariate_polynomial_homogeneous.tower_double_exp_bound

private theorem tower_monotone_in_upper {l M M' : ℕ} (hM : M ≤ M') :
    bounded_height_framework.hilbert_nullstellensatz_core.recursive_bound l M ≤ bounded_height_framework.hilbert_nullstellensatz_core.recursive_bound l M' := by
  induction l generalizing M M' with
  | zero => exact le_rfl
  | succ l ih => exact add_le_add (by omega) (ih (by gcongr))

private theorem tower_monotone_in_lower (M : ℕ) : Monotone fun l => bounded_height_framework.hilbert_nullstellensatz_core.recursive_bound l M :=
  monotone_nat_of_le_succ fun l =>
    (tower_monotone_in_upper (by nlinarith)).trans (Nat.le_add_left _ (2 * M))

theorem tower_monotone_both_args_recursive_bound_estimates {l l' M M' : ℕ} (hl : l ≤ l') (hM : M ≤ M') :
    bounded_height_framework.hilbert_nullstellensatz_core.recursive_bound l M ≤ bounded_height_framework.hilbert_nullstellensatz_core.recursive_bound l' M' :=
  (tower_monotone_in_upper hM).trans (tower_monotone_in_lower M' hl)

theorem tower_upper_bound (l M : ℕ) : bounded_height_framework.hilbert_nullstellensatz_core.recursive_bound l M ≤ (8 * M + 8) ^ (3 ^ l) := by
  induction l generalizing M with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    have hk : 3 ^ l ≠ 0 := by positivity
    calc bounded_height_framework.hilbert_nullstellensatz_core.recursive_bound (l + 1) M = 2 * M + bounded_height_framework.hilbert_nullstellensatz_core.recursive_bound l (8 * (2 * M + 1) ^ 2) := rfl
      _ ≤ (2 * M) ^ 3 ^ l + (8 * (8 * (2 * M + 1) ^ 2) + 8) ^ 3 ^ l :=
        add_le_add (Nat.le_self_pow hk _) (ih _)
      _ ≤ (2 * M + (8 * (8 * (2 * M + 1) ^ 2) + 8)) ^ 3 ^ l :=
        pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hk
      _ ≤ ((8 * M + 8) ^ 3) ^ 3 ^ l := by gcongr; nlinarith
      _ = (8 * M + 8) ^ 3 ^ (l + 1) := by rw [pow_succ' 3 l, pow_mul]

end multivariate_polynomial_homogeneous.tower_double_exp_bound
