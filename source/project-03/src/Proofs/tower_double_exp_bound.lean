import Proofs.abc_inequality_log
import Proofs.tower_function_bounds
import Proofs.core_property_smoothness

namespace bounded_height_framework.tower_double_exp_bound
open E

def auxiliary_bound_gaussian_theta_transformations (k : ℕ) : ℕ := 2 ^ (k + 2) ^ 80

theorem count_bounded_by_tower {s n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    power_of_two_bounds_2.base_5ary_function power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds k s n k ≤ auxiliary_bound_gaussian_theta_transformations k := by
  have box_set : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  have prod : k + 2 ≤ (k + 2) * n := Nat.le_mul_of_pos_right _ hn
  refine (power_of_two_bounds_2.main_complexity_bound_power_of_two_bounds (P := k + 2) (by omega) (by omega) (by omega) hn
    (le_trans (by omega) Nat.lt_two_pow_self.le) (le_trans (by omega) Nat.lt_two_pow_self.le)).trans
    (Nat.pow_le_pow_right two_pos ?_)
  have h₁ : n ≤ k + 2 := by omega
  have h₂ : 2 ^ 85 ≤ (k + 2) ^ 70 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 3 ≤ k + 2 by omega) 70)
  generalize k + 2 = x at h₁ h₂
  exact (Nat.mul_le_mul h₂ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2)) h₁)).trans_eq (by ring)

theorem tower_bound_satisfies_finite_type_property_tower_double_exp_bound : finite_type_bound_property auxiliary_bound_gaussian_theta_transformations := fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  (power_of_two_bounds_2.multisorted_complexity_relation ι κ φ n s k k hι hκ hφ (hn.trans_le hnk) le_rfl hn hnk hs).mono
    (count_bounded_by_tower hn hnk hs) (count_bounded_by_tower hn hnk hs)

theorem core_property_holds_for_bounded_types : height_bound_implications.Core.core_property_statement := fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  ⟨_, _, tower_bound_satisfies_finite_type_property_tower_double_exp_bound ι κ φ n s k hι hκ hφ hn hnk hs⟩

theorem tower_bound_monotone_tower_double_exp_bound : Monotone auxiliary_bound_gaussian_theta_transformations := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

theorem tower_bound_primrec_tower_double_exp_bound : Primrec auxiliary_bound_gaussian_theta_transformations :=
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  pow.comp (.const 2) (pow.comp (Primrec.nat_add.comp .id (.const 2)) (.const 80))

theorem inductive_step_tower_bound {h y k : ℕ} (hy : 20 ≤ y) (hk : hydra_growth_complexity_bounds.equiv_structure h y 0 k) :
    hydra_growth_complexity_bounds.equiv_structure (h + 1) y 130 (auxiliary_bound_gaussian_theta_transformations k) :=
  ((hk.add (hydra_growth_complexity_bounds.tower_bound_large_y hy 2)).pow 80).exp.mono (by decide)

end bounded_height_framework.tower_double_exp_bound
