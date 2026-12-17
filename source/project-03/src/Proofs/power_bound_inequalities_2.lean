import Proofs.power_two_bound_existence

namespace bounded_height_framework.diophantine_height_bounds_4
open power_of_two_bounds_2

structure equiv_structure (X e a : ℕ) : Prop where
  le : a ≤ X ^ e

namespace equiv_structure
variable {X e e' a b : ℕ}

theorem mono (hX : 2 ≤ X) (h : equiv_structure X e a) (he : e ≤ e') : equiv_structure X e' a :=
  ⟨h.le.trans (Nat.pow_le_pow_right (by omega) he)⟩
theorem weight_dominate (h : equiv_structure X e a) (hb : b ≤ a) : equiv_structure X e b := ⟨hb.trans h.le⟩
theorem mul (h : equiv_structure X e a) (h' : equiv_structure X e' b) : equiv_structure X (e + e') (a * b) :=
  ⟨(Nat.mul_le_mul h.le h'.le).trans_eq (pow_add _ _ _).symm⟩
theorem pow (h : equiv_structure X e a) (b : ℕ) : equiv_structure X (e * b) (a ^ b) :=
  ⟨(Nat.pow_le_pow_left h.le b).trans_eq (pow_mul _ _ _).symm⟩
theorem add (hX : 2 ≤ X) (h : equiv_structure X e a) (h' : equiv_structure X e b) : equiv_structure X (e + 1) (a + b) :=
  ⟨(Nat.add_le_add h.le h'.le).trans (by rw [pow_succ, ← mul_two]; exact Nat.mul_le_mul_left _ hX)⟩
theorem computable_succ_computable_function_closure_5 (hX : 2 ≤ X) (h : equiv_structure X e a) : equiv_structure X (e + 1) (a + 1) :=
  h.add hX ⟨Nat.one_le_pow _ _ (by omega)⟩
theorem const (hX : 30 ≤ X) (e : ℕ) (h : a ≤ 30 ^ e) : equiv_structure X e a := ⟨h.trans (Nat.pow_le_pow_left hX e)⟩
end equiv_structure

variable {X d : ℕ}

theorem power_bound_leq_x22_for_large_x (hd : 1 ≤ d) (hX : 30 * d ≤ X) : equiv_structure X 22 (2 ^ auxiliary_bound_param (50 * d * 2) ^ 2) := by
  have t_pow_bound : 30 ≤ X := by omega
  have h₁ : auxiliary_bound_param (50 * d * 2) ^ 2 ≤ Nat.log 2 (6 * (50 * d * 2)) * 8 + 26 := by
    unfold auxiliary_bound_param
    have h := Nat.sqrt_le' (Nat.log 2 (6 * (50 * d * 2)) + 1)
    generalize Nat.sqrt (Nat.log 2 (6 * (50 * d * 2)) + 1) = s at h ⊢
    generalize Nat.log 2 (6 * (50 * d * 2)) = l at h ⊢
    zify at h ⊢
    nlinarith [sq_nonneg (2 * (s : ℤ) - 3)]
  have h₂ : equiv_structure X 2 (2 ^ Nat.log 2 (6 * (50 * d * 2))) :=
    ⟨(Nat.pow_log_le_self 2 (by omega)).trans (by nlinarith)⟩
  refine ((h₂.pow 8).mul (equiv_structure.const (a := 2 ^ 26) t_pow_bound 6 (by norm_num))).weight_dominate ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos h₁

theorem power_bound (hd : 1 ≤ d) (hX : 30 * d ≤ X) {E : ℕ} (hE : equiv_structure X 4608 E) :
    equiv_structure X (1860000 * d) (error_bound_expression_power_of_two_bounds (50 * d) 2 E) := by
  have t_pow_bound : 30 ≤ X := by omega
  have hc := power_bound_leq_x22_for_large_x hd hX
  have hc' : equiv_structure X 22 (auxiliary_bound_param (50 * d * 2) ^ 2) := hc.weight_dominate Nat.lt_two_pow_self.le
  have hb : equiv_structure X 2 (50 * d * 2) := ⟨by nlinarith⟩
  have hl : Nat.log 2 2 = 1 := Nat.log_eq_one_iff'.2 ⟨le_rfl, by norm_num⟩
  unfold error_bound_expression_power_of_two_bounds
  rw [hl, mul_comm (50 * d * (1 + 2) * 2 ^ 2), pow_mul 2]
  refine (((equiv_structure.const (a := 4) t_pow_bound 1 (by norm_num)).mul (hc.pow _)).mul
    (((((equiv_structure.const (a := 128 * 2 ^ 3) t_pow_bound 3 (by norm_num)).mul hc').mul (hb.pow 4)).mul (hE.pow 4)).pow _)).mono
    (by omega) ?_
  omega

theorem ramsey_type_bound (hd : 1 ≤ d) (hX : 30 * d ≤ X) {k : ℕ} (hk : equiv_structure X 288 (2 * k + 2)) :
    equiv_structure X (3100000000000000 * d) (bounding_function_f (scaled_argument_function exponential_growth_bound_power_of_two_bounds) (10 * d) 1 2 k) := by
  have t_pow_bound : 30 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hR : equiv_structure X (527040 * d) (adelic_transcendence_setup.tower_exponent_fn (10 * d) 1 2 k) := (hk.pow _).mono h2 (by omega)
  have hE : equiv_structure X 4608 (power_bound_expression 1 k) := (hk.pow _).mono h2 (by omega)
  have hD := power_bound hd hX hE
  have ho : E.main_result_estimates.exponent_bound_formula_main_result_estimates 2 * 530 = 1198860 := by
    unfold E.main_result_estimates.exponent_bound_formula_main_result_estimates E.threshold_max_approximation_framework
    norm_num
  unfold bounding_function_f scaled_argument_function exponential_growth_bound_power_of_two_bounds
  rw [show (2 * 1 + 3) * (10 * d) = 50 * d by omega, ho]
  generalize adelic_transcendence_setup.tower_exponent_fn (10 * d) 1 2 k = R at hR ⊢
  generalize error_bound_expression_power_of_two_bounds (50 * d) 2 (power_bound_expression 1 k) = D at hD ⊢
  have hm := (hR.computable_succ_computable_function_closure_5 h2).mul (hD.pow 2)
  refine (((((((equiv_structure.const (a := 100) t_pow_bound 2 (by norm_num)).mul (hm.pow 3)).pow 200).mul
    ((equiv_structure.const (a := 3) t_pow_bound 1 (by norm_num)).pow _)).pow _).computable_succ_computable_function_closure_5 h2).mul hR).mono h2 ?_
  omega

end bounded_height_framework.diophantine_height_bounds_4
