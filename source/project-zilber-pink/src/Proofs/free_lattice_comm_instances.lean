import Proofs.growth_bound_predicates_2

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out
variable [Sc] {S : bound_predicate} {i n : ℕ} {a : ℝ}
instance mul_comm_instance_nat {b : ℕ → ℝ} [shift_le_out S (bounded_commuting_family b fun X => X * n) i] : shift_le_out S (bounded_commuting_family b (HMul.hMul n)) i := big_o_mono_bounded_arithmetic_instances_3 (v := fun X => X * n) fun X => (mul_comm n X).le
instance add_comm_instance_nat {b : ℕ → ℝ} [shift_le_out S (bounded_commuting_family b fun X => X + n) i] : shift_le_out S (bounded_commuting_family b (HAdd.hAdd n)) i := big_o_mono_bounded_arithmetic_instances_3 (v := fun X => X + n) fun X => (add_comm n X).le
instance mul_comm_instance_real {b : ℝ → ℝ} [shift_le_out S (is_mvpolynomial_family b fun X => X * a) i] : shift_le_out S (is_mvpolynomial_family b (HMul.hMul a)) i := big_o_congr_fun_eq (g := fun X => X * a) fun X => mul_comm a X
instance add_comm_instance_real {b : ℝ → ℝ} [shift_le_out S (is_mvpolynomial_family b fun X => X + a) i] : shift_le_out S (is_mvpolynomial_family b (HAdd.hAdd a)) i := big_o_congr_fun_eq (g := fun X => X + a) fun X => add_comm a X
end fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out
