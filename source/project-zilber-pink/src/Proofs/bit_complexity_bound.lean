module

public import Proofs.local_consistency_domain

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure lifting_structure_weighted_triple_approximation (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  count_below_r : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma pow_le_two_pow_mul (c I : ℕ) : c ^ I ≤ 2 ^ (c * I) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le I

lemma sequence_selector_def {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    lifting_structure_weighted_triple_approximation c d a I (2 ^ ((c + 3) * I)) := by
  set z := 2 ^ ((c + 3) * I) with hz
  have h_pow_ne_zero_3 : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact p_ne_two_jet_integral_uniqueness (by nlinarith)
  have hc1 : c ^ I ≤ z ^ 1 :=
    (pow_le_two_pow_mul c I).trans (by rw [pow_one, hz]; exact p_ne_two_jet_integral_uniqueness (by nlinarith))
  have h2 : 2 ≤ z ^ 1 := (p_ne_two_jet_integral_uniqueness hI).trans h_pow_ne_zero_3
  haveI : Fact (2 ≤ z) := ⟨z.pow_one ▸ h2⟩
  have modular_difference_expression_derivative : d * 2 ≤ z ^ (d + 1) := mul_bound_bounded_arithmetic_instances_2 (nat_le_self_pow d) h2
  have top : ∀ {t i}, t ≤ z ^ i → (_ : i ≤ 2 * c + 2 * d + 20 := by omega) → t ≤ 2 ^ (a * I) :=
    fun h hi =>
    h.trans (by rw [hz, ← pow_mul]; exact p_ne_two_jet_integral_uniqueness (by nlinarith [Nat.mul_le_mul_left (c + 3) hi]))
  refine ⟨this.out, fun α hα => ?_, z.pow_one ▸ h_pow_ne_zero_3,
    top (mul_bound_bounded_arithmetic_instances_2 (mul_bound_bounded_arithmetic_instances_2 (mul_bound_bounded_arithmetic_instances_2 (nat_le_self_pow c) (Nat.lt_two_pow_self.le.trans h_pow_ne_zero_3)) modular_difference_expression_derivative) z.pow_one.ge),
    top (mul_bound_bounded_arithmetic_instances_2 (mul_bound_bounded_arithmetic_instances_2 (mul_bound_bounded_arithmetic_instances_2 hc1 (nat_le_self_pow c)) modular_difference_expression_derivative) (add_bound_bounded_arithmetic_instances_2 z.pow_one.ge le_rfl)),
    top (mul_bound_bounded_arithmetic_instances_2 (mul_bound_bounded_arithmetic_instances_2 (nat_le_self_pow c) h_pow_ne_zero_3) z.pow_one.ge), top (mul_bound_bounded_arithmetic_instances_2 (mul_bound_bounded_arithmetic_instances_2 (nat_le_self_pow d) modular_difference_expression_derivative) z.pow_one.ge),
    top (add_bound_bounded_arithmetic_instances_2 (add_bound_bounded_arithmetic_instances_2 (add_bound_bounded_arithmetic_instances_2 (mul_bound_bounded_arithmetic_instances_2 hc1 (add_bound_bounded_arithmetic_instances_2 z.pow_one.ge le_rfl)) z.pow_zero.ge)
      (mul_bound_bounded_arithmetic_instances_2 (nat_le_self_pow d) (mul_bound_bounded_arithmetic_instances_2 h2 z.pow_one.ge))) le_rfl)⟩
  calc c ^ I * (α + 2) ≤ 2 ^ (c * I) * 2 ^ (I + 1) :=
        Nat.mul_le_mul (pow_le_two_pow_mul c I) (by have := p_ne_two_jet_integral_uniqueness hI; rw [pow_succ]; omega)
    _ ≤ z := by rw [hz, ← pow_add]; exact p_ne_two_jet_integral_uniqueness (by nlinarith)

lemma jacobian_u_bound_exp {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y)
    (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have hy0 : 0 < α * y := Nat.mul_pos (by omega) hy
  have hT : α ^ 2 * y * 2 ^ (c * I) * 2 ^ (f * I) ≤ 2 ^ T' := by
    rw [mul_assoc _ (2 ^ (c * I)), ← pow_add, ← add_mul]
    exact (Nat.mul_le_mul_left _ (p_ne_two_jet_integral_uniqueness (Nat.mul_le_mul_right I ha))).trans h
  have hf : f * I ≤ T' := (pow_le_pow_iff_right₀ one_lt_two).1
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans hT)
  refine ⟨T' - f * I, by omega, ?_⟩
  calc c ^ I * (2 * α * y) ≤ 2 ^ (c * I) * (2 * α * y) :=
        Nat.mul_le_mul_right _ (pow_le_two_pow_mul c I)
    _ < α ^ 2 * y * 2 ^ (c * I) := by
      rw [mul_comm]; exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    _ ≤ _ := le_of_mul_le_mul_right (a := 2 ^ (f * I))
      (by rwa [← pow_add, Nat.sub_add_cancel hf]) (by positivity)
end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
