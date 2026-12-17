module
public import Proofs.computable_curried_functions
public import Proofs.computable_nat_ops

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

section Choose
variable {α : Type} [Primcodable α]

private theorem computable_choose_two {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).choose 2 :=
  (computable_nat_div (computable_mul_bounded_height_framework hf (computable_nat_sub_height_and_lattice_definitions hf (computable_const_bound_expression_positivity 1))) (computable_const_bound_expression_positivity 2)).of_eq fun a => (Nat.choose_two_right (f a)).symm

end Choose

theorem computable_4ary_to_3ary_curried : computable_4ary_to_curried_3ary := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have boolean_component_weight : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.1 + 1, p.2.1, 2 * p.2.2 + 1) :=
    hA.comp ((computable_add_bounded_height_framework hn (computable_const_bound_expression_positivity 1)).pair ((computable_add_bounded_height_framework hn (computable_const_bound_expression_positivity 1)).pair (hd.pair (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) ht) (computable_const_bound_expression_positivity 1)))))
  exact (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_const_bound_expression_positivity 1) hd) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework hn hd) (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_const_bound_expression_positivity 3) hd)
    (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hn (computable_const_bound_expression_positivity 1)) boolean_component_weight) (computable_mul_bounded_height_framework hd (computable_add_bounded_height_framework (computable_add_bounded_height_framework hn (computable_const_bound_expression_positivity 2)) boolean_component_weight)))))).of_eq fun _ => rfl

theorem computable_3ary_curried_variant_1 : computable_3ary_curried_via_index_formula := by
  intro A hA
  have hk : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have boolean_component_weight : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.2.1, p.2.2) :=
    hA.comp ((computable_add_bounded_height_framework hk (computable_const_bound_expression_positivity 1)).pair (hd.pair ht))
  exact (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework boolean_component_weight (computable_add_bounded_height_framework hk (computable_const_bound_expression_positivity 1))) (computable_mul_bounded_height_framework hk hd))
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hk) (computable_add_bounded_height_framework hk (computable_const_bound_expression_positivity 2)))) (computable_const_bound_expression_positivity 1)).of_eq fun _ => rfl

theorem computable_3ary_curried_variant_2 : computable_3ary_curried_via_bound_shifted := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have boolean_component_weight : Computable fun p : ℕ × ℕ × ℕ => A (p.1, p.2.1, (p.2.2 + 1) * (p.1.choose 2 + 1)) :=
    hA.comp (hn.pair (hd.pair (computable_mul_bounded_height_framework (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework (computable_choose_two hn) (computable_const_bound_expression_positivity 1)))))
  exact (computable_add_bounded_height_framework boolean_component_weight (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hn) hn)).of_eq fun _ => rfl

theorem computable_3ary_pair_and_unary : computable_3ary_pair_and_unary_reduction := by
  intro A hA
  refine ⟨?_, ?_⟩
  · have hn : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have hd : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
    have boolean_component_weight : Computable fun p : ℕ × ℕ => A (p.1, p.2, 0) := hA.comp (hn.pair (hd.pair (computable_const_bound_expression_positivity 0)))
    exact (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework boolean_component_weight (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_choose_two hn) (computable_const_bound_expression_positivity 1))
      (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hn) (computable_const_bound_expression_positivity 1)))) hn) (computable_const_bound_expression_positivity 1)).of_eq fun _ => rfl
  · have boolean_component_weight : Computable fun n : ℕ => A (n, 1, 0) := hA.comp (Computable.id.pair ((computable_const_bound_expression_positivity 1).pair (computable_const_bound_expression_positivity 0)))
    exact (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) boolean_component_weight) (computable_choose_two Computable.id)) (computable_const_bound_expression_positivity 1)).of_eq fun _ => rfl

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
