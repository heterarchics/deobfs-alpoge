module
public import Proofs.diophantine_approx_bounds_4
public import Proofs.computable_log_quotient

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem computable_quotient_approx {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => complexity_threshold_value (n a) (d a) (t a) := by
  have hr : Computable fun a => complexity_base_n (n a) (d a) (t a) :=
    computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hn) (computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 1))) (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1))
  have hν : Computable fun a => delta_n_linear_bound (d a) (t a) :=
    computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 3) hd) (computable_const_bound_expression_positivity 4)) (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1))
  have norm_inv_two_real_le_one : Computable fun a => complexity_base_n (n a) (d a) (t a) ^ 2 := computable_pow_bounded_height_framework hr (computable_const_bound_expression_positivity 2)
  exact computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework norm_inv_two_real_le_one (computable_const_bound_expression_positivity 1))
      (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_quotient_round hn hd ht)
        (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hd (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hν)) (computable_const_bound_expression_positivity 2)) (computable_const_bound_expression_positivity 8))) (computable_const_bound_expression_positivity 1)))
    (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) norm_inv_two_real_le_one)) (computable_const_bound_expression_positivity 7)

theorem computable_parametrized_quotient_approx {α : Type} [Primcodable α] {B : ℕ → ℕ} (tower_height_base : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => iterated_bound_from_threshold B (n a) (d a) (t a) := by
  have hk := computable_quotient_approx hn hd ht
  have hB : Computable fun a => B (complexity_threshold_value (n a) (d a) (t a)) := tower_height_base.comp hk
  have hL : Computable fun a =>
      aux_j0qk (B (complexity_threshold_value (n a) (d a) (t a))) (B (complexity_threshold_value (n a) (d a) (t a)))
        (complexity_threshold_value (n a) (d a) (t a)) :=
    computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hB hB) (computable_const_bound_expression_positivity 1)) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework hk (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2))
  exact computable_mul_bounded_height_framework (computable_add_bounded_height_framework hL (computable_const_bound_expression_positivity 1)) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 2)) (computable_const_bound_expression_positivity 2))

theorem computability_of_construction_alias : computability_of_construction := by
  intro B tower_height_base
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computable_parametrized_quotient_approx tower_height_base h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have modular_difference_expression_derivative : Computable fun a : ℕ × ℕ => a.1 + 2 := computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 2)
  have hN : Computable fun a : ℕ × ℕ => aux_param_d_t (a.1 + 2) a.2 :=
    computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 12) (computable_add_bounded_height_framework (nat_log2_primrec_diophantine_approximation_bounds_3_3.to_comp.comp modular_difference_expression_derivative) (computable_const_bound_expression_positivity 1)))
      (computable_pow_bounded_height_framework (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2))) (computable_const_bound_expression_positivity 2)
  have hT : Computable fun a : ℕ × ℕ => aux_param_t a.2 := computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 12) ht) (computable_const_bound_expression_positivity 11)
  exact computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 6)) (computable_add_bounded_height_framework (computable_parametrized_quotient_approx tower_height_base hN modular_difference_expression_derivative hT)
      (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 8) (computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 4))) (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1)))))
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 6) (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1))) hN)

end bounded_height_framework.diophantine_approximation_bounds_2
