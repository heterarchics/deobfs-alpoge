module

public import Proofs.squarefree_counting_bound

@[expose] public section

namespace valuation_height_bounds_4.residue_field_derivations

variable {α : Type} [Primcodable α]

private theorem primrec2_pow_gaussian_theta_transformations : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem computable_add_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_pow_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec2_pow_gaussian_theta_transformations.to_comp.comp hf hg

private theorem computable_linear_function_valuation_height_bounds_5_2 {f : α → ℕ} (hf : Computable f) (c e : ℕ) :
    Computable fun a => c * f a + e :=
  computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const c) hf) (Computable.const e)

private theorem computable_binary_op_on_d_H {d H : α → ℕ} (hd : Computable d) (hH : Computable H) :
    Computable fun a => bound_base_d_H (d a) (H a) :=
  show Computable fun a => ((2 * d a + 1) * ((d a + 1) * H a)) ^ (2 * d a + 1) from
    computable_pow_height_and_lattice_definitions
      (computable_mul_height_and_lattice_definitions (computable_linear_function_valuation_height_bounds_5_2 hd 2 1) (computable_mul_height_and_lattice_definitions (computable_linear_function_valuation_height_bounds_5_2 hd 1 1) hH
        |>.of_eq fun a => by rw [one_mul]))
      (computable_linear_function_valuation_height_bounds_5_2 hd 2 1)

private theorem computable_ternary_op_on_d_H_b {d H b : α → ℕ} (hd : Computable d) (hH : Computable H)
    (hb : Computable b) : Computable fun a => bound_shifted_d_H_b (d a) (H a) (b a) :=
  show Computable fun a => bound_base_d_H (d a) (H a) + 18 * (d a + 1) * (b a + 1) from
    computable_add_height_and_lattice_definitions (computable_binary_op_on_d_H hd hH)
      (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 18)
        ((computable_linear_function_valuation_height_bounds_5_2 hd 1 1).of_eq fun a => by rw [one_mul]))
        ((computable_linear_function_valuation_height_bounds_5_2 hb 1 1).of_eq fun a => by rw [one_mul]))

private theorem computable_unary_op_on_H {H : α → ℕ} (hH : Computable H) :
    Computable fun a => H_shift (H a) :=
  show Computable fun a => 2 * H a + 3 from computable_linear_function_valuation_height_bounds_5_2 hH 2 3

private theorem computable_unary_op_on_e {e : α → ℕ} (he : Computable e) :
    Computable fun a => a_shift (e a) :=
  show Computable fun a => 4 * (e a + 1) from
    computable_mul_height_and_lattice_definitions (Computable.const 4) ((computable_linear_function_valuation_height_bounds_5_2 he 1 1).of_eq fun a => by
      rw [one_mul])

private theorem computable_binary_op_on_e_b {e b : α → ℕ} (he : Computable e) (hb : Computable b) :
    Computable fun a => ab_product_bound (e a) (b a) :=
  show Computable fun a => 12 * (a_shift (e a) + 1) * (b a + 1) from
    computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (Computable.const 12)
        ((computable_linear_function_valuation_height_bounds_5_2 (computable_unary_op_on_e he) 1 1).of_eq fun a => by rw [one_mul]))
      ((computable_linear_function_valuation_height_bounds_5_2 hb 1 1).of_eq fun a => by rw [one_mul])

private theorem computable_quaternary_op_on_d_H_J_l {d H J l : α → ℕ} (hd : Computable d)
    (hH : Computable H) (left_kernel_of_one_minus_eps : Computable J) (hl : Computable l) :
    Computable fun a => bound_d_H_J_l (d a) (H a) (J a) (l a) :=
  show Computable fun a => ((d a + 1) * H a * (J a * l a + 1) ^ d a) ^ J a from
    computable_pow_height_and_lattice_definitions
      (computable_mul_height_and_lattice_definitions
        (computable_mul_height_and_lattice_definitions ((computable_linear_function_valuation_height_bounds_5_2 hd 1 1).of_eq fun a => by rw [one_mul]) hH)
        (computable_pow_height_and_lattice_definitions ((computable_linear_function_valuation_height_bounds_5_2 (computable_mul_height_and_lattice_definitions left_kernel_of_one_minus_eps hl) 1 1).of_eq fun a => by
          rw [one_mul]) hd))
      left_kernel_of_one_minus_eps

private theorem computable_parametrized_op_three_args {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H J : α → ℕ}
    (hd : Computable d) (hH : Computable H) (left_kernel_of_one_minus_eps : Computable J) :
    Computable fun a => aux_bound_with_exponential K (d a) (H a) (J a) := by
  have hS := computable_quaternary_op_on_d_H_J_l hd hH left_kernel_of_one_minus_eps (computable_unary_op_on_H hH)
  have k_subset_s : Computable fun a =>
      K (J a * d a) (bound_d_H_J_l (d a) (H a) (J a) (H_shift (H a))) 0 :=
    hK.comp (Computable.pair (computable_mul_height_and_lattice_definitions left_kernel_of_one_minus_eps hd) (Computable.pair hS (Computable.const 0)))
  exact computable_add_height_and_lattice_definitions
    (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hS (computable_pow_height_and_lattice_definitions (Computable.const 2)
      (computable_mul_height_and_lattice_definitions left_kernel_of_one_minus_eps hd))) k_subset_s) hS

private theorem computable_quaternary_op_on_d_H_e_b {d H e b : α → ℕ} (hd : Computable d)
    (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => aux_linear_combination_bound (d a) (H a) (e a) (b a) :=
  show Computable fun a => 12 * (b a + 1) *
      (a_shift (e a) * H_shift (H a) + d a * ab_product_bound (e a) (b a)) +
        bound_shifted_d_H_b (d a) (H a) (b a) from
    computable_add_height_and_lattice_definitions
      (computable_mul_height_and_lattice_definitions
        (computable_mul_height_and_lattice_definitions (Computable.const 12)
          ((computable_linear_function_valuation_height_bounds_5_2 hb 1 1).of_eq fun a => by rw [one_mul]))
        (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_unary_op_on_e he) (computable_unary_op_on_H hH))
          (computable_mul_height_and_lattice_definitions hd (computable_binary_op_on_e_b he hb))))
      (computable_ternary_op_on_d_H_b hd hH hb)

private theorem computable_parametrized_op_four_args {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => aux_power_sum_bound K (d a) (H a) (e a) (b a) :=
  show Computable fun a => aux_linear_combination_bound (d a) (H a) (e a) (b a) ^ (e a + 1) +
      ab_product_bound (e a) (b a) * H_shift (H a) +
      9 * aux_bound_with_exponential K (d a) (H a) (ab_product_bound (e a) (b a)) *
        bound_shifted_d_H_b (d a) (H a) (b a) ^ (4 * e a + 5) + 1 from
    computable_add_height_and_lattice_definitions
      (computable_add_height_and_lattice_definitions
        (computable_add_height_and_lattice_definitions
          (computable_pow_height_and_lattice_definitions (computable_quaternary_op_on_d_H_e_b hd hH he hb)
            ((computable_linear_function_valuation_height_bounds_5_2 he 1 1).of_eq fun a => by rw [one_mul]))
          (computable_mul_height_and_lattice_definitions (computable_binary_op_on_e_b he hb) (computable_unary_op_on_H hH)))
        (computable_mul_height_and_lattice_definitions
          (computable_mul_height_and_lattice_definitions (Computable.const 9)
            (computable_parametrized_op_three_args hK hd hH (computable_binary_op_on_e_b he hb)))
          (computable_pow_height_and_lattice_definitions (computable_ternary_op_on_d_H_b hd hH hb) (computable_linear_function_valuation_height_bounds_5_2 he 4 5))))
      (Computable.const 1)

private theorem computable_parametrized_op_five_args {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H k e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hk : Computable k) (he : Computable e)
    (hb : Computable b) :
    Computable fun a => aux_with_k_parameter K (d a) (H a) (k a) (e a) (b a) :=
  show Computable fun a => aux_power_sum_bound K (d a) (H a) (e a) (b a) +
      (3 * (b a + 1) * 4 ^ (k a * bound_shifted_d_H_b (d a) (H a) (b a))) ^ (e a + 1) from
    computable_add_height_and_lattice_definitions (computable_parametrized_op_four_args hK hd hH he hb)
      (computable_pow_height_and_lattice_definitions
        (computable_mul_height_and_lattice_definitions
          (computable_mul_height_and_lattice_definitions (Computable.const 3)
            ((computable_linear_function_valuation_height_bounds_5_2 hb 1 1).of_eq fun a => by rw [one_mul]))
          (computable_pow_height_and_lattice_definitions (Computable.const 4)
            (computable_mul_height_and_lattice_definitions hk (computable_ternary_op_on_d_H_b hd hH hb))))
        ((computable_linear_function_valuation_height_bounds_5_2 he 1 1).of_eq fun a => by rw [one_mul]))

private theorem computable_binary_op_of_computable_dims {d H : α → ℕ} (hd : Computable d)
    (hH : Computable H) : Computable fun a => shifted_dimension_bound (d a) (H a) :=
  show Computable fun a => bound_base_d_H (d a) (H a) + 2 * d a + 2 from
    computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_binary_op_on_d_H hd hH)
      (computable_mul_height_and_lattice_definitions (Computable.const 2) hd)) (Computable.const 2)

theorem main_result_derived_functions_computable : computability_of_derived_functions := by
  intro K hK
  refine ⟨?_, ?_, ?_⟩
  · exact computable_parametrized_op_five_args hK Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  · have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
    have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have hk : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    exact computable_parametrized_op_five_args hK hd hH hk (Computable.const 0)
      (computable_mul_height_and_lattice_definitions (Computable.const 4) (computable_pow_height_and_lattice_definitions (Computable.const 4)
        (computable_mul_height_and_lattice_definitions hk (computable_binary_op_of_computable_dims hd hH))))
  · exact computable_parametrized_op_five_args hK (Computable.const 1) (Computable.const 1)
      (Computable.const 2) Computable.fst Computable.snd

end valuation_height_bounds_4.residue_field_derivations
