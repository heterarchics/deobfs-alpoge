import Proofs.iterated_growth_computability
import Proofs.computable_diophantine_approx

namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework bounded_height_framework.height_bound_framework.witt_approximation_core

namespace nat_computability

theorem computable_id_nat_computability : Computable fun n : ℕ => n :=
  Computable.id

theorem computable_add_nat_computability {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  (Primrec.nat_add.to_comp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_mul_nat_computability {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  (Primrec.nat_mul.to_comp : Computable₂ ((· * ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_sub_nat_computability {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n - g n :=
  (Primrec.nat_sub.to_comp : Computable₂ ((· - ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_div_nat_computability {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n / g n :=
  (Primrec.nat_div.to_comp : Computable₂ ((· / ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem primrec2_pow_nat_computability : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_pow_nat_computability {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  primrec2_pow_nat_computability.to_comp.comp hf hg

theorem primrec_factorial_nat_computability : Primrec Nat.factorial := by
  have reduce_polynomial_identity_to_S : Primrec₂ fun (k acc : ℕ) => (k + 1) * acc :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.left (Primrec₂.const 1)) Primrec₂.right
  refine (Primrec.nat_rec₁ 1 reduce_polynomial_identity_to_S).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem computable_factorial_nat_computability {f : ℕ → ℕ} (hf : Computable f) : Computable fun n => (f n).factorial :=
  primrec_factorial_nat_computability.to_comp.comp hf

end nat_computability

open nat_computability in
theorem computability_closure_nine_times_b_times_factorial : nat_computability := by
  intro B hB
  have hD := computable_first_function 3
  have hK := computable_second_function 3
  simp only [specialized_sequence_value, parametrized_bound_via_composite_expressions, auxiliary_polynomial_bound_expression, auxiliary_index_function_composition, composite_bound_height_bound_framework_4, global_bound_constant, s_q_t_bound, q_t_bound, bound_q_s_l_m, bound_q_m,
    bound_s_l_m_alt, bound_m_times_base, bound_s_l_m, power_sum_coefficient_sequence, bound_with_kappa, height_bound_monomial_system.spectral_decomposition_core, iterated_growth_bound_composition, explicit_growth_bound, E.squared_polynomial_bound, E.scaled_f_bound_defined_via_tower_height, hilbert_nullstellensatz_core.tower_height]
  repeat' with_reducible first
    | exact Computable.const _
    | exact computable_id_nat_computability
    | apply computable_factorial_nat_computability
    | apply computable_add_nat_computability
    | apply computable_mul_nat_computability
    | apply computable_sub_nat_computability
    | apply computable_div_nat_computability
    | apply computable_pow_nat_computability
    | apply Computable.comp hB
    | apply Computable.comp hD
    | apply Computable.comp hK

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
