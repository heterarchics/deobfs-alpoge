import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant

theorem main_result_46 : condition_d_as_auxiliary_vanishing := by
  intro _ A d T K a Q' y e hK hQ hV
  have hq : (1 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.one_lt
  have zero_character_bounded_denominator : (0 : ℝ) < ((a.q : ℕ) : ℝ) := one_pos.trans hq
  have nonvanishing_log_representation : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos hq
  have left_kernel_of_one_minus_eps : 0 ≤ K.J := hK.j_positive.le
  have hQR : (K.Q : ℝ) ^ 12 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have hbound_3 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 12 := div_le_div_of_nonneg_left left_kernel_of_one_minus_eps (hK.q_pow_pos 12) hQR
  have h_q_prime_pos_2 : (0 : ℝ) < (Q' : ℝ) := (hK.q_pow_pos 12).trans_le hQR
  have ring_equiv_mul_div_identity : ∀ x : ℤ, |(x : ℝ)| ≤ Real.exp (bounded_height_framework.one_le_pow_2 x) := by
    intro x
    unfold bounded_height_framework.one_le_pow_2
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _
  have hy : ∀ v l, |(y v l : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l
    have h2 := (hV.adm v l).2
    have h3 : bounded_height_framework.one_le_pow_2 (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 := by
      have h4 : bounded_height_framework.one_le_pow_2 (y v l) - e v l * Real.log ((a.q : ℕ) : ℝ) ≤ K.J / (Q' : ℝ) := by
        rw [le_div_iff₀ h_q_prime_pos_2]
        linarith
      linarith
    calc |(y v l : ℝ)| ≤ Real.exp (bounded_height_framework.one_le_pow_2 (y v l)) := ring_equiv_mul_div_identity _
      _ ≤ Real.exp (e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 h3
      _ = ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log zero_character_bounded_denominator]
  have he : ∀ v l, e v l ≤ a.algebraic_structure_data_centralizer_adjoin_approximation l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.max_bound_bounded_arithmetic_instances_3_2 l).1
    have hk : 0 ≤ (1 : ℝ) / (T.k : ℝ) := by positivity
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.algebraic_structure_data_centralizer_adjoin_approximation l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 nonvanishing_log_representation
  refine ⟨he, fun v l => ?_, ?_, fun v boolean_component_weight => ?_⟩
  ·
    show |((index_zero_index_type_constructors_3 (a.q : ℕ) a.algebraic_structure_data_centralizer_adjoin_approximation y e v l : ℤ) : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
    simp only [index_zero_index_type_constructors_3]
    push_cast
    calc |(y v l : ℝ) * ((a.q : ℕ) : ℝ) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l)|
        = |(y v l : ℝ)| * ((a.q : ℕ) : ℝ) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg zero_character_bounded_denominator.le _)]
      _ ≤ (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) * ((a.q : ℕ) : ℝ) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) :=
          mul_le_mul_of_nonneg_right (hy v l) (pow_nonneg zero_character_bounded_denominator.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  ·
    funext l
    simp [index_zero_index_type_constructors_3, hV.zero]
  ·
    have hs : e v = 0 := hV.small v boolean_component_weight
    refine ⟨y v, fun l => ?_, ?_⟩
    · simpa [hs] using hy v l
    · funext l
      simp [index_zero_index_type_constructors_3, hs]

end bounded_height_framework.E.sieve_parameter_context
