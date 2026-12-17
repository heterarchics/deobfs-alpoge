import Proofs.valuation_submodule_constructions

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.degree_bounds_nullstellensatz.C
open IntermediateField Set Submodule transcendence_main_conjectures.C
open derivation_approximation_framework (Box)
open Fintype (card)

theorem le_of_le_default {n d m B t : ℕ} (e_base_sequence : 0 < B) (t0 : 0 < t) (h : d ≤ n) (h' : m ≤ (d + 3) * B) : 2 * (1 + (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1)) ≤ 32 * (n + 3) ^ 3 * B * t := by
  obtain ⟨X, hX⟩ : ∃ X, X = (n + 3) * B * (n + 3) * t := ⟨_, rfl⟩
  have a : t ≤ X := hX ▸ Nat.le_mul_of_pos_left t (by positivity)
  have b : (2 * t + 1) * m * d ≤ 3 * X := (Nat.mul_le_mul (Nat.mul_le_mul (show 2 * t + 1 ≤ 3 * t by omega) (h'.trans (Nat.mul_le_mul_right B (Nat.add_le_add_right h 3))))
    (show d ≤ n + 3 by omega)).trans_eq (by rw [hX]; ring)
  have c : (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1) ≤ (n + 3) * (11 * X) := Nat.mul_le_mul (by omega) (by omega)
  have e : 0 < (n + 3) * X := Nat.mul_pos (by omega) (by omega)
  rw [show 32 * (n + 3) ^ 3 * B * t = 32 * ((n + 3) * X) by rw [hX]; ring]
  rw [show (n + 3) * (11 * X) = 11 * ((n + 3) * X) by ring] at c
  omega

theorem one_2 (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (valuation_membership_combination : derivation_approximation_framework.box_closure_properties) (atom_2 : transcendence_main_conjectures.C.graded_algebra_growth_property) (main_result_prop : transcendence_main_conjectures.C.box_span_membership_property) (fib : transcendence_main_conjectures.C.relation_degree_field_existence) (reduction_map_adjoin_preserved : transcendence_main_conjectures.C.height_multiplicative_transcendence_main_conjectures) (weighted_pair_construction : transcendence_main_conjectures.C.box_condition_from_span_valuation_submodule_constructions) : transcendence_main_conjectures.C.inductive_linear_witness_bound_valuation_submodule_constructions := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E tsum_of_false_is_zero ty lift_to_zmod_p_pow _ μ l F _ _ _ _ scale_integer_matrix epsilon_choice_satisfies_compatible m0 pull_preserves_finite_type lw d B t w N monomial_basis_function specialized_dimension descend_2 e_base_sequence hp kronecker_delta_index wt bounded_function_finset
  have mul := fun c c' => ((atom_2 k K M σ z D y E tsum_of_false_is_zero ty lift_to_zmod_p_pow μ l pull_preserves_finite_type lw).1 c c').2
  replace main_result_prop := fun (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] => main_result_prop k K M σ z D y E tsum_of_false_is_zero ty lift_to_zmod_p_pow μ l F scale_integer_matrix epsilon_choice_satisfies_compatible m0 pull_preserves_finite_type lw
  have mono : ∀ c c', c ≤ c' → digit_decomposition_quadratic_forms D μ y c ≤ digit_decomposition_quadratic_forms D μ y c' := fun c c' h => span_mono fun f ⟨a, p, q⟩ => ⟨a, p.trans h, q⟩
  have power_2 : ∀ c j, digit_decomposition_quadratic_forms D μ y c ^ (j + 1) ≤ digit_decomposition_quadratic_forms D μ y ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j ih =>
      rw [pow_succ, add_one_mul (j + 1)]
      exact (mul_le_mul' ih le_rfl).trans (mul _ _)
  have up : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (U U' : Submodule k M) N, U ≤ U' → Box k F (U : Set M) N → Box k F (U' : Set M) N :=
    fun F _ _ _ _ U U' N h b => ((valuation_membership_combination k F M U N).2 b).2.1 1 one_ne_zero _ fun u m => (one_mul u).symm ▸ h m
  have sc : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (c c' N N' j : ℕ), 0 < j → N' ≤ j * N → j * c ≤ c' → Box k F (digit_decomposition_quadratic_forms D μ y c : Set M) N →
      Box k F (digit_decomposition_quadratic_forms D μ y c' : Set M) N' := fun F _ _ _ _ c c' N N' j ring_int_embedding h h' b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ring_int_embedding.ne'
    exact up F _ _ N' ((power_2 c j).trans (mono _ _ h')) (((valuation_membership_combination k F M _ N).2 b).1 _ N' h)
  have t0 : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at wt; omega
  obtain ⟨c1, c2⟩ := main_result_prop F (2 * t) w kronecker_delta_index (sc F w _ N _ (2 * t) (by omega) (by rw [mul_assoc]; omega) le_rfl bounded_function_finset)
  rcases d with _ | d
  · have : Algebra.IsAlgebraic F M := trdeg_eq_zero_iff.1 (specialized_dimension.trans Nat.cast_zero)
    obtain ⟨m, a, b⟩ := reduction_map_adjoin_preserved k K M σ z D y E tsum_of_false_is_zero ty lift_to_zmod_p_pow μ _ m0 (c1 fun a => IntermediateField.mem_bot.1 (monomial_basis_function a (this.isAlgebraic a)))
    exact ⟨m, a.trans (le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1)) (le_of_le_default (d := 0) (m := 0) e_base_sequence t0 descend_2 (Nat.zero_le _))), b⟩
  obtain ⟨w₀, q, b, f, m, p0, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := fib k K M σ z D y E tsum_of_false_is_zero ty lift_to_zmod_p_pow μ l F scale_integer_matrix epsilon_choice_satisfies_compatible m0 pull_preserves_finite_type lw d B (hp d rfl) descend_2 specialized_dimension
  obtain ⟨w', c2⟩ := c2 _ _ b f w₀ m p0 p2 pow_four_le_two_pow
  obtain ⟨θ, theta_nonvanishing_teichmuller_lift_congruence, c2⟩ := c2 ((d + 1) * (w' + 1))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have fg : derivation_approximation_framework.field_extension_finitely_generated F M := lift_to_zmod_p_pow.fg.imp fun S h => adjoin_eq_top_of_adjoin_eq_top k h
  obtain ⟨D', linear_combination_derivatives_root_height_bounds_3, -⟩ := (lifted_char_poly_eval F M fg _ f two_pow_le_ack_three).1
  have box_power := weighted_pair_construction F M fg _ f D' linear_combination_derivatives_root_height_bounds_3 (w * (w' + 1)) _ θ theta_nonvanishing_teichmuller_lift_congruence (by rwa [Fintype.card_fin, mul_left_comm])
  have box_scalar_multiple := sc F w (t * (w' + 1) * w) N (w * (w' + 1)) (t * (w' + 1)) (by positivity) ((Nat.mul_le_mul_right _ wt).trans_eq (mul_right_comm _ _ _)) le_rfl bounded_function_finset
  have card_le_two_pow_threshold := up M _ _ _ (mul _ _) (((valuation_membership_combination k F M _ _).2 box_scalar_multiple).2.2 M _ box_power)
  have e : w' ≤ w * (w' + 1) := (Nat.le_succ w').trans (Nat.le_mul_of_pos_left _ kronecker_delta_index)
  obtain ⟨m', a, c⟩ := reduction_map_adjoin_preserved k K M σ z D y E tsum_of_false_is_zero ty lift_to_zmod_p_pow μ _ m0 ((main_result_prop M (2 * (t + (2 * t + 1) * m * (d + 1) + 1)) (w * (w' + 1)) (by positivity)
    (sc M _ _ _ _ 2 two_pos le_rfl ((Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.add_le_add_left e _) _)).trans_eq (by ring)) card_le_two_pow_threshold)).1 Function.surjective_id)
  exact ⟨m', a.trans (le_of_le_default e_base_sequence t0 descend_2 p1), c⟩
end transcendence_main_conjectures.degree_bounds_nullstellensatz.C
