module
public import Proofs.zmod_approximation_lift
public import Proofs.extended_degree_ideal

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace field_data_structure_field_valuation_galois
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem exists_encoding_low_disagreement {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : saturation_set → (Fin (G.n + 1) → uniform_ball D m), proper_analytic_action_data E ∧
      probability_x (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ basis_repr_to_zmod b m (G.conditional_generator k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.prime_bound_positive
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := integer_module_rank_bound (Fin (G.n + 1) → uniform_ball D m) (modular_update_probability.loc_const ())
    refine ⟨E, hE, ?_⟩
    rw [modular_update_probability.prob_of_false fun ω ⟨j, _, kernel_nonzero⟩ => kernel_nonzero (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  by_cases h_abs_m_bound : m ≤ G.B₀
  · obtain ⟨F, hF, factorization_eq_2⟩ := extended_degree_and_measurable_pairs.existence_of_F_with_bound G G.Z (extended_degree_and_measurable_pairs.measurable_pair_X_Z G) m h_abs_m_bound h_abs_m_bound
    have diag_conjugator_low_eigenvalue : ∀ j < k, G.conditional_generator k j = extended_degree_and_measurable_pairs.extended_ideal_generator G G.Z j := fun j hj => by
      unfold conditional_generator extended_degree_and_measurable_pairs.extended_ideal_generator
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.conditional_generator k G.n = extended_degree_and_measurable_pairs.extended_ideal_generator G G.Z G.n := fun main_result_q_submodule_and_formal_series => by
      unfold conditional_generator extended_degree_and_measurable_pairs.extended_ideal_generator
      rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _)]
      funext ω
      simp [tower_one_lower_bound, recursive_lift_sequence]
    have hchain : ∀ j, k < j → j < G.n →
        probability_x (fun ω => G.conditional_generator k j ω ≠ extended_degree_and_measurable_pairs.extended_ideal_generator G G.Z j ω +
          (fun _ => ((G.s : ℕ) : 𝓞 L)) j * G.conditional_generator k (j + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
      intro j hkj hjn
      have e1 : G.conditional_generator k j = G.tower_one_lower_bound j := by unfold conditional_generator; rw [ite_eq_right (by omega)]
      have e2 : G.conditional_generator k (j + 1) = G.tower_one_lower_bound (j + 1) := by unfold conditional_generator; rw [ite_eq_right (by omega)]
      have g_inverse_lipschitz : extended_degree_and_measurable_pairs.extended_ideal_generator G G.Z j = fun ω => inv_apply_2 b (G.X j ω) := by
        unfold extended_degree_and_measurable_pairs.extended_ideal_generator; rw [ite_eq_left hjn]
      rw [e1, e2, g_inverse_lipschitz]
      exact G.recurrence_measure_small hjn
    obtain ⟨E, hE, sorted_enumeration_tail⟩ := quotient_recursive_approximation.main_approximation_bound_quotient_recursive_approximation b G.n k (fun _ => ((G.s : ℕ) : 𝓞 L)) hk
      (extended_degree_and_measurable_pairs.extended_ideal_generator G G.Z) (G.conditional_generator k) hF _ factorization_eq_2 (by positivity) diag_conjugator_low_eigenvalue htop hchain
    refine ⟨E, hE, le_trans sorted_enumeration_tail ?_⟩
    rw [extended_degree_and_measurable_pairs.sum_if_lt_eq]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hy : (0 : ℝ) ≤ Fintype.card D / (G.u : ℝ) := by positivity
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx, mul_nonneg hn hy]
  · obtain ⟨E, hE, -⟩ := integer_module_rank_bound (Fin (G.n + 1) → uniform_ball D m) (modular_update_probability.loc_const ())
    refine ⟨E, hE, le_trans (modular_update_probability.probability_at_most_one _) ?_⟩
    have h1 : (1 : ℝ) ≤ m / G.B₀ := by
      rw [le_div_iff₀ hB, one_mul]
      exact_mod_cast (not_le.mp h_abs_m_bound).le
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u := by
      have : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
      rw [mul_div_assoc]
      nlinarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

theorem exists_encoding_low_disagreement_shifted {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : saturation_set → (Fin (G.n + 1) → uniform_ball D m), proper_analytic_action_data E ∧
      probability_x (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ basis_repr_to_zmod b m (G.piecewise_lift_or_scaled c₀ k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.has_sesquilinear_decomposition + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.prime_bound_positive
  have hQ : (0 : ℝ) < G.has_sesquilinear_decomposition := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.has_sesquilinear_decomposition)
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := integer_module_rank_bound (Fin (G.n + 1) → uniform_ball D m) (modular_update_probability.loc_const ())
    refine ⟨E, hE, ?_⟩
    rw [modular_update_probability.prob_of_false fun ω ⟨j, _, kernel_nonzero⟩ => kernel_nonzero (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) ≤ G.n := by positivity
  by_cases hm : m ≤ G.B₀ ∧ m ≤ G.has_sesquilinear_decomposition
  · obtain ⟨F, hF, factorization_eq_2⟩ :=
      extended_degree_and_measurable_pairs.existence_of_F_with_bound G G.R (extended_degree_and_measurable_pairs.measurable_pair_X_R G) m hm.1 hm.2
    have diag_conjugator_low_eigenvalue : ∀ j < k, G.piecewise_lift_or_scaled c₀ k j = extended_degree_and_measurable_pairs.extended_ideal_generator G G.R j := fun j hj => by
      unfold piecewise_lift_or_scaled extended_degree_and_measurable_pairs.extended_ideal_generator
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.piecewise_lift_or_scaled c₀ k G.n = extended_degree_and_measurable_pairs.extended_ideal_generator G G.R G.n := fun main_result_q_submodule_and_formal_series => by
      unfold piecewise_lift_or_scaled extended_degree_and_measurable_pairs.extended_ideal_generator
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (lt_irrefl _)]
    have hchain : ∀ j, k < j → j < G.n →
        probability_x (fun ω => G.piecewise_lift_or_scaled c₀ k j ω ≠ extended_degree_and_measurable_pairs.extended_ideal_generator G G.R j ω +
          (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.piecewise_lift_or_scaled c₀ k (j + 1) ω) ≤
            1 / (G.u : ℝ) := by
      intro j hkj hjn
      have e1 : G.piecewise_lift_or_scaled c₀ k j = G.small (G.scaled_R_element c₀) j := by
        unfold piecewise_lift_or_scaled; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have g_inverse_lipschitz : ∀ ω, extended_degree_and_measurable_pairs.extended_ideal_generator G G.R j ω = inv_apply_2 b (G.X j ω) := fun ω => by
        unfold extended_degree_and_measurable_pairs.extended_ideal_generator; rw [ite_eq_left hjn]
      have e2 : ∀ ω, (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.piecewise_lift_or_scaled c₀ k (j + 1) ω =
          G.π j * G.small (G.scaled_R_element c₀) (j + 1) ω := fun ω => by
        by_cases hj1 : j + 1 = G.n
        · have hs : G.small (G.scaled_R_element c₀) (j + 1) = G.scaled_R_element c₀ := by
            unfold small
            rw [show G.n - (j + 1) = 0 by omega]
            rfl
          have hh : G.piecewise_lift_or_scaled c₀ k (j + 1) = fun ω => inv_apply_2 b (G.R ω) := by
            unfold piecewise_lift_or_scaled; rw [ite_eq_right (by omega), ite_eq_left hj1]
          simp only [ite_eq_left hj1, hs, hh, scaled_R_element, mul_assoc]
        · have hh : G.piecewise_lift_or_scaled c₀ k (j + 1) = G.small (G.scaled_R_element c₀) (j + 1) := by
            unfold piecewise_lift_or_scaled; rw [ite_eq_right (by omega), ite_eq_right hj1]
          simp only [ite_eq_right hj1, hh, mul_one]
      refine le_trans (le_of_eq (modular_update_probability.probability_congr fun ω => ?_)) (G.small_element_error_bound hc hjn)
      rw [e1, g_inverse_lipschitz ω, e2 ω]
    obtain ⟨E, hE, sorted_enumeration_tail⟩ := quotient_recursive_approximation.main_approximation_bound_quotient_recursive_approximation b G.n k
      (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) hk
      (extended_degree_and_measurable_pairs.extended_ideal_generator G G.R) (G.piecewise_lift_or_scaled c₀ k) hF _ factorization_eq_2 (by positivity) diag_conjugator_low_eigenvalue htop hchain
    refine ⟨E, hE, le_trans sorted_enumeration_tail ?_⟩
    rw [extended_degree_and_measurable_pairs.sum_if_lt_eq]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hz : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.has_sesquilinear_decomposition := by positivity
    have hy : (G.n : ℝ) * (1 / G.u) ≤ ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) :=
      mul_le_mul (by linarith) (div_le_div_of_nonneg_right hd hu0.le) (by positivity) (by positivity)
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.has_sesquilinear_decomposition + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + 2 * (Fintype.card D * (m : ℝ) / G.has_sesquilinear_decomposition) +
          ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx]
  · obtain ⟨E, hE, -⟩ := integer_module_rank_bound (Fin (G.n + 1) → uniform_ball D m) (modular_update_probability.loc_const ())
    refine ⟨E, hE, le_trans (modular_update_probability.probability_at_most_one _) ?_⟩
    have h0 : (0 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by positivity
    have k_nonneg : (0 : ℝ) ≤ 2 * m / G.has_sesquilinear_decomposition := by positivity
    have quad_plus_a4_eq_zero : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.has_sesquilinear_decomposition + ((G.n : ℝ) + 1) / G.u := by
      rcases not_and_or.mp hm with h | h
      · have h1 : (1 : ℝ) ≤ m / G.B₀ := by
          rw [le_div_iff₀ hB, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by
          rw [mul_div_assoc]
          nlinarith
        linarith
      · have h1 : (1 : ℝ) ≤ m / G.has_sesquilinear_decomposition := by
          rw [le_div_iff₀ hQ, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * m / G.has_sesquilinear_decomposition := by
          rw [mul_div_assoc]
          linarith
        linarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

end field_data_structure_field_valuation_galois
end additive_combinatorics_sieve.Field
