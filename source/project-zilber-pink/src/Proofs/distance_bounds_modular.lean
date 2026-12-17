module
public import Proofs.lifting_data_existence
public import Proofs.entropy_distance_bounds
public import Proofs.zmod_encoding_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem lifting_data_structure_additive_combinatorics_sieve.dist_W_triangle_bound {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (boolean_component_weight : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (h_apply_11 : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg)) {τ : ℝ} (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : lifting_data_structure_additive_combinatorics_sieve p n H N' v convolution_arg_2 convolution_arg τ) {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) :
    dist (gamma_condition W (combined_modular_function_with_weight H N' v)) (gamma_condition W (pair_height_add L.E₁ L.R)) ≤ 2 * sqrt_three_tau_power_plus_tau_h τ (2 * Real.log (H * N') + 2) ∧
      dist (gamma_condition W (combined_modular_function_with_weight H N' (v + p)))
        (gamma_condition W (pair_height_add (fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) L.R')) ≤
          2 * sqrt_three_tau_power_plus_tau_h τ (2 * Real.log (H * N') + 2) ∧
      dist (gamma_condition W (coordinate_projection_probabilistic_independence_bounds (three_element_test_set H N'))) (gamma_condition W fun o => (L.E₁ o, convolution_arg o, L.R o, L.R' o)) ≤
        2 * sqrt_three_tau_power_plus_tau_h τ (2 * Real.log (H * N') + 2) := by
  have h_unit_inverse : (H' : ℤ) ≤ H := by exact_mod_cast h_apply_11
  have h_alg_indep_apply : (0 : ℤ) ≤ H := by positivity
  have height_pos_x : (0 : ℤ) ≤ H' := by positivity
  have hc : p ^ (n + 1) * carry_count_bound_additive_combinatorics_sieve p n H N' ≤ H * N' := Nat.mul_div_le (H * N') (p ^ (n + 1))
  have hv1 : |v| ≤ 3 * (H : ℤ) := by linarith
  have global_presentation_existence_conjecture_trivial : |v + (p : ℤ)| ≤ 3 * (H : ℤ) := by
    obtain ⟨a, b⟩ := abs_le.mp hv'
    rw [abs_le]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · exact dist_bound_via_encoding W hH hN (is_loc_additive_combinatorics_sieve H N' v) (bounded_range hH hN hv1) (E := L.E₁) (R := L.R)
      (modular_update_probability.loc_pair_fst_snd L.equiv_extension_preserves_injectivity.1 (modular_update_probability.loc_const ()) fun t _ => (t.1, t.2.2.1)) hc h_tau0_nonneg L.dec
  · exact dist_bound_via_encoding W hH hN (is_loc_additive_combinatorics_sieve H N' (v + p)) (bounded_range hH hN global_presentation_existence_conjecture_trivial)
      (E := fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) (R := L.R')
      (modular_update_probability.loc_pair_fst_snd L.equiv_extension_preserves_injectivity.1 (modular_update_probability.loc_const ()) fun t _ => (t.1 + (p : ZMod (p ^ (n + 1))) * t.2.1, t.2.2.2)) hc h_tau0_nonneg
      L.eigenvalue_2_decomposition_partial
  · obtain ⟨f, g, hf, hg⟩ := L.top
    have hT : Loc (coordinate_projection_probabilistic_independence_bounds (three_element_test_set H N')) := ⟨three_element_test_set H N', by
      intro x y h
      exact funext fun m => h m m.2⟩
    have hX : Loc fun o => (L.E₁ o, convolution_arg o, L.R o, L.R' o) :=
      modular_update_probability.loc_pair_fst_snd L.equiv_extension_preserves_injectivity.1 h_box_reduction.1 fun t e => (t.1, e.2, t.2.2.1, t.2.2.2)
    have hM : 1 ≤ H * N' := by nlinarith
    have nonvanishing_log_representation : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
      intro k hk
      have := log_k_bound_by_m hM hk
      push_cast at this
      exact this
    refine distance_bound_via_mutual_maps W hT hX f g Finset.univ Finset.univ (fun _ => Finset.mem_univ _)
      (fun _ => Finset.mem_univ _) h_tau0_nonneg hf hg (nonvanishing_log_representation _ ?_) (nonvanishing_log_representation _ ?_)
    · rw [Finset.card_univ, dependent_fin_card_eq hH hN]
      calc H * (N' * N') = (H * N') * N' := by ring
        _ ≤ (H * N') * (H * N') := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left N' (by omega))
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card,
        Fintype.card_fin]
      have hpn : p ^ n ≤ p ^ (n + 1) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne p)) (Nat.le_succ n)
      have h1 : p ^ n * carry_count_bound_additive_combinatorics_sieve p n H N' ≤ H * N' := (Nat.mul_le_mul_right _ hpn).trans hc
      have h2 := Nat.mul_le_mul hc h1
      calc p ^ (n + 1) * (p ^ n * (carry_count_bound_additive_combinatorics_sieve p n H N' * carry_count_bound_additive_combinatorics_sieve p n H N'))
          = (p ^ (n + 1) * carry_count_bound_additive_combinatorics_sieve p n H N') * (p ^ n * carry_count_bound_additive_combinatorics_sieve p n H N') := by ring
        _ ≤ (H * N') * (H * N') := h2
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))

end additive_combinatorics_sieve
