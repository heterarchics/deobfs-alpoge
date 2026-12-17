import Proofs.polynomial_bound_statements
import Proofs.null_space_filtration_bounds
import Proofs.hilbert_nullstellensatz_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
variable [size_bound_class]

namespace evaluation_tower_height
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem ev_evaluation_simplicity [Fintype ι] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (i : Fin s)
    (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (pair_shift (κ := κ) (φ := Unit) (s := s) p n F) = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z F := by
  unfold pair_shift ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [dual_truncated_witt_component, tree_truncation_data.iterated_frobenius, truncated_witt_component, embed_bounded_vector, node_weight_hilbert_nullstellensatz_core]

theorem ev_agreement_on_support [Fintype ι] [Fintype κ] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ prefix_filter_set κ i, dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | twisted_determinant | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [prefix_filter_set, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [truncated_witt_component, hl, le_trans hl hij]
    · rfl
  simp only [dual_truncated_witt_component, tree_truncation_data.iterated_frobenius, key]

theorem sz_pos (k : ℕ) : (0 : ℝ) < size_bound_class.sz k := by exact_mod_cast (show 0 < size_bound_class.sz k by have := size_bound_class.sigma_tendsto_at_top k; omega)

end evaluation_tower_height

open evaluation_tower_height in
theorem over_conclusion_holds : evaluation_tower_height := by
  intro h1 h_aeval_invariance hloc h2 h_sub_ne_zero eval_sum_result ι κ _ _ n s k hι hκ quadratic_form_real_part_nonnegativity hnk h_indicator_sum p _ z ρ pl g τ γ x N dp dq hρ hp hN h_scaled_bound_7
    factorial_smul_divided_power sieve_nonzero_cond h_rules_length_le h_good_regime F hF
  by_contra kernel_nonzero
  obtain ⟨i, hi, G, hG, h_min_spec⟩ := evaluation_nonzero_witness_exists p _ τ γ _ z s F hF kernel_nonzero
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := h_indicator_sum.le
  have hθ := h_indicator_sum.pos
  have h_theta_bound_5 := h_indicator_sum.count
  have h_theta_bound_4 := accumulated_bound_less_than_one k s hk hsk
  have h_theta_bound_3 : (4 * k ^ 2 + 2 * k + 1) * k ≤ size_bound_class.sz k := by
    have := size_bound_class.sigma_tendsto_at_top k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have h_pos_n : 0 < N := lt_of_lt_of_le (sz_pos k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have ik_le_jk_plus_lk : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set evaluate_y_over_D := dual_truncated_witt_component (s := s) (k := k) n z ρ pl with hyv
  have quad_form_nonneg := h_sub_ne_zero ι κ n s k hι hκ quadratic_form_real_part_nonnegativity hnk h_indicator_sum p z ρ pl g τ γ x N h_good_regime (fun c => (hρ c).1) hp hN h_scaled_bound_7
    i' (fun _ => G) (fun _ => hG)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (evaluate_y_over_D (.inr (.inl L)))
      (∏ _a : Fin (floor_scaled_decay k s (i' + 1) N), pair_shift (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, ev_evaluation_simplicity z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ h_min_spec
  have hE := h_aeval_invariance p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N evaluate_y_over_D (.inr (.inl L)) (base_scale_factor k s) (rule_kernel_hilbert_nullstellensatz_core κ n x i')
    (∏ _a : Fin (floor_scaled_decay k s (i' + 1) N), pair_shift (κ := κ) (φ := Unit) (s := s) p n G) homogeneous_form_eval_diophantine_approximation_main_2 hθ
    (fun R hR => quad_form_nonneg R
      (membership_in_two_filtered_sets p _ (prefix_filter_set (ι := ι) (φ := Unit) κ i') h_pos_n.le (le_transcendence_size_parameter_3 hθ _) hR).1
      (membership_in_two_filtered_sets p _ (prefix_filter_set (ι := ι) (φ := Unit) κ i') h_pos_n.le (le_transcendence_size_parameter_4 k s _) hR).2)
  have hL : (boolean_formula.atom (move_type.t (.inr (.inl L)) Finset.univ (base_scale_factor k s)) :
      boolean_formula (move_type (diagram_energy_bounds ι κ Unit s) (message_type ι s (block_count_from_fintype ι n s k)))) = atom_construction_hilbert_nullstellensatz_core_2 κ n L := by
    simp only [atom_construction_hilbert_nullstellensatz_core_2, L, at_last_is_univ_transcendence_size_parameter hs]
  rw [hL] at hE
  have h_main_result_3 := eval_sum_result h1 hloc h2 ι κ n s k hι hκ quadratic_form_real_part_nonnegativity hnk h_indicator_sum p z ρ pl x N dp dq hρ hp hN h_scaled_bound_7
    factorial_smul_divided_power sieve_nonzero_cond h_rules_length_le i'
  have h_submodule_le : term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N evaluate_y_over_D (atom_construction_hilbert_nullstellensatz_core_2 κ n i') ≤ term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N evaluate_y_over_D (atom_construction_hilbert_nullstellensatz_core_2 κ n L) := by
    have hsub : prefix_filter_set (ι := ι) (φ := Unit) κ i' ⊆ prefix_filter_set (ι := ι) (φ := Unit) κ L := by
      rw [show prefix_filter_set (ι := ι) (φ := Unit) κ L = Finset.univ from at_last_is_univ_transcendence_size_parameter hs]; exact Finset.subset_univ _
    have hc := hloc p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (evaluate_y_over_D (.inr (.inl i'))) (evaluate_y_over_D (.inr (.inl L)))
      (prefix_filter_set (ι := ι) (φ := Unit) κ i') (prefix_filter_set (ι := ι) (φ := Unit) κ L) (base_scale_factor k s * N)
      (fun l hl j _ => by rw [hyv, ev_agreement_on_support z ρ pl i' L ik_le_jk_plus_lk l hl]) hsub
    exact Submodule.comap_mono hc
  have spectrum_map_comp := h1 p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N evaluate_y_over_D (atom_construction_hilbert_nullstellensatz_core_2 κ n L) (atom_construction_hilbert_nullstellensatz_core_2 κ n i') (rule_kernel_hilbert_nullstellensatz_core κ n x i')
  have house_zero_eq_zero_house_function_and_theta_polynomials := spectrum_map_comp.2.2.2.2.1 h_submodule_le
  have distance_triangle_ineq := spectrum_map_comp.2.2.2.2.2.1
  have hcard := card_bound_of (ι := ι) (κ := κ) (φ := Unit) hι hκ (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans h_theta_bound_3)).trans hN
  have hR := finrank_scaling_inequality (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hθ h_pos_n hb
  have hD := finrank_positive_for_prime_module p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) h_pos_n
  have ideal_restriction_norm_bound : (base_scale_factor k s / 2) ^ Fintype.card (tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) ≤
      (Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (weight_lt_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (base_scale_factor k s * N)) : ℝ) /
        Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have h_ih_result_2 : growth_factor_expr k s (i' : ℕ) / (size_bound_class.sz k : ℝ) ≤ growth_factor_expr k s s / (size_bound_class.sz k : ℝ) :=
    div_le_div_of_nonneg_right (monotone_in_index_transcendence_size_parameter (by simp only [i']; omega)) (sz_pos k).le
  linarith

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
