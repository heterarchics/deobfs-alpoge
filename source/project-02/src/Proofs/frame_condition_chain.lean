import Proofs.schmidt_frame_properties
import Proofs.good_element_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val NumberField
open scoped Classical NNReal

theorem frame_condition_monotone (hp : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] {g n₀ n₁ N₀ m s r : ℕ}
    {X : Frame dual_algebraic_closure_Q K} {b : Fin s → dual_algebraic_closure_Q} {e : ∀ w, Fin (dim g w) → K} {u : Fin r → Fin s → dual_algebraic_closure_Q}
    {ε ε' A A' : ℝ} (h : MainConclusion g n₀ n₁ N₀ m X b e u ε A) (hε : ε ≤ ε') (hA : A ≤ A') :
    MainConclusion g n₀ n₁ N₀ m X b e u ε' A' := by
  intro f hf
  obtain ⟨Z, morphism_evaluation_at_points⟩ := h f hf
  refine ⟨Z, fun E _ _ _ T c q hh y l h_pow_le_e hc hq hu hy hl hpd hinf hfin => ?_⟩
  have h0 : 0 ≤ hh := (ht_nonneg_height_degree_bounds_3 hp _).trans hq
  have hE : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  exact (morphism_evaluation_at_points E T c q hh y l h_pow_le_e hc hq hu hy hl hpd hinf hfin).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hA (mul_le_mul_of_nonneg_right hε h0)) hE))

theorem main_prop_chain_m_holds : main_approximation_implication_chain := by
  intro hp h_basis_ext h2 g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h0, h1, h_bound_22, A, hA⟩ := h2 g n hg
  obtain ⟨local_chart_independence_structure, h_nonneg_25, h_chart_def⟩ := h_basis_ext g ((N₀ + 1) ^ 2)
  refine ⟨n₀, n₁, N₀, max A₀ 0 + local_chart_independence_structure * max A₀ 0 + 1, h0, h1, h_bound_22,
    fun m s n' p ε => local_chart_independence_structure + A m s n' p (min ε 1), ?_⟩
  intro F K _ _ _ _ _ _ C h_le_add
  obtain ⟨X, s, b, e, V, hS, hH, hM⟩ := hA F K C h_le_add
  have h_alg_indep_apply : 0 ≤ C.H + 1 := by have := ht_nonneg_height_degree_bounds_3 hp (fun m : C.G.support => C.G.coeff m); unfold integral_data.H; linarith
  have hB : 0 ≤ max A₀ 0 := le_max_right _ _
  have hBA : A₀ ≤ max A₀ 0 + local_chart_independence_structure * max A₀ 0 + 1 := by
    have := le_max_left A₀ 0; have := mul_nonneg h_nonneg_25 hB; linarith
  have hV : V ≤ local_chart_independence_structure * (ht b + 1) := h_chart_def K X s b V hS.branch ((existence_bound_main_conjecture_and_valuation_frame hS.card 1).2 _ le_rfl) hH
  have hb : ht b ≤ max A₀ 0 * (C.H + 1) :=
    hS.height.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_alg_indep_apply)
  have hF : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  obtain ⟨M, omega1_relation, rho_edge_bound, h_power_ineq_2⟩ := hS.of_target
  refine ⟨X, s, b, e, ⟨hS.branch, hS.card, hS.ne, hS.upper_range_set_is_closed, hS.rat,
    hS.height.trans (mul_le_mul_of_nonneg_right hBA h_alg_indep_apply),
    ⟨M, omega1_relation, rho_edge_bound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBA h_alg_indep_apply) hF), h_power_ineq_2⟩⟩,
    fun m hm r n' p u hu ε hε => ?_⟩
  have key : V + min ε 1 * (C.H + 1) + A m s n' p (min ε 1) ≤
      (max A₀ 0 + local_chart_independence_structure * max A₀ 0 + 1) * (C.H + 1) + (local_chart_independence_structure + A m s n' p (min ε 1)) := by
    have e1 := mul_le_mul_of_nonneg_left hb h_nonneg_25
    have e2 := mul_le_mul_of_nonneg_right (min_le_right ε 1) h_alg_indep_apply
    have eval_one_neg_three_sum_twelve := mul_nonneg hB h_alg_indep_apply
    nlinarith
  exact frame_condition_monotone hp (hM m hm r n' p u hu (min ε 1) (lt_min hε one_pos)) (min_le_left _ _) key

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
