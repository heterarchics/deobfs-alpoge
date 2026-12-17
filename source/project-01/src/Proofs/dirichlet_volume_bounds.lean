module

public import Proofs.frobenius_weighted_sandwich

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.rank_volume_bound
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem dirichlet_series_expansion (p : ℕ) (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) : graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul, Pi.one_apply, mul_one_div]

omit [DecidableEq ι] in
theorem mem_ball_iff_series_lt {p : ℕ} {N : ℝ} {a : graded_ideal_witt_constructions.spanning_communicator_condition dep} :
    a ∈ matrix_factorization_consequence (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (p : ℝ) ^ β.1.2) 0 0 N ↔ graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N := by
  rw [dirichlet_series_expansion]
  refine ⟨fun h => h.2.1, fun h => ⟨fun β => by positivity, h, ?_⟩⟩
  simp

theorem germ_bound_zero {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) : is_regular_at_valuation_homogeneous_polynomials_3 (0 : B → ℝ) c N = simplex_x B N := by
  ext x
  simp [simplex_x, is_regular_at_valuation_homogeneous_polynomials_3, hc]

variable (S : full_setup_structure dep)

theorem q_pow_ge_one (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem epsilon_le_one_rank_volume_bound : S.P.ε ≤ 1 := by
  have h := S.ok.epsilon_upper_bound_one_over_hundred
  have hb : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  nlinarith [S.ok.ε_pos]

theorem card_times_epsilon_le_one_hundredth : Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε ≤ 1 / 100 := by
  nlinarith [S.ok.epsilon_upper_bound_one_over_hundred, S.ok.ε_pos]

theorem radius_times_volume_bound : S.P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ≤ 2 * S.X.integral_operator_analytic S.P := by
  have h := (abs_le.1 S.x_eval_volume_approx_bound).1
  have h₀ : 0 ≤ S.P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) := mul_nonneg S.ok.r_pos.le measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (card_times_epsilon_le_one_hundredth S) h₀
  nlinarith

theorem exists_constant_volume_ncard_bound (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : full_setup_structure dep,
    S.weighted_product_of_powers * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ≤
        (matrix_factorization_consequence (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((matrix_factorization_consequence (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.weighted_product_of_powers * ((1 + C * S.P.ε) * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)) := by
  obtain ⟨C, hC, realized_L_lipschitz⟩ := uniform_volume_growth_constant (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
  set b : ℝ := ((Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℕ) : ℝ)
  have corollary_Q : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * b, mul_nonneg hC corollary_Q, fun S => ⟨weighted_finsupp_ncard_lower_bound (q_pow_ge_one S) (fun _ => le_rfl) 0 _, ?_⟩⟩
  have hN := S.ratio_pos_x
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.equiv_preserves_discriminant ▸ S.delta_at_least_eight
  have h_b_le_n : b / S.P.N ≤ b * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have h_card_bound : b ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (h_b_le_n.trans (card_times_epsilon_le_one_hundredth S))
    linarith
  refine (weighted_finsupp_ncard_upper_bound (q_pow_ge_one S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [germ_bound_zero (by positivity)]
  refine mul_le_mul_of_nonneg_left ((realized_L_lipschitz _ _ hN corollary_Q h_card_bound).1.trans ?_) S.weighted_product_of_powers_positive.le
  rw [mul_assoc]
  gcongr

theorem volume_lower_bound_for_sieve (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : full_setup_structure dep, ∃ V' : ℝ,
    S.weighted_product_of_powers * V' ≤ (matrix_factorization_consequence (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ∧ (1 - C * S.P.ε) * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, realized_L_lipschitz⟩ := uniform_volume_growth_constant (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
  set b : ℝ := ((Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℕ) : ℝ)
  have corollary_Q : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * (8 * b), by positivity, fun S => ?_⟩
  set s := 4 * b * S.P.Δ with hs
  have hN := S.ratio_pos_x
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.equiv_preserves_discriminant]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [card_times_epsilon_le_one_hundredth S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (S.P.N - s)) ≤ volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) :=
    simplex_volume_monotone le_rfl (by linarith)
  refine ⟨volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (S.P.N - s)), weighted_finsupp_ncard_lower_bound (q_pow_ge_one S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, hle, ?_⟩
  have h := (realized_L_lipschitz _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : C * (s / (S.P.N - s)) * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (S.P.N - s)) ≤
      C * (8 * b * S.P.ε) * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) := by gcongr
  linarith

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.rank_volume_bound
