module

public import Proofs.frobenius_weighted_sandwich

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.rank_volume_bound
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem series_expansion_formula (p : ℕ) (a : graded_ideal_witt_constructions.spanning_communicator_condition dep) :
    graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [div_eq_mul_inv]

omit [DecidableEq ι] in
theorem x_in_eigenspace {p : ℕ} {N : ℝ} {a : graded_ideal_witt_constructions.spanning_communicator_condition dep} :
    a ∈ special_mu_set (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (p : ℝ) ^ β.1.2) 0 0 N ↔
      graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N := by
  simp only [special_mu_set, structure_morphism, Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl,
    and_true, series_expansion_formula]
  exact and_iff_right fun β => by positivity

theorem zero_function_weighted_count {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) :
    structure_morphism (0 : B → ℝ) c N = simplex_x B N := by
  ext x
  simp [structure_morphism, simplex_x, hc]

variable (S : full_setup_structure dep)

theorem q_pow_ge_one (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.mpr S.hp.out.one_le)

theorem epsilon_bound_at_most_one : S.P.ε ≤ 1 := by
  nlinarith [S.ok.epsilon_at_most_one_over_hundred, S.ok.ε_pos,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))]

theorem cardinality_times_epsilon_bounded : Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε ≤ 1 / 100 := by
  linarith [S.ok.epsilon_at_most_one_over_hundred, S.ok.ε_pos]

theorem volume_times_radius_le_two_x : S.P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ≤ 2 * S.X.p_adic_prime_nonzero S.P := by
  have h0 : 0 ≤ S.P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) :=
    mul_nonneg S.ok.r_pos.le measureReal_nonneg
  nlinarith [(abs_le.mp S.x_approximates_r_times_volume).1, mul_le_mul_of_nonneg_right (cardinality_times_epsilon_bounded S) h0]

theorem lattice_point_count_sandwich (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : full_setup_structure dep,
    S.weighted_product_of_powers * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ≤
        (special_mu_set (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((special_mu_set (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.weighted_product_of_powers * ((1 + C * S.P.ε) * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N)) := by
  obtain ⟨C, hC, hl⟩ := lipschitz_volume_growth (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
  refine ⟨C * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep), by positivity, fun S =>
    ⟨volume_upper_bound_by_count (q_pow_ge_one S) (fun _ => le_rfl) 0 S.P.N, ?_⟩⟩
  have h1 := count_lower_bound_by_volume (τ := 0) (q_pow_ge_one S) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 S.P.N
  rw [zero_function_weighted_count (c := 0 + (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ)) (by positivity)] at h1
  have hx : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) / S.P.N ≤
      Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε := by
    rw [div_le_iff₀ S.ratio_pos_x, mul_assoc, ← S.ok.equiv_preserves_discriminant]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [S.delta_at_least_eight])
  obtain ⟨hlip, -⟩ := hl S.P.N _ S.ratio_pos_x (Nat.cast_nonneg _)
    ((div_le_one S.ratio_pos_x).mp (hx.trans ((cardinality_times_epsilon_bounded S).trans (by norm_num))))
  refine h1.trans (mul_le_mul_of_nonneg_left (hlip.trans
    (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)) S.positive_frobenius_weighted_sandwich.le)
  nlinarith [mul_le_mul_of_nonneg_left hx hC]

theorem shrunk_volume_sandwich (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : full_setup_structure dep, ∃ V' : ℝ,
    S.weighted_product_of_powers * V' ≤ (special_mu_set (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ∧
        (1 - C * S.P.ε) * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, hl⟩ := lipschitz_volume_growth (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
  refine ⟨8 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * C, by positivity, fun S => ?_⟩
  have hs' : 4 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * S.P.Δ =
      4 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) * S.P.N := by rw [S.ok.equiv_preserves_discriminant]; ring
  generalize 4 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * S.P.Δ = s at hs' ⊢
  have hN := S.ratio_pos_x
  have hu : 0 ≤ (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * S.P.ε :=
    mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  have hb := cardinality_times_epsilon_bounded S
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by nlinarith [mul_le_mul_of_nonneg_right hb hN.le]
  obtain ⟨hlip, -⟩ := hl (S.P.N - s) s (by linarith) hs0 (by linarith)
  rw [sub_add_cancel] at hlip
  refine ⟨volume.real (simplex_x _ (S.P.N - s)), volume_upper_bound_by_count (q_pow_ge_one S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, volume_monotone_in_c_N le_rfl (by linarith), ?_⟩
  have hx : s / (S.P.N - s) ≤ 8 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hu hN.le)]
  have hW : volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (S.P.N - s)) ≤
      volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) S.P.N) :=
    volume_monotone_in_c_N le_rfl (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hx hC
  have h2 : 0 ≤ C * (8 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.ε)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 (measureReal_nonneg (μ := volume)
      (s := simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (S.P.N - s))), mul_le_mul_of_nonneg_left hW h2]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.rank_volume_bound
