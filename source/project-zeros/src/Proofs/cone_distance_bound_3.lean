module

public import Proofs.shifted_pair_sum
public import Proofs.cone_decomposition_validity
public import Proofs.cone_convolution
public import Proofs.lattice_eval_orthogonal

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem cone_distance_bound_sieve_cone_convolution_main_constructions_3 (S : zeta_measure_structure D) {n : ℕ} {σ Γ Γ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    [Fintype Γ'] {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A α)) {ϱ : ℝ≥0}
    (h_kernel_cond : ∀ α, ∀ μ ∈ open_interval_one_to_p p, A α 0 μ ≤ ϱ) {B : partition_block} {G : product_finite_type → Γ} (hG : B.Is G) {G' : product_finite_type → Γ'} {η₁ η₂ η₃ : ℝ}
    (h₁ : dist (kernel_quotient_path_construction W G) (kernel_quotient_path_construction W G') ≤ η₁) {F : product_finite_type → σ → ZMod (p ^ n)} (hU : uniform_random_variable (shifted_pair F G')) {y : W.M.F}
    (hy : ∃ y₁ : W.M.F, stabilizer_of_coloring G' y₁ ∧ dist y y₁ ≤ η₃) (h_choose_4 : ∃ y₀ : W.M.F, B.is_pull_family y₀ ∧ dist y y₀ ≤ η₂)
    (h_witness_60 : ∃ z₀ : W.M.F, B.twisted_all_steps_in_complement W z₀ ∧ dist (additive_combinatorics_sieve.Cone.cone_module_from_family S n A F) z₀ ≤ η₂) (u : σ → (ZMod (p ^ n))ˣ)
    (φ : σ → Γ' → ZMod (p ^ n)) :
    dist (single_step W B ϱ (y ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)))
      (y ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n A F) ≤ 2 * ϱ * η₁ + 2 * η₃ + 4 * η₂ := by
  obtain ⟨y₁, hy₁, hy_eq⟩ := hy
  obtain ⟨y₀, hy₀, h_y0_prop⟩ := h_choose_4
  obtain ⟨z₀, hz₀, h_z_bound⟩ := h_witness_60
  have h_degree_bound_28 := affine_cone_convolution_invariance S hA h_kernel_cond hU hy₁ u φ
  generalize additive_combinatorics_sieve.Cone.cone_module_from_family S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)) = v at h_degree_bound_28 ⊢
  generalize additive_combinatorics_sieve.Cone.cone_module_from_family S n A F = m at h_degree_bound_28 h_z_bound ⊢
  have ho := (partition_block.top_relation (W := W) B).smul ϱ
  have left_cancellation_x : single_step W B ϱ (y₀ ⊞₂ z₀) = y₀ ⊞₂ z₀ :=
    ho.between_add_n_identity (ho.between_add_closed ((partition_block.top_relation B).mirror_smul_pair (partition_block.predicate_implies_measure_equality hy₀) ϱ)
      ((partition_block.top_relation B).mirror_smul_pair (partition_block.separation_under_open_subset hz₀) ϱ))
  have h_norm_bound_13 : ∀ a b : W.M.F, dist (single_step W B ϱ a) (single_step W B ϱ b) ≤ dist a b := fun a b => by
    unfold single_step
    refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have htop : B.top W = kernel_quotient_path_construction W G := hG.top
  have hswap : dist (ϱ • kernel_quotient_path_construction W G) (ϱ • kernel_quotient_path_construction W G') ≤ ϱ * η₁ := by
    rw [normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left h₁ ϱ.coe_nonneg
  have d1 : dist (single_step W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • kernel_quotient_path_construction W G') ⊞₂ ϱ • B.tag_negate W) ≤ η₃ + ϱ * η₁ := by
    rw [← h_degree_bound_28]
    unfold single_step
    rw [htop]
    refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans (add_le_add ?_ hswap)
    refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact hy_eq
  have d2 : dist ((y₁ ⊞₂ m ⊞₂ ϱ • kernel_quotient_path_construction W G') ⊞₂ ϱ • B.tag_negate W) (single_step W B ϱ (y ⊞₂ m)) ≤ η₃ + ϱ * η₁ := by
    unfold single_step
    rw [htop]
    refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans (add_le_add ?_ (by rw [dist_comm]; exact hswap))
    refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact hy_eq
  have d3 : dist (single_step W B ϱ (y ⊞₂ m)) (y ⊞₂ m) ≤ 4 * η₂ := by
    have h1 : dist (y ⊞₂ m) (y₀ ⊞₂ z₀) ≤ 2 * η₂ := (normed_smul_metric_space.op_lipschitz _ _ _ _).trans (by linarith)
    calc dist (single_step W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
        ≤ dist (single_step W B ϱ (y ⊞₂ m)) (single_step W B ϱ (y₀ ⊞₂ z₀)) + dist (y₀ ⊞₂ z₀) (y ⊞₂ m) := by
          rw [left_cancellation_x]
          exact dist_triangle _ _ _
      _ ≤ 2 * η₂ + 2 * η₂ := add_le_add ((h_norm_bound_13 _ _).trans h1) (by rw [dist_comm]; exact h1)
      _ = 4 * η₂ := by ring
  have h4 := dist_triangle4 (single_step W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • kernel_quotient_path_construction W G') ⊞₂ ϱ • B.tag_negate W)
    (single_step W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
  linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
