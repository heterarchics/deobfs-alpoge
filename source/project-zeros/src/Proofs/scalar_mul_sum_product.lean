module

public import Proofs.spectral_frame_parameters
public import Proofs.product_equivariance_map
public import Proofs.crt_decomposition_independence
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.product_transform_stability.scalar_mul_sum_commute

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

variable {w : main_construction_data_additive_combinatorics_sieve}

theorem scalar_mul_sum_commutes {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • span_of_finset_pairwise s x = span_of_finset_pairwise s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [normed_smul_metric_space.smul_dist_add, ih]

end spectral_character_approximation.product_transform_stability.scalar_mul_sum_commute

namespace spectral_character_approximation.product_transform_stability

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

variable {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' ceiling_of_N : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (ceiling_of_N α)]

theorem scalar_mul_product_formula (X₁ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (E : ∀ k : σ × Fin N, product_finite_type → ZMod (ceiling_of_N k.1))
    (hU : uniform_random_variable (fun ω k => (X₁ k ω, E k ω))) (ρ : ℝ≥0) :
    ρ • w.build_mf_from_x1_e ch X₁ E = span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
      if k.1 ∈ ch then ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)) else (0 : w.A.M.F) := by
  have h_ae_linear : mutually_independent (fun k : σ × Fin N => shifted_pair (X₁ k) (E k)) :=
    (indep_pi_iff (E := fun k ω => (X₁ k ω, E k ω)).1 hU).2
  have hL : ∀ k, Loc (shifted_pair (X₁ k) (E k)) := h_ae_linear.1
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_ae_linear
    (x := fun k => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k))) fun k => ⟨loc_implies_of_construction (hL k), W_Z_satisfies_predicate (hL k)⟩
  unfold main_construction_data_additive_combinatorics_sieve.build_mf_from_x1_e
  rw [scalar_mul_sum_commute.scalar_mul_sum_commutes,
    crt_decomposition_independence_2.filter_sum_eq_if_sum cone_indep_bounds (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => cone_indep_bounds.smul ρ _ (hmem k)]

end spectral_character_approximation.product_transform_stability
