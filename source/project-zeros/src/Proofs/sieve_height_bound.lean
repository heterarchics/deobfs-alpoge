module

public import Proofs.p_adic_sieve_approximation
public import Proofs.cone_error_bound_2
public import Proofs.upper_triangular_shear
import Proofs.sqrt_sum_approximation_bound
import Proofs.tower_eval_smooth_bounds
import Proofs.unipotent_matrix_counting

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {n : ℕ} {T homogeneous_approximation lo hi h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → product_finite_type → ℤ) (c : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k)

def error_bound_expression_additive_combinatorics_sieve (homogeneous_approximation T τ e₁ : ℝ) (card k : ℕ) : ℝ :=
  error_term_bound_additive_combinatorics_sieve homogeneous_approximation T τ card k + 100 * k ^ 2 * (e₁ + 3) * homogeneous_approximation * T + 10 * homogeneous_approximation ^ 2 * T + 1

def ceiling_w_squared_T_squared (homogeneous_approximation T : ℝ) : ℕ := ⌈homogeneous_approximation ^ 2 * T ^ 2⌉₊

theorem main_height_bound_theorem_additive_combinatorics_sieve (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α))
    (homogeneous_approx_bound : 100 ≤ homogeneous_approximation) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ homogeneous_approximation) (he₁ : e₁ ≤ homogeneous_approximation)
    (approx_bound_2 : homogeneous_approximation ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg)
    (prime_lower_bound : ∀ P ∈ ω.S, h_lo_nonneg ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ homogeneous_approximation) (hV : ∀ α, Loc (V α))
    (evasion_condition : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V)
    (hτ : 0 ≤ τ) (tau_le_bound : τ ≤ tau_val) (h_bound_11 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * tau_val ≤ 1 / 2)
    (hc : Function.Injective c) (nonvanishing_log_representation : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (injective_mod_p : ω.weight_exception_sum_bound ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = foldr_update (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (almost_every : ∀ v, ω.weight_exception_sum_bound ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
      dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    0 ≤ sum_additive_combinatorics_sieve_2 n b ∧ √(sum_additive_combinatorics_sieve_2 n b) ≤ homogeneous_approximation * T ∧ (∀ v, norm_from_origin (D.z v) ≤ √(sum_additive_combinatorics_sieve_2 n b) + e₁) ∧
    (k : ℝ) ^ 2 * sum_additive_combinatorics_sieve_2 n b - 2 * k * integrated_difference_real n (b none) (b (some (.inr j))) -
        error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤ norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ^ 2 ∧
    ∀ matrix_block_diagonal_support : partition_block, norm_from_origin (matrix_block_diagonal_support.top w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 ≤ 3 * T → ∀ v,
      -(sum_additive_combinatorics_sieve_3 n (fun b' : σ₁ => b (some (.inr b'))) + (single_weight_integral_sum n (b none) +
        sum_additive_combinatorics_sieve_3 n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        inner_product_form (D.z v) (matrix_block_diagonal_support.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := by
  have h1 := tower_evaluation_and_smoothed_bounds.main_approximation_bound_tower_evaluation_and_smoothed_bounds w j b V c D hT hn hcard hb homogeneous_approx_bound b_le_approximation he₁ approx_bound_2 hsupp prime_lower_bound hint hk sieve_nonzero_cond hlo hlh hhi hV evasion_condition hτ tau_le_bound h_bound_11 hc nonvanishing_log_representation injective_mod_p hg hR hfin hD almost_every hε hΛ
  exact ⟨h1.1, h1.2.1, h1.2.2, tower_evaluation_and_smoothed_bounds.main_counting_bound_tower_evaluation_and_smoothed_bounds w j b V c D hT hn hcard hb homogeneous_approx_bound b_le_approximation he₁ approx_bound_2 hsupp prime_lower_bound hint hk sieve_nonzero_cond hlo hlh hhi hV evasion_condition hτ tau_le_bound h_bound_11 hc nonvanishing_log_representation injective_mod_p hg hR hfin hD almost_every hε hΛ,
    tower_evaluation_and_smoothed_bounds.main_lower_bound_theorem_tower_evaluation_and_smoothed_bounds w j b V c D hT hn hcard hb homogeneous_approx_bound b_le_approximation he₁ approx_bound_2 hsupp prime_lower_bound hint hk sieve_nonzero_cond hlo hlh hhi hV evasion_condition hτ tau_le_bound h_bound_11 hc nonvanishing_log_representation injective_mod_p hg hR hfin hD almost_every hε hΛ⟩

end additive_combinatorics_sieve
