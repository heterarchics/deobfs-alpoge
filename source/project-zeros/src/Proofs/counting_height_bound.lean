module
public import Proofs.modular_gauss_sum_operations
public import Proofs.matrix_solution_transfer
public import Proofs.cardinality_matrix_decomposition
public import Proofs.log_card_product_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace main_counting_bound

theorem main_counting_bound_main_counting_bound_2 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (le_self_pow_one bounded_rat_expr : ι → ℕ) [∀ i, NeZero (le_self_pow_one i)]
      [∀ i, NeZero (bounded_rat_expr i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i))
      (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ le_self_pow_one i) → (∀ i, E.P ^ r ∣ bounded_rat_expr i) → (∀ i, bounded_rat_expr i * E.Υ ≤ le_self_pow_one i) → (∀ i, le_self_pow_one i * E.Υ ≤ E.top) →
      uniform_random_variable (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      uniform_random_variable (shifted_pair (fun ω i => modular_reduction_counting_independence.modular_linear_combination E G r D H i ω) (fun ω i => modular_reduction_counting_independence.modular_subtraction (X i) (D i) ω)) ∧
      (∀ i, probability_x (fun o => E.w.twisted_module_map 1 (modular_reduction_counting_independence.modular_matrix_action E G (modular_reduction_counting_independence.modular_linear_combination E G r D H)
          (fun l => modular_reduction_counting_independence.modular_subtraction (X l) (D l)) i) o ≠
          1 * E.w.twisted_module_map 1 (modular_reduction_counting_independence.modular_linear_combination E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) (modular_reduction_counting_independence.modular_subtraction (X l) (D l) o)) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i, vec_mod_q E.w.D (le_self_pow_one i))) ≤ E.sc.T ^ 2 := by
  intro κ
  obtain ⟨c₁, h₁⟩ := exceptional_set_estimate.bounded_exceptional_set_estimate (L := L) κ
  obtain ⟨c₂, h₂⟩ := log_card_product.log_card_product_bound_log_card_product (L := L) κ
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ r G le_self_pow_one bounded_rat_expr _ _ X D H hι hr hG det_bound_divisibility hX hD hq_remaining hqX hU
  exact ⟨matrix_solution_transfer.transfer_solution_via_matrix E r G le_self_pow_one bounded_rat_expr X D H hr det_bound_divisibility hD hU,
    h₁ E (hE.mono (le_max_left _ _)) r G le_self_pow_one bounded_rat_expr X D H hι hr hG det_bound_divisibility hX hD hq_remaining hqX hU,
    h₂ E (hE.mono (le_max_right _ _)) le_self_pow_one hι hqX⟩

end main_counting_bound

end spectral_character_approximation.main_structure_spectral_character_approximation

end
