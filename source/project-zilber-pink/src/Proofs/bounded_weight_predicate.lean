module
public import Proofs.extended_index_valuation
public import Proofs.truncation_approximation_existence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure.field_inr_case_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem base_case_zero_function (n : ℕ) : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem component_bound_by_one (g : Parameters) (n iA commuting_subalgebra_def j i : ℕ) : (conditional_element_construction g n iA commuting_subalgebra_def j).f i ≤ 1 := by
  unfold conditional_element_construction
  split_ifs
  · simp only [Parameters.interval_indicator_function]
    split_ifs <;> omega
  · simp [trivial_element_of]

theorem bounded_by_f_i (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : conditional_f_adjustment n iL f j i ≤ f i := by
  unfold conditional_f_adjustment
  split_ifs <;> omega

theorem predicate_holds_for_inr_case {g : Parameters} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (transcendental_witness L)} (iA commuting_subalgebra_def : κ → ℕ)
    (S : κ → CoefficientData g) (hS : ∀ α i, (S α).f i ≤ n) (hn : 1 ≤ n) (x : Ps × κ × Fin (2 * n + 1))
    (τ' : L ≃ₐ[ℚ] L) : decreasing_truncated_sequence_prop n (valuation_weight_function (Ps := Ps) g σ n iA commuting_subalgebra_def S (Sum.inr x, τ')) := by
  simp only [valuation_weight_function]
  split_ifs with hσ
  · exact base_case_zero_function n
  · refine CoefficientData.S_is _ fun i => ?_
    have h1 := component_bound_by_one g n (iA x.2.1) (commuting_subalgebra_def x.2.1) (x.2.2.1 + 1) i
    have h2 := (bounded_by_f_i n (shifted_index_lower_bound g (iA x.2.1) (prime_ideal_degree x.1.1)) (S x.2.1).f (x.2.2.1 + 1) i).trans
      (hS x.2.1 i)
    simp only [g_interpolation_def, combine_valuations, trivial_element_of]
    split_ifs with ha hb hb
    · exact absurd (hb.symm.trans ha) hσ
    · omega
    · omega
    · omega

theorem weight_predicate_for_inr_case {g : Parameters} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (transcendental_witness L)} (iA commuting_subalgebra_def : κ → ℕ)
    (S : κ → CoefficientData g) (T : ℝ) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) :
    (increase_K_by_log_T g T).consistent_weighting (valuation_weight_function (Ps := Ps) g σ n iA commuting_subalgebra_def S (Sum.inr x, τ')) := by
  simp only [valuation_weight_function]
  split_ifs with hσ
  · exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact truncation_preserves_approximation_main_existence_theorem (CoefficientData.S_satisfies_additive_combinatorics_sieve _)

theorem evaluation_bounded_by_one_inr {g : Parameters} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (transcendental_witness L)} (iA commuting_subalgebra_def : κ → ℕ)
    (S : κ → CoefficientData g) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) (m : ℕ) (μ : ℝ) :
    valuation_weight_function (Ps := Ps) g σ n iA commuting_subalgebra_def S (Sum.inr x, τ') m μ ≤ 1 := by
  simp only [valuation_weight_function]
  split_ifs with hσ
  · simp
  · exact CoefficientData.S_bounded_by_one _ m μ

theorem last_index_vanishes {g : Parameters} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (transcendental_witness L)} (iA commuting_subalgebra_def : κ → ℕ)
    (S : κ → CoefficientData g) (hS : ∀ α i, (S α).f i ≤ n) (p : Ps) (α : κ) (τ' : L ≃ₐ[ℚ] L) :
    valuation_weight_function (Ps := Ps) g σ n iA commuting_subalgebra_def S (Sum.inr (p, α, Fin.last (2 * n)), τ') = 0 := by
  simp only [valuation_weight_function, Fin.val_last]
  split_ifs with hσ
  · rfl
  · have h0 := operator_vanishes_at_odd_bound g σ n (iA α) (commuting_subalgebra_def α) (shifted_index_lower_bound g (iA α) (prime_ideal_degree (p : transcendental_witness L))) (S α) (hS α) τ'
    funext m μ
    simp only [CoefficientData.iterative_join, h0, Nat.not_lt_zero, if_false, Finset.sum_const_zero, Pi.zero_apply]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure.field_inr_case_bounds
