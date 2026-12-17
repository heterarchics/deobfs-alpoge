module
public import Proofs.extended_index_valuation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.valuation_weight_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem no_duplicate_measure_in_g {g : Parameters} {i j : ℕ} (h : i < j) {μ : ℝ} (hi : μ ∈ g.scaled_indicator i)
    (hj : μ ∈ g.scaled_indicator j) : False := by
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hi hj
  have hij : (i : ℝ) + 1 ≤ j := by
    have := Nat.succ_le_of_lt h
    exact_mod_cast this
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hij g.h_eta_pos_3.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_pos_x.le
  linarith [hi.2, hj.1]

private theorem preserves_property_under_truncation {g : Parameters} (T : ℝ) {a : ℕ → ℝ → ℝ≥0} (h : g.consistent_weighting a) :
    (increase_K_by_log_T g T).consistent_weighting a := by
  obtain ⟨h1, h2⟩ := h
  have hz : ∀ m μ i, g.K ≤ i → μ ∈ g.scaled_indicator i → a m μ = 0 := by
    intro m μ i hi hμ
    refine h2 m μ fun j hj log_height_bound_4 => ?_
    exact no_duplicate_measure_in_g (lt_of_lt_of_le hj hi) log_height_bound_4 hμ
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i ?_⟩
  · by_cases hK : i < g.K
    · exact h1 m i hK μ hμ μ' hμ'
    · rw [hz m μ i (not_lt.mp hK) hμ, hz m μ' i (not_lt.mp hK) hμ']
  · exact lt_of_lt_of_le hi (Nat.le_add_right _ _)

theorem constructed_sequence_properties (g : Parameters) (T : ℝ) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (hn : 1 ≤ n) (κ : Type) (Ps : Finset (transcendental_witness L))
    (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (h_key_3 : ∀ α i, (S α).f i ≤ n)
    (hbelow : ∀ α i, iA α ≤ i → (S α).f i = 0) (i : extended_index_type_main_existence_theorem κ Ps n × (L ≃ₐ[ℚ] L)) :
    decreasing_truncated_sequence_prop n (valuation_weight_function g σ n iA commuting_subalgebra_def S i) ∧ (increase_K_by_log_T g T).consistent_weighting (valuation_weight_function g σ n iA commuting_subalgebra_def S i) ∧
      ∀ m μ, valuation_weight_function g σ n iA commuting_subalgebra_def S i m μ ≤ 1 := by
  have hgen : ∀ approx_condition_A : CoefficientData g, (∀ k, approx_condition_A.f k ≤ n) →
      decreasing_truncated_sequence_prop n approx_condition_A.iterative_join ∧ (increase_K_by_log_T g T).consistent_weighting approx_condition_A.iterative_join ∧ ∀ m μ, approx_condition_A.iterative_join m μ ≤ 1 :=
    fun approx_condition_A h => ⟨approx_condition_A.S_is h, preserves_property_under_truncation T approx_condition_A.S_satisfies_additive_combinatorics_sieve, approx_condition_A.S_bounded_by_one⟩
  obtain ⟨γ, τ'⟩ := i
  cases γ with
  | inl α =>
    simp only [valuation_weight_function]
    refine hgen _ fun k => ?_
    simp only [combine_valuations, Parameters.interval_indicator_function]
    have h1 := h_key_3 α k
    rcases Nat.lt_or_ge k (iA α) with hk | hk
    · split_ifs <;> omega
    · have h2 := hbelow α k hk
      split_ifs <;> omega
  | inr x =>
    by_cases hσ : σ = 1
    · simp only [valuation_weight_function, if_pos hσ]
      refine ⟨⟨fun _ => ?_, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
      exact measurable_const
    · simp only [valuation_weight_function, if_neg hσ]
      refine hgen _ fun k => ?_
      obtain ⟨h1, h2, h3⟩ := operator_component_bounds g hσ n (iA x.2.1) (commuting_subalgebra_def x.2.1) (shifted_index_lower_bound g (iA x.2.1) (prime_ideal_degree x.1.1))
        (S x.2.1) (h_key_3 x.2.1) (x.2.2.1 + 1) k
      by_cases e1 : τ' = σ
      · rw [e1]; exact h1
      · by_cases e2 : τ' = 1
        · rw [e2]; exact h2.trans hn
        · rw [h3 τ' e2 e1]; exact Nat.zero_le n

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.valuation_weight_bounds
