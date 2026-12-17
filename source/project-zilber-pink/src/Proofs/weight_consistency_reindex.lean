module
public import Proofs.galois_field_property
public import Proofs.weighted_indicator_integral

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.weight_consistency_reindexing

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem of_weight_consistency_reindexing (g : Parameters) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.consistent_weighting (g.interval_indicator_sum i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.scaled_indicator i →
      ∀ i', (g.scaled_indicator i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem
        (fun h' => Set.disjoint_left.mp (additive_combinatorics_sieve.weighted_indicator_integral.sequence_sets_disjoint g hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold Parameters.interval_indicator_sum
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold Parameters.interval_indicator_sum
    split_ifs
    · exact Finset.sum_eq_zero fun i hi =>
        Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem under_injective_reindexing (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) {ν : Type} (algebraic_closure_Q_in_C : ν → ℕ) (hQ : ∀ γ, K.weak_norm_condition (algebraic_closure_Q_in_C γ))
    (pos : κ → ν) (hpos : Function.Injective pos) :
    K.bounded_family_condition algebraic_closure_Q_in_C (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ fun α => auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) := by
  classical
  have hP : (1 : ℝ) ≤ (prime_ideal_degree p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have h_q_plus_one_bound : (1 : ℝ) ≤ prime_power_exponent p := one_le_pow₀ hP
  have house_zero_eq_zero_house_function_and_theta_polynomials : decreasing_truncated_sequence_prop sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.consistent_weighting (0 : ℕ → ℝ → ℝ≥0) ∧
      ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
    ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
  refine ⟨fun i => ?_, hQ⟩
  rcases i with ⟨x, τ⟩
  simp only [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset]
  split_ifs with h
  · by_cases hx : ∃ α, pos α = x
    · obtain ⟨α, rfl⟩ := hx
      rw [hpos.extend_apply]
      obtain ⟨-, ⟨hm, hb, hd, hz⟩, hle, -⟩ := sieve_step_bound g (K.iA α) h_q_plus_one_bound
      exact ⟨⟨hm, hb, hd, fun m hm' => hz m (le_trans sc.n_at_least_one hm')⟩,
        of_weight_consistency_reindexing g (K.threshold_le α), hle⟩
    · rw [Function.extend_apply' _ _ _ hx]
      exact house_zero_eq_zero_house_function_and_theta_polynomials
  · exact house_zero_eq_zero_house_function_and_theta_polynomials

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.weight_consistency_reindexing
