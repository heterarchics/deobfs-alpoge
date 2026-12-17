module

public import Proofs.crt_zmod_pair_embedding
public import Proofs.valuation_ordering_property

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.independence_and_le_transport

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem distribution_shift_bound {w : main_construction_data_additive_combinatorics_sieve} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' ceiling_of_N : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (ceiling_of_N α)]
    (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {S Λ e : ℝ} (h : valuation_ordering_property y S Λ e)
    (hS : Real.log (Fintype.card (chinese_remainder_ch_type N ch q ceiling_of_N)) ≤ S) :
    valuation_ordering_property (lifted_approximation_map N ch q q' ceiling_of_N y ρ) S (Λ + 2 * ρ) e := by
  classical
  have hcomap : ∀ {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (ξ : approximation_data_field_sieve_construction w Γ) (f : Γ' → Γ)
      (hf : ∀ X : product_finite_type → Γ', uniform_random_variable X → uniform_random_variable fun o => f (X o)) {Λ' e' : ℝ},
      valuation_ordering_property ξ S Λ' e' → valuation_ordering_property (ξ.preimage_2 f hf) S Λ' e' := by
    intro Γ Γ' _ _ ξ f hf Λ' e' hξ X X' hX hX' τ h0 h1 hτ
    refine hξ _ _ (hf X hX) (hf X' hX') τ h0 h1 (le_trans ?_ hτ)
    unfold probability_x
    refine MeasureTheory.measureReal_mono ?_
    intro o ho heq
    exact ho (congrArg f heq)
  let F : (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) × chinese_remainder_ch_type N ch q ceiling_of_N → ∀ k : σ × Fin N, ZMod (q k.1) :=
    fun p => crt_combine_spectral_character_approximation N ch q q' ceiling_of_N (p.2, zmod_pair_embedding N ch q q' p.1)
  have hF : ∀ V : product_finite_type → (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) × chinese_remainder_ch_type N ch q ceiling_of_N, uniform_random_variable V →
      uniform_random_variable fun o => F (V o) := by
    intro V hV
    have hV' : uniform_random_variable (shifted_pair (fun o => (V o).1) (fun o => (V o).2)) := hV
    obtain ⟨h1, h2, h3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hV'
    have hK := preserves_coprime_condition N ch q q' _ h1
    have hI : Indep (fun o => (V o).2) (fun o => zmod_pair_embedding N ch q q' (V o).1) :=
      Indep.symm (Indep.mono (Y := fun o => zmod_pair_embedding N ch q q' (V o).1) (Y' := fun o => (V o).2) h3
        (fun _ _ e => congrArg (zmod_pair_embedding N ch q q') e) (fun _ _ e => e))
    have hP : uniform_random_variable (shifted_pair (fun o => (V o).2) (fun o => zmod_pair_embedding N ch q q' (V o).1)) :=
      indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h2, hK, hI⟩
    exact crt_combine_preserves_property N ch q q' ceiling_of_N _ hP
  have hG : valuation_ordering_property (matrix_word_data.push (matrix_word_data.perturbed_element_construction ρ Prod.snd (y.preimage_2 F hF))) S (Λ + 2 * ρ) e :=
    matrix_word_data.push_preserves_property (matrix_word_data.map_preserves_property_predicate_height_bounds ρ Prod.snd hS (hcomap y F hF h))
  have key : ∀ Z : product_finite_type → ∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k), uniform_random_variable Z →
      (lifted_approximation_map N ch q q' ceiling_of_N y ρ).Y Z = (matrix_word_data.push (matrix_word_data.perturbed_element_construction ρ Prod.snd (y.preimage_2 F hF))).Y Z := by
    intro Z one_point_weighted_sum_probabilistic_independence_bounds
    obtain ⟨U, hU, card_u_le_card_z⟩ := exists_independent_rename (chinese_remainder_ch_type N ch q ceiling_of_N) one_point_weighted_sum_probabilistic_independence_bounds.1
    have hZU : uniform_random_variable (shifted_pair Z U) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨one_point_weighted_sum_probabilistic_independence_bounds, hU, card_u_le_card_z.symm⟩
    have h_analytic_action_9 : uniform_random_variable (shifted_pair U Z) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hU, one_point_weighted_sum_probabilistic_independence_bounds, card_u_le_card_z⟩
    rw [lifted_map_evaluation_formula N ch q q' ceiling_of_N y ρ U Z h_analytic_action_9, matrix_word_data.push_y_evaluates_component _ Z U hZU]
    rfl
  intro X X' hX hX' τ h0 h1 hτ
  rw [key X hX, key X' hX']
  exact hG X X' hX hX' τ h0 h1 hτ

end spectral_character_approximation.main_sieve_estimate.independence_and_le_transport
