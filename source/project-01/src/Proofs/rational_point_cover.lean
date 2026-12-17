module
public import Proofs.witt_vector_filtration_14
public import Proofs.rational_approx_witt_vector

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.height_bound_implications.Core

theorem rational_point_counting_hypotheses (hE : teichmuller_multiplicative_property) (hD : frobenius_coefficient_bound_witt_vector_filtration_and_weighted_graded_2) (hR : schwartz_lemma_statement) (hW : scalar_mult_coefficient_bound)
    (hC : combined_witt_filtration_lemmas) (hT : teichmuller_implies_sum_identity) (hP : pull_compatibility) (h1 : pull_power_identity)
    (h_nm : combined_pullback_lemmas) (hRT : composite_prop_witt_vector) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), alg_closed_projection_existence p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum scaled_eval_bound_2
  exact ⟨frobenius_like_linear_map p K n den num t, fun N A => hP p K n α β den num t N A, h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => h_nm hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum scaled_eval_bound_2 b A hb hA hV⟩

theorem hypotheses_imply_conclusion
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), alg_closed_projection_existence p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), witt_derivative_filtration_bound p K n) (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), witt_differential_divisibility p K n) (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), pullback_properties p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), generic_point_condition_nash_blowing_up_tower p K n) : combined_conclusion_height_bound_roth_theorem :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n, hC p K n⟩

theorem existence_of_specialized_cover (hRE : vector_substitution_evaluation) (h_weighted_bound_5 : height_bound_with_linear_map) (sl_condition : main_approximation_lemma_witt_vector_filtration_and_weighted_graded_2)
    (hSC : derivative_approximation_lemma_witt_vector_filtration_and_weighted_graded_2) (h_conjugation : homogeneous_polynomial_existence_witt_vector_filtration_and_weighted_graded) (degree_upper_bound : bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem.frobenius_ghost_witt_identities) (hT : combined_conclusion_height_bound_roth_theorem)
    (s n k a κ : ℕ) (hn : 0 < n) (hκ : hilbert_property_bound (s * (n - 1)) ((a + linear_step_formula s n) * k) κ)
    (p : ℕ) [Fact p.Prime] (hp : κ < p) (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type)
    [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α) (P : local_chart_data_theta_series_lie_algebra K n (α ⊕ β))
    (hs : Fintype.card σ ≤ s) (he : Function.Injective e) (hden : den.totalDegree ≤ k)
    (hnum : ∀ l, (num l).totalDegree ≤ k) (scaled_eval_bound_2 : witt_denominator_power p K n (β := β) den ≠ 0)
    (hIn : localization_condition_witt_vector_polynomial_idioms p K n den num e u k P) :
    ∃ 𝒳, submodule_condition_witt_vector_polynomial_idioms p K n den num e u a ((2 * k + n * k + 1) * linear_step_formula s n) κ (product_formula_nktheta n k (linear_step_formula s n) a + squared_k_product_formula n k (linear_step_formula s n) a)
      (expanded_product_formula n k (linear_step_formula s n) a + double_k_product_formula n k (linear_step_formula s n) a + linear_theta_k_formula n k (linear_step_formula s n) a + k * (product_formula_nktheta n k (linear_step_formula s n) a + squared_k_product_formula n k (linear_step_formula s n) a) + κ) P 𝒳 := by
  have hθ : 0 < linear_step_formula s n := Nat.succ_pos _
  obtain ⟨T, h_cd_positive, analytic_approx_2, h_poly_ideal, h_tendsto_3⟩ := (hT p K n).1 α β den num k (linear_step_formula s n) hn hθ hden hnum scaled_eval_bound_2
  have hspec : linear_map_degree_conditions p K n den num T k (linear_step_formula s n) := ⟨h_cd_positive, analytic_approx_2, h_poly_ideal, h_tendsto_3⟩
  obtain ⟨total_coeff_degree, h_measure_bound_2⟩ := h_weighted_bound_5 p K n α β den num T k (linear_step_formula s n) a P hspec hIn.deg
  obtain ⟨Q, γ, A, j, hj, h_log_height_nonneg_2, hQ, hγ, hA, hV⟩ := hIn.top
  refine ⟨span_of_weighted_images p K n T (linear_step_formula s n) a P, ⟨total_coeff_degree _ (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)), fun τ t₀ γ' h0 hτ hγ' hP => h_measure_bound_2 τ t₀ γ' h0 hτ hγ' hP, ?_, ?_⟩⟩
  · intro f X hX
    obtain ⟨R, hR, is_valuation_ring⟩ := hIn.loc f
    exact sl_condition n k (linear_step_formula s n) a p K α β den num T P R (u f) hRE hT degree_upper_bound hn hθ hden hnum scaled_eval_bound_2 hspec hIn.deg hR is_valuation_ring _ _
      (Nat.le_add_right _ _) ((Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _).trans
        (Nat.le_add_right _ _)) X hX
  · exact h_conjugation s n k (linear_step_formula s n) a κ hκ p hp K α β den num σ e _ _ _ _ Q γ hn hs le_rfl he (hT p K n).2.2.2.1 h_log_height_nonneg_2 hQ hγ
      le_rfl fun I hI => hSC n k (linear_step_formula s n) a p K α β den num σ e T P Q γ A j hRE hT degree_upper_bound hn hθ he hden hnum scaled_eval_bound_2 hspec
        hIn.deg hj hQ hγ hA hV _ _ _ (Nat.le_add_left _ _)
        (Nat.add_le_add_right ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) _) (Nat.le_add_right _ _) I hI

theorem derive_opaque_conclusion (hRE : vector_substitution_evaluation) (h_weighted_bound_5 : height_bound_with_linear_map) (sl_condition : main_approximation_lemma_witt_vector_filtration_and_weighted_graded_2)
    (hSC : derivative_approximation_lemma_witt_vector_filtration_and_weighted_graded_2) (h_conjugation : homogeneous_polynomial_existence_witt_vector_filtration_and_weighted_graded) (degree_upper_bound : bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem.frobenius_ghost_witt_identities) : hypotheses_imply_main_witt_vector_polynomial_idioms := by
  intro hT s n k hn
  refine ⟨(2 * k + n * k + 1) * linear_step_formula s n, fun a => ?_⟩
  obtain ⟨κ, hκ⟩ := main_degree_bound_existence_graded_ideal_witt_constructions (s * (n - 1)) ((a + linear_step_formula s n) * k)
  exact ⟨κ, _, _, fun p _ hp K _ _ _ α β σ φ _ _ _ _ den num e u P hs he hden hnum scaled_eval_bound_2 hIn =>
    existence_of_specialized_cover hRE h_weighted_bound_5 sl_condition hSC h_conjugation degree_upper_bound hT s n k a κ hn hκ p hp K α β σ φ den num e u P hs he hden hnum scaled_eval_bound_2 hIn⟩

end bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring
