module
public import Proofs.field_compatibility_data
public import Proofs.scaling_separation_existence
public import Proofs.large_threshold_nonempty
public import Proofs.valuation_weight_bounds
public import Proofs.field_sieve_approximation_3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem large_threshold_existence_main_existence_theorem (hH : uniform_nonempty_property L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ threshold_natural : ℕ, c₂ ≤ threshold_natural ∧ ∀ cF : ℕ, threshold_natural ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (V : ∀ α, product_finite_type → Θ α) (Ps : Finset (place_type_measure_minkowski_constructions L)) (s : κ → place_type_measure_minkowski_constructions L → ℝ),
      tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s →
    Nonempty (field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA exponential_map_definition S q J X V Ps) := by
  obtain ⟨supported_by_K_only, supported_by_k_3, hL⟩ := existence_large_threshold hH c₂ hc₂
  obtain ⟨mod_Mprime_lift, h_witness_62, hC⟩ := main_existence_theorem_2 hH c₂ hc₂
  refine ⟨max supported_by_K_only mod_Mprime_lift, le_trans supported_by_k_3 (le_max_left _ _), ?_⟩
  intro cF hcF
  obtain ⟨cS, hS⟩ := scaling_existence_main_existence_theorem (L := L) c₂ cF (by omega)
  obtain ⟨c₁, hL'⟩ := hL cF (le_trans (le_max_left _ _) hcF)
  obtain ⟨c₃, hC'⟩ := hC cF (le_trans (le_max_right _ _) hcF)
  refine ⟨max cS (max c₁ c₃), ?_⟩
  intro c hc w sc g σ κ _ _ iA exponential_map_definition S q _ J Θ _ _ _ X V Ps s hyp
  have imag_lower_bound : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨sc₂, hI⟩ := hS w sc g (main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w imag_lower_bound hyp.beta_T_bounds) hyp.eta
  obtain ⟨lv⟩ := hL' c hc₁ w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp sc₂ hI
  have hK := hC' c hc₃ w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp sc₂ hI
  choose K hK using hK
  exact ⟨⟨sc₂, hI, lv, K, fun p hp ↦ (hK p hp).1, fun p hp ↦ (hK p hp).2.1, fun p hp ↦ (hK p hp).2.2⟩⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
