module

public import Proofs.diophantine_approximation_stability
public import Proofs.lattice_point_approximation
public import Proofs.lattice_approx_error

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem star : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : bounded_measurable_function L) (b : ι → bounded_measurable_function L)
      (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
      (H : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e) → E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (b z) (E.P ^ e)) →
      E.closeness_condition m r (E.Z ^ k')⁻¹ s₀ → E.closeness_condition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.closeness_condition m r (E.Z ^ k')⁻¹ (b z)) →
      E.good_norm_condition m r (E.P ^ e) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4) →
      uniform_random_variable (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      let β := E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.sieve_map_definition s₀ _ X ⊞₂
        E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T
      dist (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q X Y) ⊞₂ E.ℛ.sieve_map_definition s₀ _ Y ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T))
          (E.S.residual_map β) ≤ (E.Z ^ k)⁻¹ ∧
        |inner_product_form (E.S.field_access X) (E.S.residual_map β) - automorphism_family_weight m s₀| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := lattice_point_approximation_bounds.approximate_lattice_point_counting_bound (L := L) κ k
  obtain ⟨k₂, c₂, h₂⟩ := lattice_point_approximation_bounds.approximation_error_bound_lattice_point_approximation_bounds (L := L) κ k
  refine ⟨max k₁ k₂, max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T hι hr hasFDeriv_re_of_hasDerivAt hs f₁ f₂ f₃ f₄ fb r₀ r₁ bool_flag_fin4 h_main_hyp_2 h_aux_hypothesis hU
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hδ : ∀ k₀, k₀ ≤ max k₁ k₂ → (E.Z ^ max k₁ k₂)⁻¹ ≤ (E.Z ^ k₀)⁻¹ := fun k₀ hk =>
    inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos one_point_weighted_sum_probabilistic_independence_bounds) _) (pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds hk)
  have hR : ∀ (a : bounded_measurable_function L) (k₀ : ℕ), k₀ ≤ max k₁ k₂ → E.closeness_condition m r (E.Z ^ max k₁ k₂)⁻¹ a →
      E.closeness_condition m r (E.Z ^ k₀)⁻¹ a := fun a k₀ hk h => closeness_condition.mono le_rfl le_rfl (hδ k₀ hk) h
  have hk₁ : k₁ ≤ max k₁ k₂ := le_max_left _ _
  have hk₂ : k₂ ≤ max k₁ k₂ := le_max_right _ _
  exact ⟨h₁ E (hE.mono (le_max_left _ _)) m r e s₀ s₁ b X Y H T hι hr hasFDeriv_re_of_hasDerivAt hs f₁ f₂ f₃ f₄ fb
      (hR _ _ hk₁ r₀) (hR _ _ hk₁ r₁) (fun z => hR _ _ hk₁ (bool_flag_fin4 z)) h_main_hyp_2 h_aux_hypothesis hU,
    h₂ E (hE.mono (le_max_right _ _)) m r e s₀ s₁ b X Y H T hι hr hasFDeriv_re_of_hasDerivAt hs f₁ f₂ f₃ f₄ fb
      (hR _ _ hk₂ r₀) (hR _ _ hk₂ r₁) (fun z => hR _ _ hk₂ (bool_flag_fin4 z)) h_main_hyp_2 h_aux_hypothesis hU⟩

end spectral_character_approximation.main_structure_spectral_character_approximation

end
