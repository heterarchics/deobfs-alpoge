module
public import Proofs.weighted_sum_construction
public import Proofs.filtration_coloring_independence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.filtration_vanishing_and_bilinear_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bilinear_form_lower_bound_filtration_vanishing_and_bilinear_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      ∀ {m : ℕ} (C : product_finite_type → Fin m), uniform_random_variable (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      measurable_wrt C (fun ω => (F.X.V ω, F.X.A ω)) →
      measurable_wrt (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      E.S.b F.B (E.S.base_point (weighted_sum_from_structure F)) + inner_product_form F.B (shifted_weighted_sum_with_extra F C) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.base_point (weighted_sum_from_structure F ⊞₂ shifted_weighted_sum_with_extra F C)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ m C hU hC dvr_unique => ?_⟩
  have ball_bounded_prop := additive_combinatorics_sieve.bump_function_inequality E.S.pair_equiv_fin_mul (filtration_B_vanishing F) (base_case_vanishing F) (coloring_vanishing F C (hU.1.pair_relation_base fun ω ω' e => congrArg Prod.snd e))
  rw [integral_vanishing F C hU hC dvr_unique, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at ball_bounded_prop
  have one_point_weighted_sum_probabilistic_independence_bounds : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.lower_bound_z
  have hε : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.beta_pos_x.le (inv_nonneg.2 (pow_nonneg one_point_weighted_sum_probabilistic_independence_bounds.le k))
  exact le_trans (sub_le_self _ hε) ball_bounded_prop

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.filtration_vanishing_and_bilinear_bound

end
