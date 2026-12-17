module

public import Proofs.sieve_norm_bounds
public import Proofs.entropy_bound_number_field

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.full_sieve_construction

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}
  (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework)

theorem T_at_least_one_independence_sieve_construction : (1 : ℝ) ≤ R.sc'.T := by
  rw [R.t_eq_z_pow]
  exact one_le_pow₀ (le_trans (by norm_num) R.lower_bound_z)

theorem norm_sq_log_bound_single {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (ha : chain_and_tails_property tendsto_to_zero_transverse_tendsto.w R.sc' R.nat_matrix_to_real R.B' m a)
    (hq : is_admissible_packing tendsto_to_zero_transverse_tendsto.w R.sc' m q) {X : product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D q} (hX : uniform_random_variable X) :
    norm_from_origin (R.ℛ.sieve_map_definition a q X) ^ 2 ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T + 1 := by
  have hc := R.nat_matrix_to_real_2
  have h1 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.resultant_difference_bound R.ℛ (by omega) (by omega) ha ha hq hX
  rw [norm_sq_eq_sq_norm] at h1
  have h_coeff_eq_5 := (abs_le.mp h1).2
  obtain ⟨_, _, g, sieve_card_bound, _, hon⟩ := ha
  have analytic_approx := R.T_at_least_one_independence_sieve_construction
  have h_cd_positive : (0 : ℝ) < R.sc'.T := by linarith
  have k_eta_bound_2 : (g.K : ℝ) * g.η ≤ Real.log R.sc'.T :=
    (Real.le_log_iff_exp_le h_cd_positive).2 sieve_card_bound.1.2.2.1
  have gram_det_result : automorphism_family_distance m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T := by
    unfold automorphism_family_distance
    calc ∑ τ, weighted_integral_sum_additive_combinatorics_sieve m (a τ) (a τ) ≤ ∑ alg_hom : L ≃ₐ[ℚ] L, (m : ℝ) * Real.log R.sc'.T := by
          refine Finset.sum_le_sum fun τ _ => ?_
          refine le_trans (bilinear_form_bound_additive_combinatorics_sieve_3 (hon τ).2.1 (hon τ).2.2 (hon τ).1.1) ?_
          exact mul_le_mul_of_nonneg_left k_eta_bound_2 (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_sum_bound_3 : R.sc'.e * R.sc'.T ^ 2 ≤ 1 := by
    rw [R.e'_eq]
    have cumulative_implication : R.sc'.T ^ 2 ≤ R.sc'.T ^ R.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx (by omega)
    have h_continuous_3 : (0 : ℝ) < R.sc'.T ^ R.nat_matrix_to_real := by positivity
    rw [inv_mul_le_iff₀ h_continuous_3, mul_one]
    exact cumulative_implication
  linarith

theorem norm_sq_log_bound_family {X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q} {full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'}
    (h : R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle) (hT : ∀ k, chain_and_tails_property tendsto_to_zero_transverse_tendsto.w R.sc' R.nat_matrix_to_real R.B' tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)))
    (hA : is_admissible_packing tendsto_to_zero_transverse_tendsto.w R.sc' tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q) :
    norm_from_origin (R.construct_height_function X) ^ 2 ≤
      Fintype.card R.irreducible_complex_representation_data * (Fintype.card (L ≃ₐ[ℚ] L) * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.sc'.T + 1) := by
  have := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have h1 : uniform_random_variable (shifted_pair (fun o k => X k o) (fun o b => full_theorem_hypotheses_bundle b o)) := h
  have witt_vector_exists : uniform_random_variable (fun o k => X k o) := independent_family_measure.indep_fst h1
  have hs := spectral_character_approximation.prime_weight_entropy_bounds.entropy_sum_decomposition tendsto_to_zero_transverse_tendsto.w witt_vector_exists (fun k => R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) tendsto_to_zero_transverse_tendsto.q (X k))
    (fun k => R.ℛ.apply_satisfies (X k) (hT k) hA (R.X_k_satisfies_independence_sieve_construction h k)) (fun k => R.ℛ.fix (X k) (hT k) hA (R.X_k_satisfies_independence_sieve_construction h k))
  rw [show R.construct_height_function X = span_of_finset_pairwise Finset.univ (fun k => R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) tendsto_to_zero_transverse_tendsto.q (X k)) from rfl, hs]
  calc ∑ k, norm_from_origin (R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) tendsto_to_zero_transverse_tendsto.q (X k)) ^ 2
      ≤ ∑ _k : R.irreducible_complex_representation_data, ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.sc'.T + 1) :=
        Finset.sum_le_sum fun k _ => R.norm_sq_log_bound_single (hT k) hA (R.X_k_satisfies_independence_sieve_construction h k)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem norm_sq_card_log_bound {X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q} {full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'}
    (h : R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle) :
    norm_from_origin (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ^ 2 ≤ Fintype.card R.irreducible_complex_representation_data * Fintype.card tendsto_to_zero_transverse_tendsto.w.D * Real.log tendsto_to_zero_transverse_tendsto.q := by
  have := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have hL := R.local_from h
  rw [show R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle = kernel_quotient_path_construction tendsto_to_zero_transverse_tendsto.w.W _ from rfl, norm_sq_W_eq_H hL]
  refine le_trans (additive_combinatorics_sieve.entropy_upper_bound_log_card hL) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

end spectral_character_approximation.full_sieve_construction
