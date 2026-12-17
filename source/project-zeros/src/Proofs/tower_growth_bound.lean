module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.valuation_ordering_property
public import Proofs.product_sieve_decomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem tower_bound_under_growth_conditions {qs Qs : σ → ℕ} [∀ α, NeZero (qs α)] [∀ α, NeZero (Qs α)]
    {as : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (qs α : ℝ) * sc.T ^ 10 ≤ Qs α) (pair_second_component : ∀ α, Real.log (Qs α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (_J : ∀ α, w.field_sieve_data sc (Qs α) (as α)) {ζ : ∀ α, structure_with_cell_distance_bound w sc (qs α) (as α)} (hζ : ∀ α, approximation_structure_zmod_equidistribution_main (ζ α))
    {S : ℝ} (hS : ∑ α, Real.log (Qs α) ≤ S) :
    valuation_ordering_property (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) S 2 (2 * sieve_decay_power sc 1 * √(Fintype.card σ)) := by
  have hR := large_sieve_bound (w := w) (sc := sc) hQ pair_second_component hT hσ _J hζ
  have hM : valuation_ordering_property (injective_reindex 1 qs (approximation_data_field_sieve_construction.iInf_mem_x fun α => (_J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) S 2 0 := by
    have h := product_zmod_property (q' := qs) (1 : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (_J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (S := S)
      (by
        rw [Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Qs α))]
        exact hS)
    have h2 : (2 : ℝ) * ((1 : ℝ≥0) : ℝ) = 2 := by norm_num
    rwa [h2] at h
  intro X X' hX hX' τ g_nonzero_tau hτ1 hpr
  have h1 := hR X hX
  have h2 := hR X' hX'
  have h3 := hM X X' hX hX' τ g_nonzero_tau hτ1 hpr
  have t := dist_triangle4 ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X)
    ((injective_reindex 1 qs (approximation_data_field_sieve_construction.iInf_mem_x fun α => (_J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X)
    ((injective_reindex 1 qs (approximation_data_field_sieve_construction.iInf_mem_x fun α => (_J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X')
    ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X')
  rw [dist_comm] at h1
  linarith

end spectral_character_approximation.zmod_equidistribution_main
