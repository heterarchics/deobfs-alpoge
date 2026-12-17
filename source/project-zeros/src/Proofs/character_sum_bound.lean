module

public import Proofs.box_lift_integral_sums
public import Proofs.sieve_weighted_measure
public import Proofs.uniform_independence_norm
public import Proofs.weighted_integral_cone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.character_sum_box_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem multi_dim_char_sum_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {Pl h_pl_type σ : Type} [Fintype σ] [DecidableEq σ]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {st : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ) (V : product_finite_type → Box Q) (hV : uniform_random_variable V) :
    |norm_from_origin ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y V) ^ 2 - sum_st_diagonal sc.n st| ≤
      Fintype.card σ * (100 * sc.e * sc.T) := by
  set X : product_finite_type → Box Q := fun o => e.rel_update u (V o) with hX
  have h_det_unit : uniform_random_variable X := matrix_word_data.composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality u) V hV
  have hpi := indep_pi_iff.mp (show uniform_random_variable fun ω α => (fun α ω => X ω α) α ω from h_det_unit)
  have hc : ∀ α, ((J α).Y (fun o => X o α)).step_mean = 0 ∧ stabilizer_of_coloring (fun o => X o α) ((J α).Y (fun o => X o α)) :=
    fun α => ⟨(J α).mean _ (hpi.1 α), (J α).fix _ (hpi.1 α)⟩
  obtain ⟨-, hn, -⟩ := block_2 hpi.2 hc hc
  have hY : (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y V =
      span_of_finset_pairwise Finset.univ fun α => (J α).Y (fun o => X o α) := rfl
  rw [hY, hn, sum_st_diagonal, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ α, |norm_from_origin ((J α).Y (fun o => X o α)) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n (st α) (st α)|
      ≤ ∑ _α : σ, 100 * sc.e * sc.T :=
        Finset.sum_le_sum fun α _ => (J α).squared_norm_approx_error_bound w (hpi.1 α)
    _ = Fintype.card σ * (100 * sc.e * sc.T) := by simp

end spectral_character_approximation.global_zeta_properties.character_sum_box_bound
