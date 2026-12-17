module

public import Proofs.automorphism_energy
public import Proofs.measure_lift_carry_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.composed_map_cardinality_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation

variable {D : Type} [Fintype D] [DecidableEq D]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L}

theorem fiberwise_degree_bound {q : ℕ} [NeZero q] (X : product_finite_type → vec_mod_q w.D q) {Δ : Type} [Fintype Δ] (Z : product_finite_type → Δ)
    (hXZ : uniform_random_variable (shifted_pair X Z)) (infinite_place_coefficient_data : Δ → 𝓞 L) {bounded_analytic_matrix_approximation : ℕ} (hB : ∀ δ, basis_repr_max_nat_abs (w.basis_poly_term 1) (infinite_place_coefficient_data δ) ≤ bounded_analytic_matrix_approximation) :
    uniform_random_variable (shifted_pair (w.elementary_row_map 1 X (infinite_place_coefficient_data ∘ Z)) Z) ∧
      probability_x (fun o => w.twisted_module_map 1 (w.elementary_row_map 1 X (infinite_place_coefficient_data ∘ Z)) o ≠ w.twisted_module_map 1 X o + infinite_place_coefficient_data (Z o)) ≤ Fintype.card w.D * bounded_analytic_matrix_approximation / q := by
  obtain ⟨hX, one_point_weighted_sum_probabilistic_independence_bounds, h_prob_indep_bounds⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hXZ
  have hs := Indep.rel_update hX h_prob_indep_bounds fun δ => Equiv.addRight (basis_repr_to_zmod (w.basis_poly_term 1) q (infinite_place_coefficient_data δ))
  refine ⟨indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hs.1, one_point_weighted_sum_probabilistic_independence_bounds, hs.2⟩, ?_⟩
  exact lift_carry_failure_bound (w.basis_poly_term 1) hX (t := fun o => infinite_place_coefficient_data (Z o))
    (h_prob_indep_bounds.mono (independent_family_measure.indep_self X) fun _ _ h => congrArg infinite_place_coefficient_data h) fun o => hB (Z o)

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.composed_map_cardinality_bound

end
