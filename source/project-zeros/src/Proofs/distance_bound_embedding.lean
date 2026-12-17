module

public import Proofs.energy_estimate_sieve
public import Proofs.predicate_height_bounds
public import Proofs.admissible_parameters
public import Proofs.approximation_transfer_2
public import Proofs.multicomplex_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem distance_bound_under_embedding {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] {k : ℕ}
    {ν : Fin k → ℤ} (hν : Function.Injective ν) (ha : e.parameter_constraints_modular_lift_approximations a q) (wi : ℤ) (hk : 0 < k)
    (existence_special_eigenvector : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) {t : ℝ≥0} {R' R'' : ℕ}
    {y y' : approximation_data_field_sieve_construction w (Box q)} {o' d : ℝ} (ht : 0 < t) (hR : R' ≤ R'')
    (hy : ∀ v, approximable_by_ball (e.x_implies_M (ν v) y) (R' / t) o') (hy' : ∀ v, approximable_by_ball (e.x_implies_M (ν v) y') (R'' / t) o')
    (hd : corner_distance_structure y y' d) :
    corner_distance_structure (e.box_shift_injective_family hν wi t R' ha y) (e.box_shift_injective_family hν wi t R'' ha y') (d + 4 * o' + 10 / t) := by
  have hcp : good_point_condition_predicate_height_bounds ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v h => existence_special_eigenvector v ?_⟩
    linear_combination h
  have h1 := approximation_bound_monotone_predicate_height_bounds hν hcp hk ht hR (fun v => e.x_implies_M (ν v) y) hy
  have almost_every : ∀ v, corner_distance_structure (e.x_implies_M (ν v) y) (e.x_implies_M (ν v) y') d := fun v =>
    (hd.preimage_2 (e.box_translation_preserves_uniform_fiber_cardinality (ν v))).perturbed_element_construction 1 (e.box_sign_indicator (ν v))
  have h2 := corner_distance_structure.to_multilinear_map hν hcp hk ht R'' almost_every
  have h3 : corner_distance_structure (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.x_implies_M (ν v) y)
      (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => e.x_implies_M (ν v) y') (d + 4 * o' + 10 / t) := by
    intro X hX
    have height_of_finite_family_nonneg : (0 : ℝ) ≤ 4 / (t : ℝ) := div_nonneg (by norm_num) t.2
    have := (dist_triangle _ _ _).trans (add_le_add (h1 X hX) (h2 X hX))
    have eval_sum_result : (10 : ℝ) / t = 4 / t + 2 / t + 4 / t := by ring
    linarith
  exact ((h3.preimage_2 (e.box_lifting_is_valid ha wi)).perturbed_element_construction 1 (e.inverse_sign_indicator a wi)).single_step 1 e.zero_at_special_indices e.lower_bound_function

end spectral_character_approximation.canonical_submodule_pair
