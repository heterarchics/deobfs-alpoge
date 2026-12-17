module
public import Proofs.tensor_solution_construction
public import Proofs.cone_evaluation_sieve
public import Proofs.cone_eval_mod_p
public import Proofs.chebyshev_energy_correction
public import Proofs.chebyshev_energy_bounds
public import Proofs.chebyshev_energy_bound
public import Proofs.product_mmf_pairing

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem scalar_mul_distributes_over_pair (L : tensor_parameter_structure p n) :
    L.a • weight_function_linear r L.b L.c = affine_cone_generator r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem distance_bound_sieve_approximation (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : tensor_parameter_structure p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → option_int_type)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) {Δ : Type} {Z' : product_finite_type → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, stabilizer_of_coloring Z' (y v)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (h_sets_eq : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ large_mu_set L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : option_int_type) :
    dist (convolution_mixture S L r N ℓ y Z s) (cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s ⊞₂ fibonacci_map_zmod_p p N y (s.mk_word p)) ^ 2 ≤
      log_bound_expression_lattice_approximation_constructions p r n := by
  have hK := chebyshev_energy_correction_bounds.transformed_lattice_is_chebyshev_energy_correction_bounds_2 (r := r) L
  have hnorm : norm_from_origin (convolution_mixture S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, cone_integral_bound_cone_evaluation_bounds_3 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        norm_from_origin (fibonacci_map_zmod_p p N y (s.mk_word p)) ^ 2 := by
    have h := full_variance_bound S hW hn one_point_weighted_sum_probabilistic_independence_bounds h_sets_eq N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => chebyshev_energy_correction_bounds.scalar_mul_preserves_bound L.valuation_growth_b L.valuation_le_n L.a)
      (fun _ => chebyshev_energy_correction_bounds.scalar_mul_preserves_bound L.truncated_sequence_prop L.valuation_le_n L.a) ℓ hℓ hy (s.mk_word p)
    rw [convolution_mixture, scalar_mul_distributes_over_pair]
    exact h
  have hfix : stabilizer_of_coloring Z' (fibonacci_map_zmod_p p N y (s.mk_word p)) := entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing.construction_preserves_property_product_mmf_pairing hy _
  have h0 : inner_product_form (cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s) (fibonacci_map_zmod_p p N y (s.mk_word p)) = 0 :=
    inner_indep_families_zero h_sets_eq (cone_eval_is_integral S hK one_point_weighted_sum_probabilistic_independence_bounds s) (cone_eval_is_nonneg S hK one_point_weighted_sum_probabilistic_independence_bounds s) hfix
  have hT : norm_from_origin (cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s) ^ 2 =
      cone_pairing_sum p n (tensor_entry_construction r L.a L.b L.c) (tensor_entry_construction r L.a L.b L.c) := by
    rw [← norm_sq_eq_sq_norm]
    exact cross_eval_same_residue S hK hK one_point_weighted_sum_probabilistic_independence_bounds s
  have height_product_bound_height_invariance_and_dependence : norm_from_origin (cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s ⊞₂ fibonacci_map_zmod_p p N y (s.mk_word p)) ^ 2 =
      cone_pairing_sum p n (tensor_entry_construction r L.a L.b L.c) (tensor_entry_construction r L.a L.b L.c) + norm_from_origin (fibonacci_map_zmod_p p N y (s.mk_word p)) ^ 2 := by
    rw [norm_sq_expansion, h0, hT]
    ring
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = norm_from_origin x ^ 2 + norm_from_origin x' ^ 2 - 2 * inner_product_form x x' := by
    intro x x'
    unfold inner_product_form
    ring
  have hsum := chebyshev_energy_correction_bounds.range_sum_cone_bound (r := r) hp L hN hhi
  have H_product_rule := chebyshev_energy_correction_bounds.main_energy_bound_chebyshev_energy_correction_bounds S hW hn hp hrp L hN ℓ hℓ hy one_point_weighted_sum_probabilistic_independence_bounds h_sets_eq hhi s
  rw [hd]
  linarith

end spectral_character_approximation.lattice_approximation_constructions
