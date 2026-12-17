module
public import Proofs.tensor_solution_construction
public import Proofs.chebyshev_energy_correction
public import Proofs.tensor_lattice_restricted
public import Proofs.cone_eval_mod_p
public import Proofs.scaled_convex_hull
public import Proofs.cone_sum_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.chebyshev_energy_correction_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem main_energy_bound_chebyshev_energy_correction_bounds (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : tensor_parameter_structure p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → option_int_type)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) {Δ : Type} {Z' : product_finite_type → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, stabilizer_of_coloring Z' (y v)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (h_sets_eq : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ large_mu_set L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : option_int_type) :
    cone_pairing_sum p n (tensor_entry_construction r L.a L.b L.c) (tensor_entry_construction r L.a L.b L.c) + norm_from_origin (fibonacci_map_zmod_p p N y (s.mk_word p)) ^ 2 ≤
      inner_product_form (convolution_mixture S L r N ℓ y Z s) (cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s ⊞₂ fibonacci_map_zmod_p p N y (s.mk_word p)) := by
  have hK : all_satisfy_predicate n (tensor_entry_construction r L.a L.b L.c) := transformed_lattice_is_chebyshev_energy_correction_bounds_2 L
  have hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n L.b := by
    obtain ⟨hm, hB, ha, hz⟩ := L.valuation_growth_b
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.valuation_le_n.trans hm')⟩
  have hc : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n L.c := by
    obtain ⟨hm, hB, ha, hz⟩ := L.truncated_sequence_prop
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.valuation_le_n.trans hm')⟩
  have hX : all_satisfy_predicate n (L.a • weight_function_linear r L.b L.c) := spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_convex_hull_decomposition.scaled_convex_hull_membership L.a hb hc
  have h1 := cone_scaled_decomposition.main_variance_inequality_cone_scaled_decomposition S hW hn hp hrp L hN ℓ hℓ hy one_point_weighted_sum_probabilistic_independence_bounds h_sets_eq s
  have hT : norm_from_origin (cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s) ^ 2 =
      cone_pairing_sum p n (tensor_entry_construction r L.a L.b L.c) (tensor_entry_construction r L.a L.b L.c) := by
    rw [← norm_sq_eq_sq_norm]
    exact cross_eval_same_residue S hK hK one_point_weighted_sum_probabilistic_independence_bounds s
  have h2 := additive_combinatorics_sieve.Cone.cone_squared_plus_double_sum_bound_direct N y (fun v => cone_family_by_option_int S n (L.a • weight_function_linear r L.b L.c) Z (ℓ v)) (s.mk_word p)
  have h0 : ∑ v ∈ N, ∑ w ∈ N, inner_product_form (y w) (cone_family_by_option_int S n (L.a • weight_function_linear r L.b L.c) Z (ℓ v)) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
      rw [inner_symm_normed_cone_structure]
      exact inner_indep_families_zero h_sets_eq (cone_eval_is_integral S hX one_point_weighted_sum_probabilistic_independence_bounds (ℓ v)) (cone_eval_is_nonneg S hX one_point_weighted_sum_probabilistic_independence_bounds (ℓ v)) (hy w hw)
  have almost_every : (fun v => y v ⊞₂ cone_family_by_option_int S n (L.a • weight_function_linear r L.b L.c) Z (ℓ v)) =
      fun v => cone_family_by_option_int S n (L.a • weight_function_linear r L.b L.c) Z (ℓ v) ⊞₂ y v := funext fun v => op_commutativity _ _
  rw [h0, add_zero, almost_every] at h2
  have h3 : inner_product_form (convolution_mixture S L r N ℓ y Z s) (fibonacci_map_zmod_p p N y (s.mk_word p)) = inner_product_form (fibonacci_map_zmod_p p N y (s.mk_word p)) (convolution_mixture S L r N ℓ y Z s) :=
    inner_symm_normed_cone_structure _ _
  have h4 := additive_pairing (convolution_mixture S L r N ℓ y Z s) (cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s) (fibonacci_map_zmod_p p N y (s.mk_word p))
  unfold convolution_mixture at h1 h3 h4 ⊢
  linarith

end spectral_character_approximation.lattice_approximation_constructions.chebyshev_energy_correction_bounds
