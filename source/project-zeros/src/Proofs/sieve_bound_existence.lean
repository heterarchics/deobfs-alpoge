module
public import Proofs.tensor_solution_construction
public import Proofs.cone_defect_measurable
public import Proofs.coprime_poly_evaluation
public import Proofs.truncated_weight_matrix
public import Proofs.finset_weight_bound
public import Proofs.coprime_polynomial_height
public import Proofs.cone_eval_mod_p
public import Proofs.good_regime_eventual_bounds
public import Proofs.weighted_sum_relations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem sieve_bound_existence_lattice_approximation_constructions (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : tensor_parameter_structure p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → option_int_type)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B)
    {e : ℕ} (he : Odd e) (s : option_int_type) :
    ∃ u : option_int_type, ∀ (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) {Δ : Type} {Z' : product_finite_type → Δ}
      {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, stabilizer_of_coloring Z' (y v)) → uniform_random_variable Z → Indep Z Z' →
      norm_from_origin (cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z u) ^ 2 ≤
        inner_product_form (convolution_mixture S L r N ℓ y Z s) (cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z u) := by
  classical
  obtain ⟨f, g, hfg, hδ, c, hcd, hfix, extended_node_to_base⟩ := coprime_pair_on_three_points N hN he
  obtain ⟨t, ht⟩ := extended_node_to_base s
  refine ⟨t, fun Z Δ Z' y hy one_point_weighted_sum_probabilistic_independence_bounds h_sets_eq => ?_⟩
  have hK : all_satisfy_predicate n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) := cone_scaled_decomposition.from_L_with_set L hB.1 e
  have hKI : nondecreasing_with_shifted_j p (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) := (lattice_construction_multi_property L hB hrp he 0).2.2.2.2.2.2.2
  have hP := fun v : OnePoint (ZMod p) => lattice_construction_multi_property L hB hrp he (e - c v)
  set u : OnePoint (ZMod p) → W.M.F := fun v => if v ∈ N then y v else 0 with hu
  have key_witness_u : ∀ v, exists_coloring_stabilizer_probabilistic_independence_bounds_3 (u v) := by
    intro v
    by_cases boolean_component_weight : v ∈ N
    · simp only [hu, if_pos boolean_component_weight]
      exact (hy v boolean_component_weight).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer h_sets_eq.2.1
    · simp only [hu, if_neg boolean_component_weight]
      exact (entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds (X := W.M.F) Z').coloring_stabilizer_with_local_implies_exists_coloring_stabilizer h_sets_eq.2.1
  have key := coprime_polynomial_existence.main_inequality_bound_coprime_polynomial_existence S hW hn one_point_weighted_sum_probabilistic_independence_bounds hK hKI f g hfg hδ N (fun v => e - c v) hfix
    (fun v => weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b) (fun v => weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c)
    (fun v => (hP v).1) (fun v h0 => (hP v).2.2.2.2.2.1 h0) (fun v => (hP v).2.1) (fun v => (hP v).2.2.2.1)
    (fun v i l μ hμ _ => (hP v).2.2.2.2.2.2.1 i l μ hμ) ℓ ℓ hℓ hℓ (fun v _ => (hP v).2.2.1) u key_witness_u s t ht
  have hsum := one_point_finset_inequality L hB hrp he N hN c (max_nat_degree f g) hcd
  have hT : norm_from_origin (cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z t) ^ 2 =
      cone_pairing_sum p n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) := by
    rw [← norm_sq_eq_sq_norm]
    exact cross_eval_same_residue S hK hK one_point_weighted_sum_probabilistic_independence_bounds t
  have almost_every : convolution_mixture S L r N ℓ y Z s = fibonacci_map_zmod_p p N (fun v =>
      cone_family_by_option_int S n (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) (e - c v) L.b) Z (ℓ v) ⊞₂
        cone_family_by_option_int S n (weight_matrix_upper r L.a (exceptional_mu_set L.a B e) (e - c v) L.b L.c) Z (ℓ v) ⊞₂ u v) (s.mk_word p) := by
    unfold convolution_mixture
    refine sum_congr_fun (fun v boolean_component_weight => ?_) _
    rw [← cone_eval_additive S (hP v).1 (hP v).2.1 one_point_weighted_sum_probabilistic_independence_bounds, (hP v).2.2.2.2.1]
    simp only [hu, if_pos boolean_component_weight]
  rw [hT, almost_every]
  exact le_trans hsum key

end spectral_character_approximation.lattice_approximation_constructions
