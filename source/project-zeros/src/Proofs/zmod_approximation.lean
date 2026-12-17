module
public import Proofs.modular_form_convolution_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem approximation_existence_zmod (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : tensor_parameter_structure p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → option_int_type)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) {Z₁ : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (h_proper_analytic_50 : uniform_random_variable fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B) (s : option_int_type) :
    ∃ u : ℕ → option_int_type,
      dist (convolution_mixture S L r N ℓ (fun _ => 0) Z s)
          (mf_triple_convolution S L B Z s u ⊞₂ fibonacci_map_zmod_p p N (fun _ => (0 : W.M.F)) (s.mk_word p)) ^ 2 ≤ log_bound_expression_lattice_approximation_constructions p r n ∧
      dist (convolution_mixture S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
          (mf_triple_convolution S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ fibonacci_map_zmod_p p N (fun _ => (0 : W.M.F)) (s.mk_word p)) ^ 2 ≤ log_bound_expression_lattice_approximation_constructions p r n := by
  obtain ⟨u, hu⟩ := approximation_bound_existence_lattice_approximation_constructions S hW hn hp hrp L hN ℓ hℓ hB s
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := uniform_random_variable.fst_2 (E := Z) (E' := Z₁) h_proper_analytic_50
  have h_coeff_bounded_3 : uniform_random_variable (fun ω => Z ω + Z₁ ω) := uniform_random_variable.fst_2 (uniform_random_variable.add_shift (E := Z) (E' := Z₁) h_proper_analytic_50 id)
  exact ⟨u, hu Z one_point_weighted_sum_probabilistic_independence_bounds, hu _ h_coeff_bounded_3⟩

end spectral_character_approximation.lattice_approximation_constructions
