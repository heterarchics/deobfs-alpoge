module
public import Proofs.tensor_solution_construction
public import Proofs.zmod_approximation
public import Proofs.mahler_measure_global_bound
public import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem shifted_lattice_point_distance_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : tensor_parameter_structure p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → option_int_type)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) {Z₁ : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (h_proper_analytic_50 : uniform_random_variable fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B) {involution_properties : mono_data r}
    (m_eq_n_mul_two_t : all_satisfy_predicate n involution_properties) (hypothesis_component : ∀ i j μ, μ ∈ large_mu_set L.a → tensor_entry_construction r L.a L.b L.c i j μ ≤ involution_properties i j μ)
    (combined_geometry_hyp : ∀ i j μ, μ ∉ large_mu_set L.a → involution_properties i j μ = involution_properties 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_last_obtain : ∀ j μ, μ ∉ large_mu_set L.a → j < L.integral_closure_level_bounds → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ involution_properties 0 j μ) (s : option_int_type) :
    dist (convolution_mixture S L r N ℓ (fun _ => 0) Z s ⊞₂ cone_family_by_option_int S n involution_properties Z₁ s)
        (convolution_mixture S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ cone_family_by_option_int S n involution_properties Z₁ s) ≤ 2 * √(log_bound_expression_lattice_approximation_constructions p r n) := by
  obtain ⟨u, h₁, h₂⟩ := approximation_existence_zmod (S := S) hW hn hp hrp L hN ℓ hℓ h_proper_analytic_50 hB s
  have e := shift_invariance_of_mahler_measure (S := S) (N := N) hW hn hp hrp L h_proper_analytic_50 hB m_eq_n_mul_two_t hypothesis_component combined_geometry_hyp hc₀ h_last_obtain s u
  have k₁ : dist (convolution_mixture S L r N ℓ (fun _ => 0) Z s)
      (mf_triple_convolution S L B Z s u ⊞₂ fibonacci_map_zmod_p p N (fun _ => (0 : W.M.F)) (s.mk_word p)) ≤ √(log_bound_expression_lattice_approximation_constructions p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₁)
  have k₂ : dist (convolution_mixture S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
      (mf_triple_convolution S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ fibonacci_map_zmod_p p N (fun _ => (0 : W.M.F)) (s.mk_word p)) ≤ √(log_bound_expression_lattice_approximation_constructions p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₂)
  have box_monotonicity : ∀ x x' y : W.M.F, dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := fun x x' y => by
    simpa using op_lipschitz x y x' y
  calc _ ≤ dist (convolution_mixture S L r N ℓ (fun _ => 0) Z s ⊞₂ cone_family_by_option_int S n involution_properties Z₁ s)
          ((mf_triple_convolution S L B Z s u ⊞₂ fibonacci_map_zmod_p p N (fun _ => (0 : W.M.F)) (s.mk_word p)) ⊞₂ cone_family_by_option_int S n involution_properties Z₁ s) +
        dist ((mf_triple_convolution S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ fibonacci_map_zmod_p p N (fun _ => (0 : W.M.F)) (s.mk_word p)) ⊞₂
            cone_family_by_option_int S n involution_properties Z₁ s)
          (convolution_mixture S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ cone_family_by_option_int S n involution_properties Z₁ s) := by
        rw [← e]; exact dist_triangle _ _ _
    _ ≤ √(log_bound_expression_lattice_approximation_constructions p r n) + √(log_bound_expression_lattice_approximation_constructions p r n) := by
        gcongr
        · exact (box_monotonicity _ _ _).trans k₁
        · exact (box_monotonicity _ _ _).trans (by rw [dist_comm]; exact k₂)
    _ = 2 * √(log_bound_expression_lattice_approximation_constructions p r n) := by ring

end spectral_character_approximation.lattice_approximation_constructions
