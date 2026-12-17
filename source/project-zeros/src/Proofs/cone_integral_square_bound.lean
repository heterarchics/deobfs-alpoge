module
public import Proofs.binomial_cone_transform
public import Proofs.lp_cone_group_action
public import Proofs.cone_metric_convex_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

def affine_cone_generator (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : mono_data r := fun i j => (r - (i : ℕ)) • ω j + c j

def cone_integral_bound_cone_evaluation_bounds_3 (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in open_interval_one_to_p p, ∑ i : Fin (r + 1), ((additive_combinatorics_sieve.Cone.cone_scaled_sum N ω j μ : ℝ) * density_x r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂inverse_measure_on_Ico p

theorem cone_square_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ 1)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    {Δ : Type} {Z' : product_finite_type → Δ} (h_sets_eq : Indep Z Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, measurable_bdd_above_on_Ico p (ω v)) (hc : ∀ v, measurable_bdd_above_on_Ico p (c v))
    (ℓ : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, stabilizer_of_coloring Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (affine_cone_generator r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v))) Z (ℓ v)
                     ⊞₂ y v) s) ^ 2 ≤
      cone_integral_bound_cone_evaluation_bounds_3 p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) 0 +
        norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 := by
  obtain ⟨ι, g, hg, hoff⟩ := cone_pairing_nonnegativity.independent_zeta_function_embedding one_point_weighted_sum_probabilistic_independence_bounds h_sets_eq
  have key := cone_pairing_nonnegativity.main_bound_with_hypothesis S hW N ω c hω hc ι ℓ hℓ hoff
    (y := fun v => g • y v) (fun v boolean_component_weight => (hy v boolean_component_weight).smul g) s
  have hn : ∀ x : W.M.F, norm_from_origin (g • x) ^ 2 = norm_from_origin x ^ 2 := fun x => by
    rw [← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, smul_preserves_distance]
  have e1 : g • fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (affine_cone_generator r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v))) Z (ℓ v) ⊞₂
      y v) s = fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (cone_pairing_nonnegativity.linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v))
        (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v))) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ g • y v) s := by
    rw [sum_map_equivariance]
    congr 1
    funext v
    rw [smul_add_distributive, ← hg]
    exact congrArg (· ⊞₂ g • y v) (cone_pairing_nonnegativity.group_action_preserves_convolution S one_point_weighted_sum_probabilistic_independence_bounds (hω v) (hc v) g (ℓ v))
  rw [← hn, e1, ← hn (fibonacci_map_zmod_p p N y s), sum_map_equivariance]
  exact key

end spectral_character_approximation.cone_evaluation_bounds
