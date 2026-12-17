import Proofs.growth_witness_sieve

open scoped NNReal
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

def pseudorandom_generator_properties : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : witness_data_multivariate_polynomial_homogeneous d n),
  ∀ P ∈ primes_in_interval_multivariate_polynomial_homogeneous W.scale,
  minkowski_functional_axioms (W.construct_jacket_instance P) (sum_lo_sq_times W.scale W.witness_sieve_set_construction) (sum_lo_times W.scale W.witness_sieve_set_construction)
    (nat_ceil_pow W.witness_degree W.scale) ∧
  module_map_teichmuller.global_zeta_properties (W.greedy_basis_prop P) (module_map_teichmuller.energy_sum (inv_sq W.scale) W.witness_sieve_set_construction) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n))
    (a : σ × Fin n → ℝ≥0), uniform_random_variable (fun ω α => E α ω) →
    dist (W.greedy_basis_prop P E a) (W.construct_jacket_instance P E a) ≤ W.expr_c_sqrt_scale_product * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), uniform_random_variable (fun ω α => E α ω) →
    W.construct_jacket_instance P (fun α ω => β α * E α ω) a = W.construct_jacket_instance P E a

theorem pseudorandom_generator_properties_holds : pseudorandom_generator_properties := by
  intro A d n W P hP
  have hP' := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  have h₀ : (0 : ℝ) ≤ 2 * W.scale ^ 10 := by positivity
  have hlo : W.scale ^ 10 ≤ (P : ℕ) := Nat.ceil_le.1 hP'.1
  have hhi : ((P : ℕ) : ℝ) ≤ 2 * W.scale ^ 10 := (Nat.le_floor_iff h₀).1 hP'.2
  obtain ⟨𝒥, jacket_instance, -⟩ := W.good_set_exists.construct_jacket_instance
  have bound_second := (jacket_instance P hlo hhi).2
  have cont_proof := W.coproduct_filter_object P hlo hhi
  refine ⟨?_, cont_proof.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [bound_second]
    exact quadratic_form_bound_measure_minkowski_constructions _ _ (inv_sq_bounds W.good_set_exists.cubic_growth_dominance) fun x hx =>
      ⟨(W.good_set_exists.mem x hx).1, (W.good_set_exists.mem x hx).2.trans le_nat_ceil_pow⟩
  · refine (cont_proof.of_target E a hE).trans_eq ?_
    rw [witness_data_multivariate_polynomial_homogeneous.expr_c_sqrt_scale_product]
    push_cast
    ring
  · rw [bound_second]
    exact (𝒥 P hlo hhi).unit E _ β hE

end multivariate_polynomial_homogeneous
