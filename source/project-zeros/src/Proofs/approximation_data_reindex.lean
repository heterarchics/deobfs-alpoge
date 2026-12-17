module
public import Proofs.binomial_cone_transform
public import Proofs.cone_eval_mod_p

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {r n : ℕ}

structure approximation_data_structure_cone_evaluation_bounds_3_2 (S : zeta_measure_structure D) (n : ℕ) (σ : mono_data r) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → mono_data r) (δ : ℝ) where
  η : linear_recurrence_and_polynomial_bounds p W.M
  property_2 : η.martingale_integrable
  stabilizer_fixed_point_5 : ∀ s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), stabilizer_of_coloring Z (η.support_pair s)
  h_support_dist : ∀ v : option_int_type, dist (η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (v.mk_word p))) (cone_family_by_option_int S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η
  neg : ∀ B : partition_block, -cone_self_pairing_sum p n σ - δ ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (B.tag_negate W)) η
  error_bound_ratio : η.sup_value ≤ weighted_cone_sum_cone_evaluation_bounds_3 p n σ + δ
  gen : ∀ j, modulus_growth_condition_sieve_constructions p (y j) → ∀ v : option_int_type, cone_pairing_sum_reversed p n (y j) σ - δ ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_family_by_option_int S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ open_interval_one_to_p p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : option_int_type, (v = none → modulus_growth_condition_sieve_constructions p (y j)) →
      cone_pairing_sum p n (y j) σ - δ ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (v.mk_word p)) (cone_family_by_option_int S n (y j) Z v) η

variable (S : zeta_measure_structure D) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} {σ : mono_data r}

def approximation_data_structure_cone_evaluation_bounds_3_2.injective_reindex {J J' : Type} {y : J → mono_data r} {y' : J' → mono_data r} (f : J → J') (hf : ∀ j, y' (f j) = y j)
    {δ δ' : ℝ} (delta_prime_eq : δ' ≤ δ) (c : approximation_data_structure_cone_evaluation_bounds_3_2 S n σ Z y' δ') : approximation_data_structure_cone_evaluation_bounds_3_2 S n σ Z y δ where
  η := c.η
  property_2 := c.property_2
  stabilizer_fixed_point_5 := c.stabilizer_fixed_point_5
  h_support_dist v := (c.h_support_dist v).trans delta_prime_eq
  pos := c.pos
  neg B := le_trans (by linarith) (c.neg B)
  error_bound_ratio := c.error_bound_ratio.trans (by linarith)
  gen j hj v := by
    have h := c.gen (f j) (by rw [hf]; exact hj) v
    rw [hf] at h
    linarith
  con j hj v boolean_component_weight := by
    have h := c.con (f j) (by rw [hf]; exact hj) v (by rw [hf]; exact boolean_component_weight)
    rw [hf] at h
    linarith

end spectral_character_approximation.cone_evaluation_bounds
