module

public import Proofs.binomial_cone_transform
public import Proofs.weight_function_defs
public import Proofs.stabilizer_moment_inequality
public import Proofs.moment_upper_bound
public import Proofs.sum_squares_inequality

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds


variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

open Classical in
theorem three_point_counting_identity (S : zeta_measure_structure D) (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : product_finite_type → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {a : ℝ≥0} (ha : 0 < a)
    (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (b β)) (hc : ∀ β, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ open_interval_one_to_p p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (s : ℤ) :
    fibonacci_map_zmod_p p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
        (fun v => span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n (a • weight_function_linear r (b β) (c β)) (fun ω => Z ω β) (one_point_to_int v))
        (OnePoint.some (s : ZMod p)) =
      span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s := by
  haveI : Fact (1 < p) := ⟨by omega⟩
  have h1 : one_point_to_int (OnePoint.some (1 : ZMod p)) = 1 := by
    show (((1 : ZMod p).val : ℕ) : ℤ) = 1
    rw [ZMod.val_one]
    rfl
  have h2 : one_point_to_int (OnePoint.some (2 : ZMod p)) = 2 := by
    have : (2 : ZMod p).val = 2 := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((2 : ZMod p).val : ℕ) : ℤ) = 2
    rw [this]
    rfl
  have h3 : one_point_to_int (OnePoint.some (3 : ZMod p)) = 3 := by
    have : (3 : ZMod p).val = 3 := by
      rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((3 : ZMod p).val : ℕ) : ℤ) = 3
    rw [this]
    rfl
  have hK : ∀ β i j μ, weight_function_linear r (b β) (c β) i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ :=
    fun _ _ _ _ => rfl
  have remainder_containment : ∀ β i j μ, weight_function_adjusted r a (b β) (c β) i j μ =
      c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i).toNNReal * b β j μ := fun _ _ _ _ => rfl
  have hN : norm_from_origin (fibonacci_map_zmod_p p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n (a • weight_function_linear r (b β) (c β)) (fun ω => Z ω β) (one_point_to_int v))
      (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, norm_from_origin (cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    moment_inequality_stabilizer.main_inequality_bound_moment_inequality_stabilizer S hW hn hp hrp one_point_weighted_sum_probabilistic_independence_bounds ha b c hb hc hb01 hbs hcb (fun β => weight_function_linear r (b β) (c β))
      (fun β => weight_function_adjusted r a (b β) (c β)) hK remainder_containment one_point_to_int h1 h2 h3 s
  have hP : ∀ β, norm_from_origin (cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ inner_product_form (fibonacci_map_zmod_p p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n (a • weight_function_linear r (b β) (c β)) (fun ω => Z ω β) (one_point_to_int v))
      (OnePoint.some (s : ZMod p))) (cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s) := fun β =>
    moment_inequality_stabilizer.higher_moments_upper_bound S hW hn hp hrp one_point_weighted_sum_probabilistic_independence_bounds ha b c hb hc hb01 hbs hcb (fun β => weight_function_linear r (b β) (c β))
      (fun β => weight_function_adjusted r a (b β) (c β)) hK remainder_containment one_point_to_int h1 h2 h3 s β
  have hB : norm_from_origin (span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, norm_from_origin (cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    moment_inequality_stabilizer.sum_of_squares_inequality S hW hn hp hrp one_point_weighted_sum_probabilistic_independence_bounds ha b c hb hc hb01 hbs hcb (fun β => weight_function_linear r (b β) (c β))
      (fun β => weight_function_adjusted r a (b β) (c β)) hK remainder_containment s
  have hI : ∑ β, inner_product_form (fibonacci_map_zmod_p p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n (a • weight_function_linear r (b β) (c β)) (fun ω => Z ω β) (one_point_to_int v))
      (OnePoint.some (s : ZMod p))) (cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s) ≤ inner_product_form (fibonacci_map_zmod_p p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n (a • weight_function_linear r (b β) (c β)) (fun ω => Z ω β) (one_point_to_int v))
      (OnePoint.some (s : ZMod p))) (span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s) :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum _ Finset.univ _
  have hS : ∑ β, norm_from_origin (cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ inner_product_form (fibonacci_map_zmod_p p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n (a • weight_function_linear r (b β) (c β)) (fun ω => Z ω β) (one_point_to_int v))
      (OnePoint.some (s : ZMod p))) (span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s) :=
    (Finset.sum_le_sum fun β _ => hP β).trans hI
  have hd : dist (fibonacci_map_zmod_p p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n (a • weight_function_linear r (b β) (c β)) (fun ω => Z ω β) (one_point_to_int v))
      (OnePoint.some (s : ZMod p))) (span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ 0 := by
    rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure]
    linarith
  have h0 : dist (fibonacci_map_zmod_p p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n (a • weight_function_linear r (b β) (c β)) (fun ω => Z ω β) (one_point_to_int v))
      (OnePoint.some (s : ZMod p))) (span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s) = 0 :=
    le_antisymm (by nlinarith [dist_nonneg (x := fibonacci_map_zmod_p p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n (a • weight_function_linear r (b β) (c β)) (fun ω => Z ω β) (one_point_to_int v)) (OnePoint.some (s : ZMod p))) (y := span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s)]) dist_nonneg
  exact dist_eq_zero.mp h0

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
