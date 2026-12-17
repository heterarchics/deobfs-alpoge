module

public import Proofs.sieve_upper_bound_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem derivative_as_product_formula {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : arithmetic_geometry_heights.labeled_edge_structure A k) (v : Fin k) :
    F.eval_polynomial_at_node v = ∏ w ∈ Finset.univ.erase v, (F.node v - F.node w) := by
  simp [arithmetic_geometry_heights.labeled_edge_structure.eval_polynomial_at_node, arithmetic_geometry_heights.labeled_edge_structure.node_polynomial_product_step_function_and_node_energy, Polynomial.eval_prod]

theorem field_value_nonzero {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : arithmetic_geometry_heights.labeled_edge_structure A k) (v : Fin k) : F.eval_polynomial_at_node v ≠ 0 := by
  rw [derivative_as_product_formula]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem log_sum_nonneg {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : arithmetic_geometry_heights.labeled_edge_structure A k) (v : Fin k) : 0 ≤ F.fiber_weighted_sum v := by
  unfold arithmetic_geometry_heights.labeled_edge_structure.fiber_weighted_sum
  apply Real.log_nonneg
  have h := field_value_nonzero F v
  have : (1 : ℤ) ≤ |F.eval_polynomial_at_node v| := Int.one_le_abs h
  exact_mod_cast this

theorem node_weight_log_bound {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : arithmetic_geometry_heights.labeled_edge_structure A k) (H : ℕ) (hH : 1 ≤ H)
    (extended_node_to_base : ∀ v, |F.node v| ≤ H) (v : Fin k) : F.fiber_weighted_sum v ≤ k * Real.log (2 * H) := by
  have hL : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  unfold arithmetic_geometry_heights.labeled_edge_structure.fiber_weighted_sum
  rw [derivative_as_product_formula]
  push_cast
  rw [Finset.abs_prod, Real.log_prod]
  · calc ∑ w ∈ Finset.univ.erase v, Real.log |(F.node v : ℝ) - F.node w|
        ≤ ∑ w ∈ Finset.univ.erase v, Real.log (2 * H) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have kernel_nonzero_2 : (F.node v : ℝ) - F.node w ≠ 0 := by
            have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h =>
              (Finset.ne_of_mem_erase hw) (F.inj h).symm
            exact_mod_cast this
          apply Real.log_le_log (abs_pos.mpr kernel_nonzero_2)
          have h1 : |(F.node v : ℝ)| ≤ H := by exact_mod_cast extended_node_to_base v
          have h2 : |(F.node w : ℝ)| ≤ H := by exact_mod_cast extended_node_to_base w
          calc |(F.node v : ℝ) - F.node w| ≤ |(F.node v : ℝ)| + |(F.node w : ℝ)| := abs_sub _ _
            _ ≤ 2 * H := by linarith
      _ = ((Finset.univ.erase v).card : ℝ) * Real.log (2 * H) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * Real.log (2 * H) := by
          apply mul_le_mul_of_nonneg_right _ hL
          have : (Finset.univ.erase v).card ≤ k := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
            omega
          exact_mod_cast this
  · intro w hw
    have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm
    exact abs_ne_zero.mpr (by exact_mod_cast this)

theorem sum_node_weight_log_bound {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : arithmetic_geometry_heights.labeled_edge_structure A k) (H : ℕ) (hH : 1 ≤ H)
    (extended_node_to_base : ∀ v, |F.node v| ≤ H) : ∑ v, F.fiber_weighted_sum v ≤ k ^ 2 * Real.log (2 * H) := by
  calc ∑ v, F.fiber_weighted_sum v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
        Finset.sum_le_sum fun v _ => node_weight_log_bound F H hH extended_node_to_base v
    _ = k ^ 2 * Real.log (2 * H) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem prime_component_nonneg {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : arithmetic_geometry_heights.labeled_edge_structure A k) (v : Fin k) (ℓ : Nat.Primes) :
    0 ≤ F.padic_log_weight v ℓ := by
  unfold arithmetic_geometry_heights.labeled_edge_structure.padic_log_weight
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem node_weight_prime_decomposition {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : arithmetic_geometry_heights.labeled_edge_structure A k) (v : Fin k) :
    ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs, F.padic_log_weight v ℓ = F.fiber_weighted_sum v := by
  set n := (F.eval_polynomial_at_node v).natAbs with hn
  have habs : |(F.eval_polynomial_at_node v : ℝ)| = (n : ℝ) := by rw [hn, Nat.cast_natAbs, Int.cast_abs]
  unfold arithmetic_geometry_heights.labeled_edge_structure.fiber_weighted_sum
  rw [habs, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  symm
  calc ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p
      = ∑ p ∈ n.primeFactors.filter Nat.Prime, (n.factorization p : ℝ) * Real.log p := by
        rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp]
    _ = ∑ p ∈ (n.primeFactors.subtype Nat.Prime).map (Function.Embedding.subtype _),
          (n.factorization p : ℝ) * Real.log p := by rw [Finset.subtype_map]
    _ = ∑ ℓ ∈ n.primeFactors.subtype Nat.Prime, (n.factorization ℓ : ℝ) * Real.log ℓ :=
        Finset.sum_map _ _ _
    _ = _ := Finset.sum_congr rfl fun ℓ _ => by
        unfold arithmetic_geometry_heights.labeled_edge_structure.padic_log_weight
        rw [Nat.factorization_def _ ℓ.2]
        rfl

theorem local_density_nonneg {k' : ℕ} {A : matroid_structure_entropy_decomposition_determinant_3} (D' : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k') (ℓ : Nat.Primes) (x : ZMod ℓ) (q : ℕ) :
    0 ≤ additive_combinatorics_sieve.integrated ℓ D'.mk_step_function_data x q := by
  unfold additive_combinatorics_sieve.integrated
  exact MeasureTheory.integral_nonneg fun a => additive_combinatorics_sieve.nonneg_additive_combinatorics_sieve_5 ℓ (D'.mk_step_function_data.deg a) x q

theorem descent_bound_with_approximate_data : ∃ C : ℝ, ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (F : arithmetic_geometry_heights.labeled_edge_structure A k) (a H k' : ℕ)
    (D' : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k') (b : ℕ) (err decode_integer_from_nat : ℝ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.pair_relation_def →
    (∀ v, D'.twisted_all_steps_in_complement (matrix_to_pair (F.E.g v))) → 0 ≤ decode_integer_from_nat → 0 ≤ err →
    (∀ v, dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.mk_step_function_data.support_pair (matrix_to_pair (F.E.g v))) ≤ decode_integer_from_nat) →
    (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, additive_combinatorics_sieve.integrated ℓ D'.mk_step_function_data v q ≤ err) →
    ∃ w : Fin k, d.D (F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))) ≤
      ∑ v, d.D (F.E.z v) + Real.log a * F.main_quantity +
        12 * F.pair_relation_def * k ^ 2 * Real.log (2 * H) * (2 * decode_integer_from_nat + b) +
        4 * F.pair_relation_def * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) +
        C * k * (2 * F.pair_relation_def : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        C * k ^ 2 * (2 * F.pair_relation_def : ℕ) * Real.log (2 * a * H * k * (2 * F.pair_relation_def : ℕ)) := by
  obtain ⟨C, hC⟩ := arithmetic_geometry_heights.labeled_edge_structure.sieve_upper_bound_with_discrete_data
  refine ⟨C, ?_⟩
  intro A d k F a H k' D' b err decode_integer_from_nat ha hH extended_node_to_base hu hk' hb h_ceil_bound_13 hoff det_nonzero h_sum_bound_3 hdist add_order_eq_n
  have h_sieve_weight_2 := hC A d k F a H k' D' b ha hH extended_node_to_base hu hk' hb h_ceil_bound_13 hoff
  have transition_matrix_existence : (0 : ℝ) < k := by
    have := F.two_le
    exact_mod_cast (by omega : 0 < k)
  obtain ⟨w, -, hw⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun w => d.D (F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))))
    (g := fun _ => (1 / k : ℝ) * ∑ w, d.D (F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))))
    ⟨⟨0, by have := F.two_le; omega⟩, Finset.mem_univ _⟩
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel transition_matrix_existence.ne', one_mul])
  have hw' : d.D (F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))) ≤ (1 / k : ℝ) * ∑ w, d.D (F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))) := hw
  refine ⟨w, ?_⟩
  have hS := sum_node_weight_log_bound F H hH extended_node_to_base
  have corollary_Q : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hA : 6 * ((2 * F.pair_relation_def : ℕ) : ℝ) * ∑ v, F.fiber_weighted_sum v *
      (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.mk_step_function_data.support_pair (matrix_to_pair (F.E.g v))) + b) ≤
      12 * F.pair_relation_def * k ^ 2 * Real.log (2 * H) * (2 * decode_integer_from_nat + b) := by
    have h1 : ∑ v, F.fiber_weighted_sum v *
        (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.mk_step_function_data.support_pair (matrix_to_pair (F.E.g v))) + b) ≤
        (∑ v, F.fiber_weighted_sum v) * (2 * decode_integer_from_nat + b) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by linarith [hdist v]) (log_sum_nonneg F v)
    have h2 : (∑ v, F.fiber_weighted_sum v) * (2 * decode_integer_from_nat + b) ≤ (k ^ 2 * Real.log (2 * H)) * (2 * decode_integer_from_nat + b) :=
      mul_le_mul_of_nonneg_right hS (by linarith)
    have hR : (0 : ℝ) ≤ 6 * ((2 * F.pair_relation_def : ℕ) : ℝ) := by positivity
    calc _ ≤ 6 * ((2 * F.pair_relation_def : ℕ) : ℝ) * ((k ^ 2 * Real.log (2 * H)) * (2 * decode_integer_from_nat + b)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hR
      _ = _ := by push_cast; ring
  have hB : 2 * ((2 * F.pair_relation_def : ℕ) : ℝ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs,
      F.padic_log_weight v ℓ * additive_combinatorics_sieve.integrated ℓ D'.mk_step_function_data (F.node v : ZMod ℓ) b ≤
      4 * F.pair_relation_def * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) := by
    have h1 : ∀ v, ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs,
        F.padic_log_weight v ℓ * additive_combinatorics_sieve.integrated ℓ D'.mk_step_function_data (F.node v : ZMod ℓ) b ≤ F.fiber_weighted_sum v * err := by
      intro v
      rw [← node_weight_prime_decomposition F v, Finset.sum_mul]
      refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (prime_component_nonneg F v ℓ)
      exact le_trans (Finset.single_le_sum (f := fun x => additive_combinatorics_sieve.integrated ℓ D'.mk_step_function_data x b)
        (fun x _ => local_density_nonneg D' ℓ x b) (Finset.mem_univ (F.node v : ZMod ℓ))) (add_order_eq_n ℓ b)
    have h2 : ∑ v, ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs,
        F.padic_log_weight v ℓ * additive_combinatorics_sieve.integrated ℓ D'.mk_step_function_data (F.node v : ZMod ℓ) b ≤ (k ^ 2 * Real.log (2 * H)) * err :=
      calc _ ≤ ∑ v, F.fiber_weighted_sum v * err := Finset.sum_le_sum fun v _ => h1 v
        _ = (∑ v, F.fiber_weighted_sum v) * err := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hS h_sum_bound_3
    have hc : (0 : ℝ) ≤ 2 * ((2 * F.pair_relation_def : ℕ) : ℝ) / ((k' : ℝ) * b) := by positivity
    calc _ ≤ 2 * ((2 * F.pair_relation_def : ℕ) : ℝ) / ((k' : ℝ) * b) * ((k ^ 2 * Real.log (2 * H)) * err) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ = _ := by push_cast; ring
  linarith [h_sieve_weight_2, hw', hA, hB]

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results
