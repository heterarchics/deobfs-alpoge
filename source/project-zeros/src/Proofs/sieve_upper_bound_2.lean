module

public import Proofs.truncated_matrix_construction
public import Proofs.weighted_node_inequality
public import Proofs.padic_valuation_log_bound
public import Proofs.theta_weighted_sum_bound
public import Proofs.sqrt_vanishing
public import Proofs.auxiliary_distance_bound
public import Proofs.eisenstein_lattice_prime_factors

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace labeled_edge_structure

theorem sieve_upper_bound_step_function_and_node_energy : ∃ C : ℝ, ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (F : labeled_edge_structure A k) (a H : ℕ) (c : step_function_structure_matrix_step_filtration_foundations A.M)
    (κ : ℝ) (b : ℕ) (a' : Fin k → A.M.F),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 0 < κ → 1 ≤ b → b ∣ 2 * F.pair_relation_def →
      (1 / k : ℝ) * ∑ w, d.D (F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.main_quantity +
          6 * (2 * F.pair_relation_def : ℕ) * ∑ v, F.fiber_weighted_sum v * auxiliary_distance_bound c (F.E.g v) κ b (F.E.z v) (a' v) +
          2 * (2 * F.pair_relation_def : ℕ) / (κ * b) * ∑ v, ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs,
            F.padic_log_weight v ℓ * additive_combinatorics_sieve.integrated ℓ c (F.node v : ZMod ℓ) b +
          C * k * (2 * F.pair_relation_def : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.pair_relation_def : ℕ) * Real.log (2 * a * H * k * (2 * F.pair_relation_def : ℕ)) := by
  obtain ⟨C, hC⟩ := main_inequality_with_constant
  refine ⟨C, fun A d k F a H c κ b a' ha hH hn hu hκ hb h_ceil_bound_13 => ?_⟩
  have h_padic_log_nonneg : ∀ v ℓ, 0 ≤ F.padic_log_weight v ℓ := fun v ℓ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  obtain ⟨θ, h_siegel_exists, theta_shift_ne_zero, hθ⟩ := V_sum.exists_theta_weighted_sum_bound c hκ hb F.pair_relation_def F.node (fun v ℓ => F.padic_log_weight v ℓ) h_padic_log_nonneg
    (fun v => eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs)
  have hdisc : ∀ v, F.eval_polynomial_at_node v ≠ 0 := by
    intro v
    unfold labeled_edge_structure.eval_polynomial_at_node labeled_edge_structure.node_polynomial_product_step_function_and_node_energy
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro w hw
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hw (F.inj h).symm
  have hΛ : ∀ v, 0 ≤ F.fiber_weighted_sum v := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hdisc v))
  have hB : Antitone (shifted_step_sequence c κ F.pair_relation_def θ) := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact c.anti (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
  have hfin : ∀ i, (shifted_step_sequence c κ F.pair_relation_def θ i).bdd_above_condition := fun i => c.deg _
  have hloc := F.log_abs_combined_upper_bound d hb h_ceil_bound_13 hB hfin
  have construction_bound := hC A d k F a H ha hH hn hu
  have hz : ∀ v, is_step_function_matrix_step_filtration_foundations (F.E.z v) F.pair_relation_def := fun v => by
    have h := F.E.int v
    rwa [F.r_formula_explicit_invariants v] at h
  have equivariant_data : ∀ v, _ := fun v => height_and_degree_simultaneous_bound A.mass c (F.E.det v) hκ hb h_ceil_bound_13 h_siegel_exists theta_shift_ne_zero (hz v) (a' v)
  have hΔ : ∀ v, 0 ≤ auxiliary_distance_bound c (F.E.g v) κ b (F.E.z v) (a' v) := fun v => by
    unfold auxiliary_distance_bound
    positivity
  have hR : (0 : ℝ) ≤ ((2 * F.pair_relation_def : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ∑ v, F.fiber_weighted_sum v * norm_from_origin (F.node_field_element v) ^ 2 ≤ weighted_sum_of_multiples F.pair_relation_def b (shifted_step_sequence c κ F.pair_relation_def θ) * ∑ v, F.fiber_weighted_sum v +
      2 * ((2 * F.pair_relation_def : ℕ) : ℝ) * ∑ v, F.fiber_weighted_sum v * auxiliary_distance_bound c (F.E.g v) κ b (F.E.z v) (a' v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := mul_le_mul_of_nonneg_left (equivariant_data v).2 (hΛ v)
    have hzs : F.node_field_element v = (F.E.z v).translate_step F.pair_relation_def := rfl
    rw [hzs]
    nlinarith [h]
  have h2 : 2 * ((2 * F.pair_relation_def : ℕ) : ℝ) * ∑ v, F.fiber_weighted_sum v * F.delta b (shifted_step_sequence c κ F.pair_relation_def θ) v ≤
      2 * ((2 * F.pair_relation_def : ℕ) : ℝ) * ∑ v, F.fiber_weighted_sum v * auxiliary_distance_bound c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (equivariant_data v).1 (hΛ v))
      (by positivity)
  have h3 : 0 ≤ ((2 * F.pair_relation_def : ℕ) : ℝ) * ∑ v, F.fiber_weighted_sum v * auxiliary_distance_bound c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_nonneg hR (Finset.sum_nonneg fun v _ => mul_nonneg (hΛ v) (hΔ v))
  have h4 := mul_le_mul_of_nonneg_left hθ (by positivity : (0 : ℝ) ≤ 2 * ((2 * F.pair_relation_def : ℕ) : ℝ))
  have h5 : 2 * ((2 * F.pair_relation_def : ℕ) : ℝ) * ((∑ v, ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs,
        F.padic_log_weight v ℓ * additive_combinatorics_sieve.integrated ℓ c (F.node v : ZMod ℓ) b) / (κ * b)) =
      2 * ((2 * F.pair_relation_def : ℕ) : ℝ) / (κ * b) * ∑ v, ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs,
        F.padic_log_weight v ℓ * additive_combinatorics_sieve.integrated ℓ c (F.node v : ZMod ℓ) b := by ring
  linarith [construction_bound, hloc, h1, h2, h3, h4, h5]

theorem sieve_upper_bound_with_discrete_data : ∃ C : ℝ, ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (F : labeled_edge_structure A k) (a H : ℕ) (k' : ℕ)
    (D' : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k') (b : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.pair_relation_def →
    (∀ v, D'.twisted_all_steps_in_complement (matrix_to_pair (F.E.g v))) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.main_quantity +
          6 * (2 * F.pair_relation_def : ℕ) * ∑ v, F.fiber_weighted_sum v *
            (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.mk_step_function_data.support_pair (matrix_to_pair (F.E.g v))) + b) +
          2 * (2 * F.pair_relation_def : ℕ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs,
            F.padic_log_weight v ℓ * additive_combinatorics_sieve.integrated ℓ D'.mk_step_function_data (F.node v : ZMod ℓ) b +
          C * k * (2 * F.pair_relation_def : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.pair_relation_def : ℕ) * Real.log (2 * a * H * k * (2 * F.pair_relation_def : ℕ)) := by
  obtain ⟨C, hC⟩ := sieve_upper_bound_step_function_and_node_energy
  refine ⟨C, fun A d k F a H k' D' b ha hH hn hu hk' hb h_ceil_bound_13 hoff => ?_⟩
  have transition_matrix_existence : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have h := hC A d k F a H D'.mk_step_function_data (k' : ℝ) b (fun v => ((k' : NNReal))⁻¹ • D'.mk_step_function_data.support_pair (matrix_to_pair (F.E.g v)))
    ha hH hn hu transition_matrix_existence hb h_ceil_bound_13
  have bounded_integral_power_and_root : ∀ v, auxiliary_distance_bound D'.mk_step_function_data (F.E.g v) (k' : ℝ) b (F.E.z v)
      (((k' : NNReal))⁻¹ • D'.mk_step_function_data.support_pair (matrix_to_pair (F.E.g v))) =
        2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.mk_step_function_data.support_pair (matrix_to_pair (F.E.g v))) + b := by
    intro v
    unfold auxiliary_distance_bound
    have hc := sqrt_expression_vanishing.sqrt_expression_vanishes A.mass D' hk' (F.E.det v) (hoff v)
    push_cast at hc ⊢
    rw [hc]
    ring
  simp only [bounded_integral_power_and_root] at h
  exact h

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights
