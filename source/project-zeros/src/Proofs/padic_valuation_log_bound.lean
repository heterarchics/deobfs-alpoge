module

public import Proofs.submodule_dimension_delta
public import Proofs.valuation_sum_inequality
public import Proofs.interpolation_matrix_measure
public import Proofs.eisenstein_lattice_prime_factors

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace labeled_edge_structure

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem field_value_nonzero (v : Fin k) : F.eval_polynomial_at_node v ≠ 0 := by
  unfold eval_polynomial_at_node node_polynomial_product_step_function_and_node_energy
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem log_abs_via_padic_val (v : Fin k) :
    F.fiber_weighted_sum v = ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs,
      Real.log ℓ * (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) := by
  have hu : (F.eval_polynomial_at_node v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.field_value_nonzero v)
  have h := eisenstein_lattice_construction.log_prime_factorization hu
  have e1 : ∀ ℓ : Nat.Primes, padicValInt ℓ (((F.eval_polynomial_at_node v).natAbs : ℕ) : ℤ) = padicValInt ℓ (F.eval_polynomial_at_node v) :=
    fun ℓ => by rw [padicValInt.of_nat]; rfl
  simp only [e1] at h
  rw [fiber_weighted_sum, h, Nat.cast_natAbs, Int.cast_abs]

theorem padic_val_zero_outside_support {v : Fin k} {ℓ : Nat.Primes}
    (h : ℓ ∉ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs) : padicValInt ℓ (F.eval_polynomial_at_node v) = 0 := by
  have hu : (F.eval_polynomial_at_node v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.field_value_nonzero v)
  rw [eisenstein_lattice_construction.prime_divides_iff hu] at h
  exact padicValNat.eq_zero_of_not_dvd h

theorem delta_nonneg_step_function_and_node_energy (b : ℕ) (B : ℕ → integral_element_structure A.M) (v : Fin k) : 0 ≤ F.delta b B v := by
  unfold delta dimension_difference
  exact sub_nonneg.mpr (finite_strict_complete_distance.rank_monotone_in_naturals inf_le_left)

theorem S_is_valid : A.sub_module_closure_inductive F.S :=
  matroid_structure_entropy_decomposition_determinant_3.sub_preserves fun v => by
    unfold matrix_step_filtration_foundations.reverse_window_sequence
    exact matroid_structure_entropy_decomposition_determinant_3.fintype_submodule_property fun i => (F.E.fin v).2 _

theorem padic_valuation_upper_bound (d : entropy_structure A) (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * F.pair_relation_def)
    {B : ℕ → integral_element_structure A.M} (hB : Antitone B) (hfin : ∀ i, (B i).bdd_above_condition) :
    1 / 2 * weighted_sum_of_multiples F.pair_relation_def b B * ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) ≤
      A.local_relative_measure ℓ F.interpolation_matrix F.S + ∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * F.delta b B v +
        ∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, additive_combinatorics_sieve.valuation_at_height_one ℓ (B i) (F.node v : ZMod ℓ) b := by
  have h1 := F.main_inequality_antitone ℓ hb h_ceil_bound_13 hB hfin
  have h2 := F.antitone_chain_measure_bound ℓ hb h_ceil_bound_13 hB hfin
  have kernel_nonzero_2 : A.prime_local_relation_measure ℓ F.interpolation_matrix F.S ≠ ⊤ := matroid_structure_entropy_decomposition_determinant_3.finite_implies_measure_finite (ℓ := ℓ) (d.summable F.interpolation_matrix F.S F.S_is_valid)
  have he : ∀ v, 0 ≤ F.p_adic_weight_step_function_and_node_energy ℓ v := fun v => by unfold p_adic_weight_step_function_and_node_energy; positivity
  have corollary_Q : 0 ≤ ∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * F.delta b B v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (he v) (F.delta_nonneg_step_function_and_node_energy b B v)
  have hc0 : 0 ≤ ∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, additive_combinatorics_sieve.valuation_at_height_one ℓ (B i) (F.node v : ZMod ℓ) b :=
    Finset.sum_nonneg fun v _ =>
      mul_nonneg (he v) (Finset.sum_nonneg fun i _ => additive_combinatorics_sieve.nonneg_additive_combinatorics_sieve_5 ℓ (hfin i) _ _)
  have h3 := h1.trans (add_le_add h2 le_rfl)
  rw [← ENNReal.ofReal_toReal kernel_nonzero_2, ← ENNReal.ofReal_add ENNReal.toReal_nonneg corollary_Q,
    ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg corollary_Q) hc0,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg ENNReal.toReal_nonneg corollary_Q) hc0)] at h3
  rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal (ℓ := ℓ)]
  exact h3

theorem log_abs_combined_upper_bound (d : entropy_structure A) {b : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * F.pair_relation_def) {B : ℕ → integral_element_structure A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).bdd_above_condition) :
    1 / 2 * weighted_sum_of_multiples F.pair_relation_def b B * ∑ v, F.fiber_weighted_sum v - 2 * (2 * F.pair_relation_def : ℕ) * ∑ v, F.fiber_weighted_sum v * F.delta b B v -
        2 * (2 * F.pair_relation_def : ℕ) * ∑ v, ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs,
          F.padic_log_weight v ℓ * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, additive_combinatorics_sieve.valuation_at_height_one ℓ (B i) (F.node v : ZMod ℓ) b ≤
      A.delta_i F.interpolation_matrix F.S := by
  classical
  set T : Finset Nat.Primes := Finset.univ.biUnion fun v => eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs
  have hsub : ∀ v, eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs ⊆ T := fun v =>
    Finset.subset_biUnion_of_mem (fun v => eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs) (Finset.mem_univ v)
  have nonvanishing_log_representation : ∀ ℓ : Nat.Primes, 0 ≤ Real.log (ℓ : ℝ) := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  let G : Fin k → Nat.Primes → ℝ := fun v ℓ => Real.log ℓ * (1 / 2 * weighted_sum_of_multiples F.pair_relation_def b B -
      2 * ((2 * F.pair_relation_def : ℕ) : ℝ) * F.delta b B v -
      2 * ((2 * F.pair_relation_def : ℕ) : ℝ) * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, additive_combinatorics_sieve.valuation_at_height_one ℓ (B i) (F.node v : ZMod ℓ) b)
  have existence_special_eigenvector : ∀ ℓ : Nat.Primes, Real.log ℓ * (1 / 2 * weighted_sum_of_multiples F.pair_relation_def b B * ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) -
      ∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * F.delta b B v -
      ∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, additive_combinatorics_sieve.valuation_at_height_one ℓ (B i) (F.node v : ZMod ℓ) b) =
      ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) * G v ℓ := by
    intro ℓ
    have e : ∀ v ∈ (Finset.univ : Finset (Fin k)), (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) * G v ℓ =
        Real.log ℓ * (1 / 2 * weighted_sum_of_multiples F.pair_relation_def b B) * (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) -
        Real.log ℓ * (F.p_adic_weight_step_function_and_node_energy ℓ v * F.delta b B v) -
        Real.log ℓ * (F.p_adic_weight_step_function_and_node_energy ℓ v * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, additive_combinatorics_sieve.valuation_at_height_one ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro v _
      simp only [G, p_adic_weight_step_function_and_node_energy]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hcomm : ∑ ℓ ∈ T, ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) * G v ℓ =
      ∑ v, ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) * G v ℓ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_subset (hsub v) fun ℓ _ hℓ => ?_).symm
    rw [F.padic_val_zero_outside_support hℓ]
    simp
  have extended_node_to_base : ∀ v, ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) * G v ℓ =
      1 / 2 * weighted_sum_of_multiples F.pair_relation_def b B * F.fiber_weighted_sum v - 2 * ((2 * F.pair_relation_def : ℕ) : ℝ) * (F.fiber_weighted_sum v * F.delta b B v) -
        2 * ((2 * F.pair_relation_def : ℕ) : ℝ) * ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs,
          F.padic_log_weight v ℓ * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, additive_combinatorics_sieve.valuation_at_height_one ℓ (B i) (F.node v : ZMod ℓ) b := by
    intro v
    have e : ∀ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) * G v ℓ =
        (1 / 2 * weighted_sum_of_multiples F.pair_relation_def b B - 2 * ((2 * F.pair_relation_def : ℕ) : ℝ) * F.delta b B v) *
          (Real.log ℓ * (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ)) -
        2 * ((2 * F.pair_relation_def : ℕ) : ℝ) *
          (F.padic_log_weight v ℓ * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, additive_combinatorics_sieve.valuation_at_height_one ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro ℓ _
      simp only [G, padic_log_weight]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← F.log_abs_via_padic_val v]
    ring
  have hsum := matroid_structure_entropy_decomposition_determinant_3.summable_log_primes_times (d.summable F.interpolation_matrix F.S F.S_is_valid)
  calc _ = ∑ v, (1 / 2 * weighted_sum_of_multiples F.pair_relation_def b B * F.fiber_weighted_sum v -
          2 * ((2 * F.pair_relation_def : ℕ) : ℝ) * (F.fiber_weighted_sum v * F.delta b B v) -
          2 * ((2 * F.pair_relation_def : ℕ) : ℝ) * ∑ ℓ ∈ eisenstein_lattice_construction.prime_factors_finset_eisenstein_lattice_construction (F.eval_polynomial_at_node v).natAbs,
            F.padic_log_weight v ℓ * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, additive_combinatorics_sieve.valuation_at_height_one ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ = ∑ ℓ ∈ T, Real.log ℓ * (1 / 2 * weighted_sum_of_multiples F.pair_relation_def b B * ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) -
          ∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * F.delta b B v -
          ∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, additive_combinatorics_sieve.valuation_at_height_one ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_congr rfl fun ℓ _ => existence_special_eigenvector ℓ, hcomm]
        exact Finset.sum_congr rfl fun v _ => (extended_node_to_base v).symm
    _ ≤ ∑ ℓ ∈ T, Real.log ℓ * A.local_relative_measure ℓ F.interpolation_matrix F.S :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
          (by linarith [F.padic_valuation_upper_bound d ℓ hb h_ceil_bound_13 hB hfin]) (nonvanishing_log_representation ℓ)
    _ ≤ A.delta_i F.interpolation_matrix F.S := hsum.sum_le_tsum T fun ℓ _ => mul_nonneg (nonvanishing_log_representation ℓ) ENNReal.toReal_nonneg

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights
