module
public import Proofs.measure_convolution_construction
public import Proofs.cone_measure_pairing
public import Proofs.zmod_coeff_map_surjective
public import Proofs.projection_integrability_pairing

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem construction_cone_separation_and_measure_2 : uniform_random_variable (index_split (p := p) ι r) := by
  have h := measurable_split_coordinates (ι := ι) (1 : transfer_structure_congruence p 0) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (1 : transfer_structure_congruence p 0) l) ω) = index_split (p := p) ι r := by
    funext ω l
    simp only [index_split]
    rw [scaled_grid_lattice.identity_coeff_at_index]
  rwa [e] at h

omit [W.IsDense] in
theorem open_subset_x (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) : all_satisfy_predicate 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) := by
  intro i
  have h := additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_measure_is_fejer_kernel_sequence (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have e : decreasing_scalar_cone_sequence r 1 (combined_subspace U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U) := by
    funext k μ
    simp only [decreasing_scalar_cone_sequence, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  rw [e]
  exact additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions _ h

theorem vanishes_outside_U : ∀ i j, ∀ μ ∉ U, decreasing_scalar_cone_sequence r 1 (combined_subspace U) i j μ = 0 := by
  intro i j μ hμ
  simp only [decreasing_scalar_cone_sequence, Pi.smul_apply]
  unfold additive_combinatorics_sieve.Cone.truncate_at_j
  split_ifs
  · simp [combined_subspace, Set.indicator_of_notMem hμ]
  · simp

theorem construction_cone_separation_and_measure_3 : nondecreasing_with_shifted_j p (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [decreasing_scalar_cone_sequence, Pi.smul_apply]
    exact nsmul_le_nsmul_left zero_le (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega)
  · simp only [decreasing_scalar_cone_sequence, Pi.smul_apply]
    unfold additive_combinatorics_sieve.Cone.truncate_at_j
    rw [if_neg (by omega)]
    simp

theorem nnreal_construction : approximate_nondecreasing p (fun μ => μ.toNNReal) (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) := by
  intro i j μ _
  have hir := i.isLt
  have hi : r - (i.castSucc : ℕ) = (r - (i.succ : ℕ)) + 1 := by
    simp only [Fin.val_succ, Fin.coe_castSucc]; omega
  have hb : additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U) j μ ≤ μ.toNNReal := by
    unfold additive_combinatorics_sieve.Cone.truncate_at_j
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [combined_subspace, Set.indicator_of_mem hμ]
      · simp [combined_subspace, Set.indicator_of_notMem hμ]
    · exact zero_le
  simp only [decreasing_scalar_cone_sequence, Pi.smul_apply, hi, succ_nsmul]
  exact add_le_add le_rfl hb

end spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
