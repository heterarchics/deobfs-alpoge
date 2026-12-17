module
public import Proofs.binomial_cone_transform
public import Proofs.weighted_sum_generators
import Proofs.teichmuller_inner_product
import Proofs.convex_finsum_properties
import Proofs.finset_sum_cone_lemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}

private theorem cone_measure_difference_linearity {c : Fin (r + 1) → ℕ → ℝ≥0} {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) (i : Fin (r + 1))
    (m : ℕ) : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (scalar_multiple_of_set_sequence c U i m - scalar_multiple_of_set_sequence c U i (m + 1)) = (c i m - c i (m + 1)) • entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U := by
  funext μ
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, scalar_multiple_of_set_sequence]
  by_cases h : μ ∈ open_interval_one_to_p p
  · rw [Set.indicator_of_mem h]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have h0 : entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U μ = 0 := Set.indicator_of_notMem (fun hu => h (hUI hu)) _
    rw [Set.indicator_of_notMem h]
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]

theorem cone_equality_with_scaled_measure {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ open_interval_one_to_p p) {E : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n (scalar_multiple_of_set_sequence c U) E = S.truncation_defect (entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U) n (fun α ω => E ω α) (spectral_character_approximation.cone_evaluation_bounds.core_morphism_map n c) := by
  have hpf : approximation_transfer_3 p (entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U) := integrable_indicator_set hU.measurableSet hUI
  simp only [additive_combinatorics_sieve.Cone.cone_module_from_family, additive_combinatorics_sieve.mollifier_function_construction, entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure.truncation_defect]
  refine entropy_decomposition_determinant.probabilistic_independence_bounds.finset_sum_congr_modular_pair_constructions fun α _ => ?_
  have fiberwise_indep : uniform_random_variable fun ω => E ω α := ((indep_pi_iff (E := fun α ω => E ω α)).1 hE).1 α
  calc span_of_finset_pairwise (Finset.range n) (fun m => S.G (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (scalar_multiple_of_set_sequence c U α m - scalar_multiple_of_set_sequence c U α (m + 1))) n (m + 1)
          fun ω => E ω α)
      = span_of_finset_pairwise (Finset.range n) (fun m => (c α m - c α (m + 1)) • S.G (entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U) n (m + 1)
          fun ω => E ω α) :=
        entropy_decomposition_determinant.probabilistic_independence_bounds.finset_sum_congr_modular_pair_constructions fun m hm => by
          rw [cone_measure_difference_linearity hUI α m, S.g_homogeneous_in_gamma hpf _ (Finset.mem_range.1 hm) fiberwise_indep]
    _ = span_of_finset_pairwise Finset.univ (fun j : Fin n => (c α j - c α (j + 1)) • S.G (entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U) n (j + 1)
          fun ω => E ω α) :=
        entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.finsum_range_eq_univ_fin (S.cone_nonempty_and_members_in_E fiberwise_indep).1
          fun j hj => Cone.smul _ (Cone.gen (Or.inl ⟨_, _, hpf, hj, rfl⟩))
    _ = _ := rfl

private theorem telescoping_sum_antitone (f : ℕ → ℝ≥0) (hf : Antitone f) {k : ℕ} (m : ℕ) (hm : k ≤ m) :
    ∑ q ∈ Finset.Ico k m, (f q - f (q + 1)) + f m = f k := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m final_assembly_result ih =>
    rw [Finset.sum_Ico_succ_top final_assembly_result, add_assoc, tsub_add_cancel_of_le (hf (Nat.le_succ m)), ih]

theorem filtered_sum_equals_coefficient {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported n c) (i : Fin (r + 1)) (j : ℕ) :
    ∑ q ∈ (Finset.univ : Finset (Fin n)).filter (fun q : Fin n => j ≤ (q : ℕ)), spectral_character_approximation.cone_evaluation_bounds.core_morphism_map n c (i, q) = c i j := by
  have hq : ∀ q : Fin n, (if j ≤ (q : ℕ) then spectral_character_approximation.cone_evaluation_bounds.core_morphism_map n c (i, q) else 0) =
      (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) q := fun _ => rfl
  rw [Finset.sum_filter, Finset.sum_congr rfl fun q _ => hq q,
    Fin.sum_univ_eq_sum_range (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) n,
    ← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun m => j ≤ m) = Finset.Ico j n := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact and_comm
  rw [hs]
  by_cases hj : j ≤ n
  · have h := telescoping_sum_antitone (c i) (hc.1 i) n hj
    rwa [hc.2 i n le_rfl, add_zero] at h
  · push_neg at hj
    rw [Finset.Ico_eq_empty_of_le hj.le, Finset.sum_empty, hc.2 i j hj.le]

end spectral_character_approximation.cone_evaluation_bounds
