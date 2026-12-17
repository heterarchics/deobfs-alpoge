module
public import Proofs.binomial_cone_transform

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {n r : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0}

omit [Fact p.Prime] in
private lemma support_constraint_identity (hUI : U ⊆ open_interval_one_to_p p) {f : ℝ → ℝ≥0} (hf : ∀ μ ∉ U, f μ = 0) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f = f := by
  funext μ
  unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
  by_cases h : μ ∈ open_interval_one_to_p p
  · exact Set.indicator_of_mem h f
  · rw [Set.indicator_of_notMem h, hf μ fun hu => h (hUI hu)]

omit [Fact p.Prime] in
private lemma smul_indicator_eq_zero_outside (x : ℝ≥0) : ∀ μ ∉ U, (x • combined_subspace U) μ = 0 := by
  intro μ hμ
  simp [combined_subspace, Set.indicator_of_notMem hμ]

private lemma bilinear_form_smul_indicator (hUI : U ⊆ open_interval_one_to_p p) (a b : ℝ≥0) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a • combined_subspace U)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b • combined_subspace U)) =
      (a : ℝ) * b * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  rw [support_constraint_identity hUI (smul_indicator_eq_zero_outside a), support_constraint_identity hUI (smul_indicator_eq_zero_outside b), inner_product_module_map_teichmuller, inner_product_module_map_teichmuller,
    ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private lemma bilinear_form_smul_indicator_to_real (hUI : U ⊆ open_interval_one_to_p p) (b : ℝ≥0) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b • combined_subspace U)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => μ.toNNReal) =
      (b : ℝ) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  rw [support_constraint_identity hUI (smul_indicator_eq_zero_outside b), inner_product_module_map_teichmuller, inner_product_module_map_teichmuller, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · have hI : μ ∈ open_interval_one_to_p p := hUI hμ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hI, combined_subspace,
      Set.indicator_of_mem hμ]
    ring
  · simp [combined_subspace, Set.indicator_of_notMem hμ]

theorem entropy_difference_identity (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) (hc : antitone_finitely_supported n c) :
    cone_pairing_sum p n (decreasing_scalar_cone_sequence r n (combined_subspace U)) (scalar_multiple_of_set_sequence c U) -
        cone_pairing_sum p n (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) (scalar_multiple_of_set_sequence c U) =
      weighted_cone_sum_cone_evaluation_bounds_3 p n (scalar_multiple_of_set_sequence c U) := by
  set I : ℝ := inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) with hI
  unfold cone_pairing_sum additive_combinatorics_sieve.Cone.cross_sum_p_adic decreasing_scalar_cone_sequence scalar_multiple_of_set_sequence weighted_cone_sum_cone_evaluation_bounds_3
  have h1 : ∀ (k : ℕ) (i : Fin (r + 1)), ∑ j ∈ Finset.range n,
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((k • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i j • combined_subspace U)) =
        (k : ℝ) * ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro k i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hk : (k • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) j = (k : ℝ≥0) • combined_subspace U := by
      simp [additive_combinatorics_sieve.Cone.truncate_at_j, hjn, Nat.cast_smul_eq_nsmul]
    rw [hk, bilinear_form_smul_indicator hUI]
    push_cast
    ring
  have h2 : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n,
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i j • combined_subspace U)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => μ.toNNReal) =
        ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro i
    exact Finset.sum_congr rfl fun j _ => bilinear_form_smul_indicator_to_real hUI (c i j)
  simp only [h1, h2]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hir : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.is_lt
  rw [Nat.cast_sub hir, density_x]
  ring

end spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds
