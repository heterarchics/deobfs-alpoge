module

public import Proofs.frobenius_twist_limit
public import Proofs.independent_measure_additivity
import Proofs.smul_limit_approximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations approximation_step_and_fiber_data
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → weight_support_and_adic_conditions M) (s : OnePoint K)
theorem weight_monotone_under_embedding {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') (s') :
    norm_from_origin (limit_of_frobenius_twists p N z s) ≤ norm_from_origin (limit_of_frobenius_twists p N (fun v => d.to_module_map (z v)) s') := by
  have smul : ∀ (c : ℝ≥0) x, d.to_module_map (c • x) = c • d.to_module_map x := step_function_structure_entropy_decomposition_determinant.projection_smul _ _ _
  have cont : Continuous d.to_module_map := (step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one _ (d.length_preserved_by_graded Unit) (d.map_top_is_top Unit)).continuous
  have lim := fiber_limit_continuous p N (fun v _ => (cont.tendsto _).comp (tendsto_z_v p (z v))) s'
  refine le_of_tendsto_of_tendsto' ((fiber_limit_scaled p N z s).dist tendsto_const_nhds)
    (lim.dist tendsto_const_nhds) fun f => ?_
  obtain ⟨D, hD⟩ := fiber_data_exists_scaled p N f z
  obtain ⟨D', hD'⟩ := fiber_data_exists p N f (y := fun v => d.to_module_map (approximation_step_frobenius_approximation_convergence p f (z v))) fun v _ =>
    ⟨_, smul _ _ ▸ divisibility_preserved_under_map d (approximation_step_satisfies_condition p f (z v))⟩
  have level := height_bound_under_morphism_matrix_step_filtration_foundations d D D' (hD'.g.trans hD.g.symm) (fun v => by rw [hD'.z, hD.z, smul]) _ _
    (pair_s_one_ne_zero (tensor_decomposition_full p f s)) (pair_s_one_ne_zero (tensor_decomposition_full p f s'))
  rw [hD.fib, hD'.fib, norm_smul_normed_cone_structure, norm_smul_normed_cone_structure] at level
  exact le_of_mul_le_mul_left level (NNReal.coe_pos.2 (q_power_nonzero_monotone_retraction_generator_2 p f).bot_lt)
theorem distance_preserved_under_construction {n n' : weight_support_and_adic_conditions M} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z v)) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (limit_of_frobenius_twists p N z s) :=
  have eval_with_bound := hn.mirror_set_closure_properties
  fiber_step_closure p N (𝒟 := {S | step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' S}) eval_with_bound.2.1 eval_with_bound.1 eval_with_bound.2.2.2.2 (relation_preserved_under_eval n n' hn) hk s
private theorem shift_decomposition_with_scaling {n n' : weight_support_and_adic_conditions M} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    limit_of_frobenius_twists p N (fun v => approximation_step_frobenius_approximation_convergence p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • approximation_step_frobenius_approximation_convergence p f n) s =
      limit_of_frobenius_twists p N (fun v => approximation_step_frobenius_approximation_convergence p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • approximation_step_frobenius_approximation_convergence p f n := by
  obtain ⟨c, -, hc, step_bound_transfer⟩ := pairing_extension hn (inv_ne_zero (q_power_nonzero_monotone_retraction_generator_2 p f)) 0 (p ^ f * f)
  rw [inv_inv, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps, ← approximation_step_scaled_identity] at hc
  have eval_with_bound := hn.mirror_set_closure_properties
  have mult : ∀ t : ℝ≥0, (p : ℝ≥0) ^ (f + f) • (t / p ^ f) • approximation_step_frobenius_approximation_convergence p f n = t • c.z := fun t => by
    rw [hc, smul_smul, smul_smul, pow_add, mul_assoc, mul_div_cancel₀ _ (q_power_nonzero_monotone_retraction_generator_2 p f), mul_comm]
  have int : ∀ v, is_step_function_matrix_step_filtration_foundations ((p : ℝ≥0) ^ (f + f) • approximation_step_frobenius_approximation_convergence p f (z v)) (p ^ f * (p ^ f * f)) := fun v => by
    simpa only [pow_add, mul_smul, Nat.cast_pow] using (approximation_step_satisfies_condition p f (z v)).smul (p ^ f)
  obtain ⟨D, hD⟩ := fiber_data_exists p N (f + f) (y := fun v => approximation_step_frobenius_approximation_convergence p f (z v)) fun v _ => ⟨_, int v⟩
  obtain ⟨D', hD'⟩ := fiber_data_exists p N (f + f)
    (y := fun v => approximation_step_frobenius_approximation_convergence p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • approximation_step_frobenius_approximation_convergence p f n) fun v _ =>
      ⟨_, by rw [smul_sup_x, mult]; exact (int v).box (c.int.smul _)⟩
  have pair_from_finset : ∀ v, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels c.z c.z' (D.z v) := fun v a => by
    rw [hD.z, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (q_power_nonzero_monotone_retraction_generator_2 p _)]
    exact step_bound_transfer _ (approximation_step_preserves_domain p (𝒟 := {S | step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' S}) eval_with_bound.2.1 eval_with_bound.1 (hk _ (enumeration_mem_approximation_step_and_fiber_data N v)) f _)
  have level := eval_adds_shift c D D' (hD'.g.trans hD.g.symm) pair_from_finset (fun v => m (twisted_filtration N v))
    (fun v => by rw [hD'.z, hD.z, smul_sup_x, mult]) _ (pair_s_one_ne_zero (tensor_decomposition_full p (f + f) s))
  rw [hD.fib, hD'.fib, enumeration_sum_reindex N m, ← mult, ← smul_sup_x, Nat.cast_sum, Finset.sum_div] at level
  exact smul_left_cancel_nnreal (q_power_nonzero_monotone_retraction_generator_2 p _) level
theorem shift_linearity_of_construction {n n' : weight_support_and_adic_conditions M} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z v)) (a : OnePoint K → ℝ≥0) :
    limit_of_frobenius_twists p N (fun v => z v ⊞₂ a v • n) s = limit_of_frobenius_twists p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have left := fiber_limit_continuous p N
    (fun v _ => box2_op_continuous (tendsto_z_v p (z v)) (tendsto_smul_nnreal (floor_powers_approximate p (a v)) (tendsto_z_v p n))) s
  have right := box2_op_continuous (fiber_limit_scaled p N z s)
    (tendsto_smul_nnreal (tendsto_finsetSum N fun v _ => floor_powers_approximate p (a v)) (tendsto_z_v p n))
  exact tendsto_nhds_unique left (right.congr fun f => (shift_decomposition_with_scaling p N z s hn hk f _).symm)
theorem independent_construction_additivity {𝒰 𝒰' : Set (matrix_over_unit M)} (h : Indep 𝒰 𝒰') (hz : ∀ v ∈ N, ∀ a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰' Unit ((z' v).step a)) :
    limit_of_frobenius_twists p N (fun v => z v ⊞₂ z' v) s = limit_of_frobenius_twists p N z s ⊞₂ limit_of_frobenius_twists p N z' s := by
  refine tendsto_nhds_unique
    (fiber_limit_continuous p N (fun v _ => box2_op_continuous (tendsto_z_v p (z v)) (tendsto_z_v p (z' v))) s)
    ((box2_op_continuous (fiber_limit_scaled p N z s) (fiber_limit_scaled p N z' s)).congr fun f => ?_)
  obtain ⟨E, hE⟩ := fiber_data_exists_scaled p N f z
  obtain ⟨E', h_k_exists⟩ := fiber_data_exists_scaled p N f z'
  obtain ⟨E'', h_inclusion_matrix⟩ := fiber_data_exists p N f (y := fun v => approximation_step_frobenius_approximation_convergence p f (z v) ⊞₂ approximation_step_frobenius_approximation_convergence p f (z' v)) fun v _ =>
    ⟨_, by rw [smul_sup_x]; exact (approximation_step_satisfies_condition p f _).box (approximation_step_satisfies_condition p f _)⟩
  have feasible_set_def : ∀ {𝒱 : Set (matrix_over_unit M)} {y : weight_support_and_adic_conditions M}, (∀ a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒱 Unit (y.step a)) →
      ∀ a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒱 Unit (((p : ℝ≥0) ^ f • approximation_step_frobenius_approximation_convergence p f y).step a) := fun hy a => by
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (q_power_nonzero_monotone_retraction_generator_2 p _)]
    exact approximation_step_preserves_domain p (𝒟 := {A | matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive _ Unit A}) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.top _) (.bot _) hy f _
  have level := matrix_step_filtration_foundations.add h E E' E'' (fun v => hE.z v ▸ feasible_set_def (hz _ (enumeration_mem_approximation_step_and_fiber_data N v)))
    (fun v => h_k_exists.z v ▸ feasible_set_def (hz' _ (enumeration_mem_approximation_step_and_fiber_data N v))) ⟨h_k_exists.g.trans hE.g.symm, h_inclusion_matrix.g.trans hE.g.symm⟩
    (fun v => by rw [h_inclusion_matrix.z, hE.z, h_k_exists.z, smul_sup_x]) _ (pair_s_one_ne_zero (tensor_decomposition_full p f s))
  rw [hE.fib, h_k_exists.fib, h_inclusion_matrix.fib, ← smul_sup_x] at level
  exact (smul_left_cancel_nnreal (q_power_nonzero_monotone_retraction_generator_2 p _) level).symm
end entropy_decomposition_determinant.probabilistic_independence_bounds
