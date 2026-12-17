module
public import Proofs.sieve_weighted_measure
public import Proofs.cone_construction_properties
public import Proofs.joint_measure_shifts
public import Proofs.step_function_integration
public import Proofs.valuation_norm_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem decreasing_truncated_sequence_prop.add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) : decreasing_truncated_sequence_prop n (a + b) := by
  unfold decreasing_truncated_sequence_prop at *
  obtain ⟨upper_half_digit, ⟨galois_orbit_integer_forms, h_sq_eq⟩, twisted_section, complex_norm_bound⟩ := ha
  obtain ⟨reduction_maps_element_into_image, ⟨q_expansion_image_ball, h_extra_bound_3⟩, index_map_fin2_to_fin7, map_to_V⟩ := hb
  refine ⟨fun m => (upper_half_digit m).add (reduction_maps_element_into_image m), ⟨galois_orbit_integer_forms + q_expansion_image_ball, fun m μ => add_le_add (h_sq_eq m μ) (h_extra_bound_3 m μ)⟩,
    fun m μ => add_le_add (twisted_section m μ) (index_map_fin2_to_fin7 m μ), fun m hm => ?_⟩
  show a m + b m = 0
  rw [complex_norm_bound m hm, map_to_V m hm, add_zero]

theorem decreasing_truncated_sequence_prop.smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  unfold decreasing_truncated_sequence_prop at *
  obtain ⟨upper_half_digit, ⟨galois_orbit_integer_forms, h_sq_eq⟩, twisted_section, complex_norm_bound⟩ := ha
  refine ⟨fun m => (upper_half_digit m).const_smul t, ⟨t * galois_orbit_integer_forms, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show t * a m μ ≤ t * galois_orbit_integer_forms
    exact mul_le_mul_of_nonneg_left (h_sq_eq m μ) (by positivity)
  · show t * a (m + 1) μ ≤ t * a m μ
    exact mul_le_mul_of_nonneg_left (twisted_section m μ) (by positivity)
  · show t • a m = 0
    rw [complex_norm_bound m hm, _root_.smul_zero]

private theorem base_case_base_case_and_polynomial_bound (n : ℕ) : decreasing_truncated_sequence_prop n 0 := by
  unfold decreasing_truncated_sequence_prop
  exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem property_list_sum {n : ℕ} {ι : Type} (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, decreasing_truncated_sequence_prop n (f i)) :
    decreasing_truncated_sequence_prop n (l.map f).sum := by
  induction l with
  | nil => exact base_case_base_case_and_polynomial_bound n
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (hl i List.mem_cons_self).add (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))

theorem foldr_zero_eq_zero {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type} (l : List ι) :
    (l.map fun _ => (0 : X)).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.foldr_cons, ih, entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right]

theorem Core.map_commutes_with_list_foldr {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W) {ι : Type} (g : ι → c.W'.M.F)
    (l : List ι) : c.core_morphism_map ((l.map g).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.core_morphism_map (g i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.zero_probabilistic_independence_bounds
  | cons i l ih => rw [List.map_cons, List.foldr_cons, c.additive_probabilistic_independence_bounds, ih, List.map_cons, List.foldr_cons]

theorem sum_eval_commutes_with_foldr {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ} {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) {ι : Type}
    (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, decreasing_truncated_sequence_prop n (f i)) :
    mollifier_function_construction S n (l.map f).sum E = (l.map fun i => mollifier_function_construction S n (f i) E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact Cone.P_zero_eq_zero S hE
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, Cone.cone_construction_additive S (hl i List.mem_cons_self)
      (property_list_sum f l fun j hj => hl j (List.mem_cons_of_mem _ hj)) hE,
      ih fun j hj => hl j (List.mem_cons_of_mem _ hj), List.map_cons, List.foldr_cons]

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem main_construction_data_additive_combinatorics_sieve.linear_combination_eval_distributes_additive_combinatorics_sieve (P : Nat.Primes) {n : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0)
    (ha : ∀ i ∈ s, decreasing_truncated_sequence_prop n (a i)) {E : product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) :
    w.parallel_set P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E = span_of_finset_pairwise s fun i => c i • w.parallel_set P n (a i) E := by
  have h_sum_elim_eq : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  unfold main_construction_data_additive_combinatorics_sieve.parallel_set
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    rw [h_sum_elim_eq, sum_eval_commutes_with_foldr (w.sys P h7) hE _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)]
    show _ = (s.toList.map _).foldr (· ⊞₂ ·) 0
    rw [Core.map_commutes_with_list_foldr]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [Cone.cone_construction_smul (w.sys P h7) (ha i (Finset.mem_toList.1 hi)) (c i) hE, Core.nnonneg_smul]
  · simp only [dif_neg h7, entropy_decomposition_determinant.normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]
    exact (foldr_zero_eq_zero s.toList).symm

theorem main_construction_data_additive_combinatorics_sieve.sum_zero_mean {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (y : ι → w.A.M.F) (hy : ∀ i ∈ s, (y i).step_mean = 0) :
    (span_of_finset_pairwise s fun i => c i • y i).step_mean = 0 := by
  show ((s.toList.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).step_mean = 0
  have key : ∀ l : List ι, (∀ i ∈ l, (y i).step_mean = 0) → ((l.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).step_mean = 0 := by
    intro l
    induction l with
    | nil => intro _; exact zero_element_has_zero_norm
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hl i List.mem_cons_self,
        ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
      simp
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

end additive_combinatorics_sieve
