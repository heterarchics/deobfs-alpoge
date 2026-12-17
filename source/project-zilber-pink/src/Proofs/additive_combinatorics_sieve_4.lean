module
public import Proofs.sieve_parameter_context
public import Proofs.cone_mollifier_construction
public import Proofs.joint_measure_shifts
public import Proofs.step_function_integration_2
public import Proofs.norm_scalar_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem decreasing_truncated_sequence_prop.add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) : decreasing_truncated_sequence_prop n (a + b) := by
  unfold decreasing_truncated_sequence_prop at *
  obtain ⟨admissible_from_relation, ⟨data_structure_bundle, h_sq_eq⟩, twisted_section, complex_norm_bound⟩ := ha
  obtain ⟨graded_alg_hom_iterated, ⟨q_expansion_image_ball, h_extra_bound_2⟩, ad_orthogonality, map_to_V⟩ := hb
  refine ⟨fun m => (admissible_from_relation m).add (graded_alg_hom_iterated m), ⟨data_structure_bundle + q_expansion_image_ball, fun m μ => add_le_add (h_sq_eq m μ) (h_extra_bound_2 m μ)⟩,
    fun m μ => add_le_add (twisted_section m μ) (ad_orthogonality m μ), fun m hm => ?_⟩
  show a m + b m = 0
  rw [complex_norm_bound m hm, map_to_V m hm, add_zero]

theorem decreasing_truncated_sequence_prop.smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  unfold decreasing_truncated_sequence_prop at *
  obtain ⟨admissible_from_relation, ⟨data_structure_bundle, h_sq_eq⟩, twisted_section, complex_norm_bound⟩ := ha
  refine ⟨fun m => (admissible_from_relation m).const_smul t, ⟨t * data_structure_bundle, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show t * a m μ ≤ t * data_structure_bundle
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
    (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ} {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) {ι : Type}
    (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, decreasing_truncated_sequence_prop n (f i)) :
    mollifier_function_construction S n (l.map f).sum E = (l.map fun i => mollifier_function_construction S n (f i) E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact Cone.cone_at_zero_is_zero S hE
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, Cone.P_additive_on_kernel S (hl i List.mem_cons_self)
      (property_list_sum f l fun j hj => hl j (List.mem_cons_of_mem _ hj)) hE,
      ih fun j hj => hl j (List.mem_cons_of_mem _ hj), List.map_cons, List.foldr_cons]

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem main_construction_data_additive_combinatorics_sieve.conic_representation (P : Nat.Primes) {n : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0)
    (ha : ∀ i ∈ s, decreasing_truncated_sequence_prop n (a i)) {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) :
    w.span_membership_set P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E = span_of_finset_pairwise s fun i => c i • w.span_membership_set P n (a i) E := by
  have h_sum_elim_eq : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  unfold main_construction_data_additive_combinatorics_sieve.span_membership_set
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

theorem main_construction_data_additive_combinatorics_sieve.sum_component_equals_sum {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (y : ι → w.A.M.F) (hy : ∀ i ∈ s, (y i).step_mean = 0) :
    (span_of_finset_pairwise s fun i => c i • y i).step_mean = 0 := by
  show ((s.toList.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).step_mean = 0
  have key : ∀ l : List ι, (∀ i ∈ l, (y i).step_mean = 0) → ((l.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).step_mean = 0 := by
    intro l
    induction l with
    | nil => intro _; exact zero_element_has_zero_norm
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hl i List.mem_cons_self,
        ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
      simp
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

end additive_combinatorics_sieve
