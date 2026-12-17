module
public import Proofs.conditional_independence_swap
public import Proofs.field_pair_relation_properties
public import Proofs.residual_pairing_preservation
import Proofs.isometry_predicate_property
import Proofs.kernel_equivariance_local
import Proofs.equidistribution_independence
import Proofs.conditional_expectation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem independent_sum_preserves_condition (w : main_construction_data_additive_combinatorics_sieve L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, is_nonpositive_on_special_set (u i)) : is_nonpositive_on_special_set (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List σ, (∀ i ∈ l, is_nonpositive_on_special_set (u i)) → is_nonpositive_on_special_set ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.is_dense_field_ext
      exact entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.zero_is_in_cone
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.norm_add_nonneg_smul w.tomasking_structure.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem measurable_product_map (w : main_construction_data_additive_combinatorics_sieve L) {Δ : Type} {Z : product_finite_type → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, probabilistic_independence_bounds.stabilizer_of_coloring Z (u i)) : probabilistic_independence_bounds.stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List σ, (∀ i ∈ l, probabilistic_independence_bounds.stabilizer_of_coloring Z (u i)) →
      probabilistic_independence_bounds.stabilizer_of_coloring Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact smul_zero_eq_zero_indexed_family_kernel_3 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact sieve_projection_bounds.indep_add_mem (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem main_counting_bound_field_independence_counting (hH : uniform_nonempty_property L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.is_admissible_packing N), (∀ α, K.good_norm_condition (N α)) →
    ∀ (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q w.D (N α)) {Δ : Type} [Fintype Δ] (X : product_finite_type → Δ), uniform_random_variable X →
      uniform_random_variable (fun o => fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α o) →
      Indep (fun o => fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α o) X →
    ∀ L₀ : product_finite_type → vec_mod_q w.D (N α₀), uniform_random_variable L₀ → Indep L₀ (fun o => (X o, fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α o)) →
      inner_product_form (w.field_map p (K.U.combine_x N hN (Function.update AuxiliaryDataStructure α₀ L₀))) (kernel_quotient_path_construction (w.A.res p.1.P) X) ≤ 0 := by
  refine ⟨0, fun c _ cF w sc g r_val σ p κ _ _ K α₀ N _ hN _ AuxiliaryDataStructure Δ _ X h_x_le_u h_remainder_5 h_coeff_map_eq L₀ h_aux_12 h_goal_2 => ?_⟩
  classical
  haveI : w.W.IsDense := Ext.is_dense_field_ext w.tomasking_structure.toExt
  set h_weight_split_bound : product_finite_type → ∀ α : {α // α ≠ α₀}, vec_mod_q w.D (N α) := fun o α => AuxiliaryDataStructure α o with doubly_stochastic_def
  set updated_func := Function.update AuxiliaryDataStructure α₀ L₀ with h_updated_aux
  set T : product_finite_type → ∀ α, vec_mod_q w.D (N α) := fun o α => updated_func α o with hT
  have h1 : Indep L₀ (shifted_pair X h_weight_split_bound) := h_goal_2
  have h2 : Indep X (shifted_pair L₀ h_weight_split_bound) := (Indep.associativity_x h1 h_coeff_map_eq.symm).2
  have h_exists_21 : measurable_wrt T (shifted_pair L₀ h_weight_split_bound) := by
    intro o o' h
    simp only [shifted_pair, Prod.mk.injEq] at h
    funext α
    rcases eq_or_ne α α₀ with rfl | hα
    · simp only [hT, h_updated_aux, Function.update_self, h.1]
    · simp only [hT, h_updated_aux, Function.update_of_ne hα]
      exact congrFun h.2 ⟨α, hα⟩
  have h_norm_le_t : Indep X T := h2.mono (fun _ _ h => h) h_exists_21
  obtain ⟨B, hBX, h_field_membership_2⟩ := uniform_random_variable.indep_implies_exists_basis h_x_le_u h_norm_le_t
  have hunif : ∀ α, uniform_random_variable (updated_func α) := by
    intro α
    rcases eq_or_ne α α₀ with rfl | hα
    · simpa [h_updated_aux] using h_aux_12
    · rw [h_updated_aux, Function.update_of_ne hα]
      exact ((indep_pi_iff (E := fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α.1)).mp h_remainder_5).1 ⟨α, hα⟩
  set y := K.U.combine_x N hN updated_func with hy
  have h_13 : is_nonpositive_on_special_set y := by
    rw [hy]; unfold additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.uniform_bound_data.combine_x
    exact independent_sum_preserves_condition w _ fun α _ => (K.U.truncated_polynomial_derivative_eval α (N α) _ _).apply_satisfies (updated_func α) (hunif α)
  have primitive_recursive_primitive_recursive_approximation_3 : probabilistic_independence_bounds.stabilizer_of_coloring T y := by
    rw [hy]; unfold additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.uniform_bound_data.combine_x
    exact measurable_product_map w _ fun α _ =>
      ((K.U.truncated_polynomial_derivative_eval α (N α) _ _).fix (updated_func α) (hunif α)).mono (fun o o' h => congrFun h α)
  have htop : B.top w.W = kernel_quotient_path_construction w.W X := partition_block.Is.top (W := w.W) hBX
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top w.W) (B.tag_negate w.W) := field_pair_satisfies_condition w.tomasking_structure B
  have h_field_surj_onto : field_surj_onto w.tomasking_structure (B.top w.W) := htop ▸ to_is_integral hBX.depends_on
  have bounded_transfer_neg : field_surj_onto w.tomasking_structure (B.tag_negate w.W) := element_of_type_B_satisfies_property B
  have hk := admissibility_of w.tomasking_structure B h_13 (stabilizer_of_coloring.sqrt_2 (W := w.W) primitive_recursive_primitive_recursive_approximation_3 h_field_membership_2)
  have hr : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.tomasking_structure.field_map p (B.top w.W)) (w.tomasking_structure.field_map p (B.tag_negate w.W)) := by
    simpa only [one_smul] using scaled_top_bottom_pairing w.tomasking_structure p B 1
  have hrk := map_preserves_kernel_and_addition w.tomasking_structure p h_field_surj_onto bounded_transfer_neg h_le_two_s_minus_t h_le_two_s_minus_t hk.1 hr
  have h_main_bound_3 : w.field_map p (B.top w.W) = kernel_quotient_path_construction (w.A.res p.1.P) X := by
    rw [htop]; exact projection_commutes_with_local_section w.tomasking_structure p h_x_le_u.1
  rw [← h_main_bound_3]
  have := hrk.2.1
  rw [inner_symm_normed_cone_structure y, hk.2.1] at this
  exact this.le

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting
