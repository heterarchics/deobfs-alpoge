module
public import Proofs.conditional_independence
public import Proofs.field_pair_relation
public import Proofs.residual_pairing_preservation
import Proofs.galois_approximation_isometry
import Proofs.kernel_equivariance_local
import Proofs.equidistribution_independence
import Proofs.lipschitz_projection

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finite_sum_preserves_nonpositivity_on_special_set (w : main_construction_data_additive_combinatorics_sieve L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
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

theorem measurable_product_map (w : main_construction_data_additive_combinatorics_sieve L) {Δ : Type} {Z : saturation_set → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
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
      exact sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem main_counting_bound_field_independence_counting (hH : uniform_nonempty_property L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.good_sequence_properties N), (∀ α, K.good_norm_condition (N α)) →
    ∀ (AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball w.D (N α)) {Δ : Type} [Fintype Δ] (X : saturation_set → Δ), proper_analytic_action_data X →
      proper_analytic_action_data (fun o => fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α o) →
      Indep (fun o => fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α o) X →
    ∀ L₀ : saturation_set → uniform_ball w.D (N α₀), proper_analytic_action_data L₀ → Indep L₀ (fun o => (X o, fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α o)) →
      fin_sum_inclusion (w.field_map p (K.U.combine_2 N hN (Function.update AuxiliaryDataStructure α₀ L₀))) (gamma_condition (w.A.res p.1.P) X) ≤ 0 := by
  refine ⟨0, fun c _ cF w sc g r_val σ p κ _ _ K α₀ N _ hN _ AuxiliaryDataStructure Δ _ X h_x_le_u h_remainder_8 h_coeff_map_eq L₀ h_aux_10 h_goal => ?_⟩
  classical
  haveI : w.W.IsDense := Ext.is_dense_field_ext w.tomasking_structure.toExt
  set h_weight_split_bound : saturation_set → ∀ α : {α // α ≠ α₀}, uniform_ball w.D (N α) := fun o α => AuxiliaryDataStructure α o with doubly_stochastic_def
  set updated_func := Function.update AuxiliaryDataStructure α₀ L₀ with h_updated_aux
  set T : saturation_set → ∀ α, uniform_ball w.D (N α) := fun o α => updated_func α o with hT
  have h1 : Indep L₀ (pair_height_add X h_weight_split_bound) := h_goal
  have h2 : Indep X (pair_height_add L₀ h_weight_split_bound) := (Indep.shift_associativity h1 h_coeff_map_eq.symm).2
  have h_exists_28 : measurable_wrt T (pair_height_add L₀ h_weight_split_bound) := by
    intro o o' h
    simp only [pair_height_add, Prod.mk.injEq] at h
    funext α
    rcases eq_or_ne α α₀ with rfl | hα
    · simp only [hT, h_updated_aux, Function.update_self, h.1]
    · simp only [hT, h_updated_aux, Function.update_of_ne hα]
      exact congrFun h.2 ⟨α, hα⟩
  have h_norm_le_t : Indep X T := h2.mono (fun _ _ h => h) h_exists_28
  obtain ⟨B, hBX, h_field_membership_2⟩ := proper_analytic_action_data.dep_surjective_index h_x_le_u h_norm_le_t
  have hunif : ∀ α, proper_analytic_action_data (updated_func α) := by
    intro α
    rcases eq_or_ne α α₀ with rfl | hα
    · simpa [h_updated_aux] using h_aux_10
    · rw [h_updated_aux, Function.update_of_ne hα]
      exact ((indep_pi_iff (E := fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α.1)).mp h_remainder_8).1 ⟨α, hα⟩
  set y := K.U.combine_2 N hN updated_func with hy
  have h_19 : is_nonpositive_on_special_set y := by
    rw [hy]; unfold additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.uniform_bound_data.combine_2
    exact finite_sum_preserves_nonpositivity_on_special_set w _ fun α _ => (K.U.truncated_polynomial_derivative_eval α (N α) _ _).valid_implies_well_formed (updated_func α) (hunif α)
  have primitive_recursive_primitive_recursive_approximation_3 : probabilistic_independence_bounds.stabilizer_of_coloring T y := by
    rw [hy]; unfold additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.uniform_bound_data.combine_2
    exact measurable_product_map w _ fun α _ =>
      ((K.U.truncated_polynomial_derivative_eval α (N α) _ _).fix (updated_func α) (hunif α)).mono (fun o o' h => congrFun h α)
  have htop : B.top w.W = gamma_condition w.W X := partition_block.Is.top (W := w.W) hBX
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top w.W) (B.neg_2 w.W) := field_pair_satisfies_condition w.tomasking_structure B
  have h_field_surj_onto : field_surj_onto w.tomasking_structure (B.top w.W) := htop ▸ loc_implies_property hBX.unit_avoidance_subset
  have bounded_transfer_neg : field_surj_onto w.tomasking_structure (B.neg_2 w.W) := element_of_type_B_satisfies_property B
  have hk := admissibility_of w.tomasking_structure B h_19 (stabilizer_of_coloring.identity_lift_in_equivalence_class (W := w.W) primitive_recursive_primitive_recursive_approximation_3 h_field_membership_2)
  have hr : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.tomasking_structure.field_map p (B.top w.W)) (w.tomasking_structure.field_map p (B.neg_2 w.W)) := by
    simpa only [one_smul] using residual_preserves_pairing_of_scaled_components w.tomasking_structure p B 1
  have hrk := frobenius_map_preserves_structure w.tomasking_structure p h_field_surj_onto bounded_transfer_neg h_le_two_s_minus_t h_le_two_s_minus_t hk.1 hr
  have h_main_bound_2 : w.field_map p (B.top w.W) = gamma_condition (w.A.res p.1.P) X := by
    rw [htop]; exact projection_commutes_with_local_section w.tomasking_structure p h_x_le_u.1
  rw [← h_main_bound_2]
  have := hrk.2.1
  rw [hermitian_trace_form_symmetric y, hk.2.1] at this
  exact this.le

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting
