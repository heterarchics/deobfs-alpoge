import Proofs.witt_frobenius_approximation_2
import Proofs.weighted_module_finsupp
import Proofs.cell_indicator_properties

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework.algebraic_number_theory_minkowski normed_smul_metric_space
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2 entropy_decomposition_determinant.probabilistic_independence_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → product_finite_type → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem basis_insert_decomposition {β : σ} {T : Finset σ} (h : β ∉ T) : finset_sum_zf (insert β T) = Pi.single β 1 + finset_sum_zf T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [finset_sum_zf, e, h]
  · simp [finset_sum_zf, e]

private theorem coeff_insert_recursion (d : filtered_measure_data ζ κ j E) (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    filtered_measure ζ j E z (finset_sum_zf (insert β T)) 0 = (d.mapped_generator β (z β)).up ⊞₂ filtered_measure ζ j E z (finset_sum_zf T) 0 := by
  rw [← d.transform_single_left, ← d.transform_additive_witt_vector_measure, basis_insert_decomposition h, add_zero]

private theorem coeff_congruence_on_T (d : filtered_measure_data ζ κ j E) {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    filtered_measure ζ j E z (finset_sum_zf T) 0 = filtered_measure ζ j E z' (finset_sum_zf T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.holds_operator_norm_indicator_properties z fun _ => le_rfl).trans (d.holds_operator_norm_indicator_properties z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [coeff_insert_recursion d z hβ, coeff_insert_recursion d z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem witt_cyclotomic_support_separation (d : filtered_measure_data ζ κ j E) (β β' : σ) (h : β ≠ β') (w w') :
    (d.mapped_generator β w).good_matrix_predicate (d.mapped_generator β' w').up ∧ (d.mapped_generator β w).good_matrix_predicate (d.mapped_generator β' w').eval_composed_with_w_nonzero := d.distinct_coordinates_orthogonal h w w'

section Product
variable {d : filtered_measure_data ζ κ j E} {D : ℕ} {c : ℝ} (u : ∀ β, unitary_approximation_data (d.mapped_generator β) D c)

private def witt_cyclotomic_unit_construction (ξ : graded_ideal_witt_constructions.tree_truncation_data p σ (alg_closure_zmod_p_unitary_approximation_setup p)) : (weighted_family W.M)ˣ :=
  unit_of_over (witt_cyclotomic_support_separation d) (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem witt_frobenius_first_component (ξ : graded_ideal_witt_constructions.tree_truncation_data p σ (alg_closure_zmod_p_unitary_approximation_setup p)) :
    (witt_cyclotomic_unit_construction u ξ).1 = finprod_unitary_approximation_setup fun β => ((u β).U (ξ β)).1 := rfl

private theorem witt_frobenius_inverse_first_component (ξ : graded_ideal_witt_constructions.tree_truncation_data p σ (alg_closure_zmod_p_unitary_approximation_setup p)) :
    (witt_cyclotomic_unit_construction u ξ)⁻¹.1 = finprod_unitary_approximation_setup fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem witt_frobenius_at_zero_is_one : witt_cyclotomic_unit_construction u 0 = 1 :=
  Units.ext (by simp only [witt_frobenius_first_component, Pi.zero_apply, unitary_approximation_data.U_zero]; exact finprod_one_2)

private theorem product_lift_congruence {f : σ → WittVector p (alg_closure_zmod_p_unitary_approximation_setup p) → weighted_family W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → weighted_family W.M}
    (hf : ∀ β ξ, Over (d.mapped_generator β) (f β ξ)) (full_step_window_sub : ∀ β, filtration_data_structure_module_map_teichmuller (d.mapped_generator β 0) D (f β) (co β)) :
    d.is_isometric_embedding_convex_comb.digit_factorization_property D fun ξ => finprod_unitary_approximation_setup fun β => f β (ξ β) := fun k k' => by
  have cell := d.is_isometric_embedding_convex_comb.indicator_of_step_function_eq_product d.product_measure_property_witt_vector_measure.cell_step_eq d.product_measure_property_witt_vector_measure.cell_partition D
  have pr : ∀ (k : σ → ℤ) β, Over (d.mapped_generator β) ((d.mapped_generator β 0).probability_x p D (k β)) := fun _ _ => .over_of_apply 0 _
  obtain ⟨x, wt, val⟩ := list_prod_in_weighted_module (fun β => (full_step_window_sub β).witt_vector_product_weighted (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, finprod_mul (witt_cyclotomic_support_separation d) (pr k') fun β => hf β _,
      finprod_mul (witt_cyclotomic_support_separation d) (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem witt_frobenius_stabilizes_subgroup {S : W.M.Sub Unit} (h : ∀ β w, (d.mapped_generator β w).is_orthogonal_at_level S)
    (ξ : graded_ideal_witt_constructions.tree_truncation_data p σ (alg_closure_zmod_p_unitary_approximation_setup p)) : Stab (witt_cyclotomic_unit_construction u ξ).1 S :=
  stab_prod_of_list (fun β => (u β).stab_of_U _ (h β)) _

private theorem witt_frobenius_commutes_with_measurable (ξ : graded_ideal_witt_constructions.tree_truncation_data p σ (alg_closure_zmod_p_unitary_approximation_setup p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (witt_cyclotomic_unit_construction u ξ).1 (d.is_isometric_embedding_convex_comb.e (psi_beta ⁻¹' F)) :=
  d.is_isometric_embedding_convex_comb.stab_cell_commute_indicator (measurable_unitary_approximation_setup hF) (witt_frobenius_stabilizes_subgroup u (fun β w => d.cell_of_measurable_set_orthogonality β w hF) ξ)
    (witt_frobenius_stabilizes_subgroup u (fun β w => d.cell_of_measurable_set_orthogonality β w hF.compl) ξ)

private theorem witt_frobenius_preserves_cell (ξ : graded_ideal_witt_constructions.tree_truncation_data p σ (alg_closure_zmod_p_unitary_approximation_setup p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).map_algEndo (witt_cyclotomic_unit_construction u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.product_measure_property_witt_vector_measure.cell_characterization, ← d.transform_single_right 0]
  exact rank_antisymm_matroid_filtration_valuation_2 (witt_frobenius_stabilizes_subgroup u (fun β' w => d.transform_vanishes_when_s_zero β' w 0 rfl a) ξ) (unit_cardinality_invariance _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem witt_frobenius_approximate_additivity (ξ ε : graded_ideal_witt_constructions.tree_truncation_data p σ (alg_closure_zmod_p_unitary_approximation_setup p)) (β : σ) :
    good_shift_structure ((witt_cyclotomic_unit_construction u ε)⁻¹ * (witt_cyclotomic_unit_construction u ξ)⁻¹ * witt_cyclotomic_unit_construction u (ξ + ε)).1 (d.mapped_generator β 0).up (d.mapped_generator β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : graded_ideal_witt_constructions.tree_truncation_data p σ (alg_closure_zmod_p_unitary_approximation_setup p)) β, Over (d.mapped_generator β) ((u β).U (ξ β))⁻¹.1 :=
    fun ξ β => ((u β).over _).analytic_family_inv
  rw [Units.val_mul, Units.val_mul, witt_frobenius_inverse_first_component, witt_frobenius_inverse_first_component, witt_frobenius_first_component,
    finprod_mul (witt_cyclotomic_support_separation d) (inv ε) (inv ξ),
    finprod_mul (witt_cyclotomic_support_separation d) (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine bound_prod_of_list (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (unit_action_iff_pair.1 ((u β').conjugation_element_witt_ring_over_predicate_3 (ξ β') (ε β'))).1
  · have eval_with_bound := fun a w => (d.distinct_coordinates_orthogonal h w 0).1 a
    refine (good_shift_structure.zero_of_stab fun a => ?_).mono (by positivity)
    exact (((u β').stab_of_U_inv _ (eval_with_bound a)).mul ((u β').stab_of_U_inv _ (eval_with_bound a))).mul ((u β').stab_of_U _ (eval_with_bound a))

private theorem witt_single_coordinate_approximation {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : good_shift_structure ((u β).U (z' β)).1 (filtered_measure ζ j E z (finset_sum_zf T) 0) (filtered_measure ζ j E z' (finset_sum_zf T) 0) (c / (p : ℝ) ^ D) := by
  have epsilon_index : ∀ T : Finset σ, β ∉ T → good_shift_structure ((u β).U (z' β)).1 (filtered_measure ζ j E z (finset_sum_zf T) 0) (filtered_measure ζ j E z' (finset_sum_zf T) 0) 0 :=
    fun T hT => by
    rw [coeff_congruence_on_T d (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .zero_of_stab fun a => (u β).stab_of_U _ fun w => d.transform_vanishes_when_s_zero β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, coeff_insert_recursion d z (T.notMem_erase β), coeff_insert_recursion d z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (unit_action_iff_pair.1 ((u β).pt (z' β))).1.box (epsilon_index _ (T.notMem_erase β))
  · exact (epsilon_index T hβ).mono (by positivity)

private theorem measure_bound_list_coordinate_change (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    good_shift_structure (l.map fun β => ((u β).U (z β)).1).prod (filtered_measure ζ j E 0 (finset_sum_zf T) 0)
      (filtered_measure ζ j E (fun β => if β ∈ l then z β else 0) (finset_sum_zf T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using good_shift_structure.zero_of_stab fun a => Stab.one_2 ((filtered_measure ζ j E 0 (finset_sum_zf T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := witt_single_coordinate_approximation u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem witt_frobenius_global_approximation (z : σ → ℤ) (T : Finset σ) :
    good_shift_structure (witt_cyclotomic_unit_construction u (graded_ideal_witt_constructions.int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z)).1 (filtered_measure ζ j E 0 (finset_sum_zf T) 0)
      (filtered_measure ζ j E z (finset_sum_zf T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := measure_bound_list_coordinate_change u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all

end Product

theorem product_approximation_exists_main : product_approximation_exists := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have const : ((Fintype.card σ * c : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * ((c : ℝ) / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := witt_cyclotomic_unit_construction u
            zero := witt_frobenius_at_zero_is_one u
            poly := product_lift_congruence (fun β => (u β).over) fun β => (u β).adjusted_value
            digit_factorization := product_lift_congruence (fun β ξ => ((u β).over ξ).analytic_family_inv) fun β => (u β).filtration_data
            commute_u_x := fun ξ _ => witt_frobenius_commutes_with_measurable u ξ
            cell_map_alg_endo := witt_frobenius_preserves_cell u
            conjugation_element_witt_ring_over_predicate_3 := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ witt_frobenius_global_approximation u hc z T a }, fun ξ => witt_frobenius_first_component u ξ⟩
  rw [const]
  exact (congrArg _ (d.product_measure_property_witt_vector_measure.cell_step_eq β a)).trans_le
    ((witt_frobenius_approximate_additivity u hc ξ ε β a).trans_eq (d.product_measure_property_witt_vector_measure.cell_step_eq β _).symm)

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
