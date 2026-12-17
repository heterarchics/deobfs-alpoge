import Proofs.witt_frobenius_approximation_2
import Proofs.weighted_degree_submonoid
import Proofs.cell_measure_expectation

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework.algebraic_number_theory_minkowski normed_smul_metric_space
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4 entropy_decomposition_determinant.probabilistic_independence_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → saturation_set → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem basis_insert_decomposition {β : σ} {T : Finset σ} (h : β ∉ T) : Z_F_family (insert β T) = Pi.single β 1 + Z_F_family T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [Z_F_family, e, h]
  · simp [Z_F_family, e]

private theorem height_function_insert_step (d : quaternion_structure ζ κ j E) (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    construct_M_F ζ j E z (Z_F_family (insert β T)) 0 = (d.lw_from_8 β (z β)).up ⊞₂ construct_M_F ζ j E z (Z_F_family T) 0 := by
  rw [← d.left_single_evaluation, ← d.additivity_in_s_and_t, basis_insert_decomposition h, add_zero]

private theorem congruence_on_T (d : quaternion_structure ζ κ j E) {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    construct_M_F ζ j E z (Z_F_family T) 0 = construct_M_F ζ j E z' (Z_F_family T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.span_implies z fun _ => le_rfl).trans (d.span_implies z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [height_function_insert_step d z hβ, height_function_insert_step d z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem witt_cyclotomic_support_separation (d : quaternion_structure ζ κ j E) (β β' : σ) (h : β ≠ β') (w w') :
    (d.lw_from_8 β w).good_matrix_predicate (d.lw_from_8 β' w').up ∧ (d.lw_from_8 β w).good_matrix_predicate (d.lw_from_8 β' w').bounded_of_succ := d.distinct_coordinates_orthogonality h w w'

section Product
variable {d : quaternion_structure ζ κ j E} {D : ℕ} {c : ℝ} (u : ∀ β, approximate_lift_structure (d.lw_from_8 β) D c)

private def witt_cyclotomic_unit_construction (ξ : graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) : (weighted_family W.M)ˣ :=
  unit_of_over (witt_cyclotomic_support_separation d) (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem witt_frobenius_first_component (ξ : graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) :
    (witt_cyclotomic_unit_construction u ξ).1 = finprod_unitary_approximation_setup fun β => ((u β).U (ξ β)).1 := rfl

private theorem witt_frobenius_inverse_first_component (ξ : graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) :
    (witt_cyclotomic_unit_construction u ξ)⁻¹.1 = finprod_unitary_approximation_setup fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem witt_frobenius_at_zero_is_one : witt_cyclotomic_unit_construction u 0 = 1 :=
  Units.ext (by simp only [witt_frobenius_first_component, Pi.zero_apply, approximate_lift_structure.U_zero]; exact const_one_unitary_approximation_setup)

private theorem preserves_D_structure {f : σ → WittVector p (peirce_condition p) → weighted_family W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → weighted_family W.M}
    (hf : ∀ β ξ, Over (d.lw_from_8 β) (f β ξ)) (to_onnf_abbrev : ∀ β, growth_data_exponential_sum_lattice_energy (d.lw_from_8 β 0) D (f β) (co β)) :
    d.to_transfer_data.digit_factorization_property D fun ξ => finprod_unitary_approximation_setup fun β => f β (ξ β) := fun k k' => by
  have cell := d.to_transfer_data.expectation_of_linear_combination_via_cells d.d_is_finite_measure.cell_step_eq d.d_is_finite_measure.cell_partition D
  have pr : ∀ (k : σ → ℤ) β, Over (d.lw_from_8 β) ((d.lw_from_8 β 0).probability_x p D (k β)) := fun _ _ => .of_Over_pair 0 _
  obtain ⟨x, wt, val⟩ := list_product_weighted_submonoid (fun β => (to_onnf_abbrev β).witt_vector_scalar_membership (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, mul_unitary_approximation_setup (witt_cyclotomic_support_separation d) (pr k') fun β => hf β _,
      mul_unitary_approximation_setup (witt_cyclotomic_support_separation d) (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem witt_frobenius_stabilizes_subgroup {S : W.M.Sub Unit} (h : ∀ β w, (d.lw_from_8 β w).is_orthogonal_at_level S)
    (ξ : graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) : Stab (witt_cyclotomic_unit_construction u ξ).1 S :=
  stab_prod_of_stab_each (fun β => (u β).stab_of_witt_vector_component _ (h β)) _

private theorem witt_frobenius_commutes_with_measurable (ξ : graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (witt_cyclotomic_unit_construction u ξ).1 (d.to_transfer_data.e (abs_ev ⁻¹' F)) :=
  d.to_transfer_data.commute_expectation_cell_stab (measurable_real_valued_map hF) (witt_frobenius_stabilizes_subgroup u (fun β w => d.measurable_preimage_cell β w hF) ξ)
    (witt_frobenius_stabilizes_subgroup u (fun β w => d.measurable_preimage_cell β w hF.compl) ξ)

private theorem witt_frobenius_preserves_cell (ξ : graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).sub_map_by_endomorphism (witt_cyclotomic_unit_construction u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.d_is_finite_measure.cell_characterization, ← d.right_single_evaluation 0]
  exact rank_antisymm_matroid_filtration_valuation_3 (witt_frobenius_stabilizes_subgroup u (fun β' w => d.implies_block_move_decomposition β' w 0 rfl a) ξ) (unit_action_preserves_card _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem witt_frobenius_approximate_additivity (ξ ε : graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) (β : σ) :
    good_shift_structure ((witt_cyclotomic_unit_construction u ε)⁻¹ * (witt_cyclotomic_unit_construction u ξ)⁻¹ * witt_cyclotomic_unit_construction u (ξ + ε)).1 (d.lw_from_8 β 0).up (d.lw_from_8 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) β, Over (d.lw_from_8 β) ((u β).U (ξ β))⁻¹.1 :=
    fun ξ β => ((u β).over _).action_preserves_membership
  rw [Units.val_mul, Units.val_mul, witt_frobenius_inverse_first_component, witt_frobenius_inverse_first_component, witt_frobenius_first_component,
    mul_unitary_approximation_setup (witt_cyclotomic_support_separation d) (inv ε) (inv ξ),
    mul_unitary_approximation_setup (witt_cyclotomic_support_separation d) (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine bound_prod_of_bound_each (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (iff_conj_pair.1 ((u β').cocycle_property (ξ β') (ε β'))).1
  · have phi_from_scaled := fun a w => (d.distinct_coordinates_orthogonality h w 0).1 a
    refine (good_shift_structure.stab_self_zero fun a => ?_).mono (by positivity)
    exact (((u β').unit_inverse_in_set _ (phi_from_scaled a)).mul ((u β').unit_inverse_in_set _ (phi_from_scaled a))).mul ((u β').stab_of_witt_vector_component _ (phi_from_scaled a))

private theorem single_index_perturbation {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : good_shift_structure ((u β).U (z' β)).1 (construct_M_F ζ j E z (Z_F_family T) 0) (construct_M_F ζ j E z' (Z_F_family T) 0) (c / (p : ℝ) ^ D) := by
  have def_complement_element : ∀ T : Finset σ, β ∉ T → good_shift_structure ((u β).U (z' β)).1 (construct_M_F ζ j E z (Z_F_family T) 0) (construct_M_F ζ j E z' (Z_F_family T) 0) 0 :=
    fun T hT => by
    rw [congruence_on_T d (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .stab_self_zero fun a => (u β).stab_of_witt_vector_component _ fun w => d.implies_block_move_decomposition β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, height_function_insert_step d z (T.notMem_erase β), height_function_insert_step d z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (iff_conj_pair.1 ((u β).pt (z' β))).1.box (def_complement_element _ (T.notMem_erase β))
  · exact (def_complement_element T hβ).mono (by positivity)

private theorem prod_bound_over_nodup_list (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    good_shift_structure (l.map fun β => ((u β).U (z β)).1).prod (construct_M_F ζ j E 0 (Z_F_family T) 0)
      (construct_M_F ζ j E (fun β => if β ∈ l then z β else 0) (Z_F_family T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using good_shift_structure.stab_self_zero fun a => Stab.one_2 ((construct_M_F ζ j E 0 (Z_F_family T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := single_index_perturbation u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem witt_frobenius_global_approximation (z : σ → ℤ) (T : Finset σ) :
    good_shift_structure (witt_cyclotomic_unit_construction u (graded_ideal_witt_constructions.int_to_witt_vector p (peirce_condition p) z)).1 (construct_M_F ζ j E 0 (Z_F_family T) 0)
      (construct_M_F ζ j E z (Z_F_family T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := prod_bound_over_nodup_list u hc z T Finset.univ.nodup_toList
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
            poly := preserves_D_structure (fun β => (u β).over) fun β => (u β).adjusted_value
            digit_factorization := preserves_D_structure (fun β ξ => ((u β).over ξ).action_preserves_membership) fun β => (u β).filtration_data
            commute_u_x := fun ξ _ => witt_frobenius_commutes_with_measurable u ξ
            cell_map_alg_endo := witt_frobenius_preserves_cell u
            cocycle_property := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ witt_frobenius_global_approximation u hc z T a }, fun ξ => witt_frobenius_first_component u ξ⟩
  rw [const]
  exact (congrArg _ (d.d_is_finite_measure.cell_step_eq β a)).trans_le
    ((witt_frobenius_approximate_additivity u hc ξ ε β a).trans_eq (d.d_is_finite_measure.cell_step_eq β _).symm)

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
