module

public import Proofs.zeta_tower_measure_lift
public import Proofs.cell_measure_stabilizer
public import Proofs.bounded_lipschitz_lift
import Proofs.weighted_module_finsupp
import Proofs.cell_indicator_properties

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → product_finite_type → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem basis_insert_decomposition {β : σ} {T : Finset σ} (h : β ∉ T) : finset_sum_zf (insert β T) = Pi.single β 1 + finset_sum_zf T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [finset_sum_zf, e, h]
  · simp [finset_sum_zf, e]

namespace filtered_measure_data
variable (d : filtered_measure_data ζ κ j E)

private theorem coeff_insert_recursion (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    filtered_measure ζ j E z (finset_sum_zf (insert β T)) 0 = (d.mapped_generator β (z β)).up ⊞₂ filtered_measure ζ j E z (finset_sum_zf T) 0 := by
  rw [← d.transform_single_left, ← d.transform_additive_witt_vector_measure, basis_insert_decomposition h, add_zero]

include d in
private theorem coeff_congruence_on_T {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    filtered_measure ζ j E z (finset_sum_zf T) 0 = filtered_measure ζ j E z' (finset_sum_zf T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.path_independent_of_z z fun _ => le_rfl).trans (d.path_independent_of_z z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [d.coeff_insert_recursion z hβ, d.coeff_insert_recursion z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem unit_mul_preserves_order (β β' : σ) (h : β ≠ β') (w w') :
    (d.mapped_generator β w).is_orthogonal_all_levels (d.mapped_generator β' w').up ∧ (d.mapped_generator β w).is_orthogonal_all_levels (d.mapped_generator β' w').make_residue_ball_data := d.distinct_coordinates_orthogonal h w w'

variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, unitary_approximation_data (d.mapped_generator β) D c)

private def unit_from_witt_vector (ξ : module_map_teichmuller.graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p σ (alg_closure_zmod_p_unitary_approximation_setup p)) : (weighted_family W.M)ˣ :=
  unit_of_over d.unit_mul_preserves_order (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem unit_from_witt_vector_fst (ξ : module_map_teichmuller.graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p σ (alg_closure_zmod_p_unitary_approximation_setup p)) : (unit_from_witt_vector u ξ).1 = finprod_unitary_approximation_setup fun β => ((u β).U (ξ β)).1 := rfl
private theorem unit_from_witt_vector_inv_fst (ξ : module_map_teichmuller.graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p σ (alg_closure_zmod_p_unitary_approximation_setup p)) : (unit_from_witt_vector u ξ)⁻¹.1 = finprod_unitary_approximation_setup fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem unit_from_witt_vector_zero : unit_from_witt_vector u 0 = 1 := Units.ext (by simp only [unit_from_witt_vector_fst, Pi.zero_apply, unitary_approximation_data.U_zero]; exact finprod_one_2)

private theorem product_lift_congruence {f : σ → WittVector p (alg_closure_zmod_p_unitary_approximation_setup p) → weighted_family W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → weighted_family W.M}
    (hf : ∀ β ξ, Over (d.mapped_generator β) (f β ξ)) (full_step_window_sub : ∀ β, filtration_data_structure_module_map_teichmuller (d.mapped_generator β 0) D (f β) (co β)) :
    d.is_isometric_embedding_convex_comb.digit_factorization_property D fun ξ => finprod_unitary_approximation_setup fun β => f β (ξ β) := fun k k' => by
  have cell := d.is_isometric_embedding_convex_comb.indicator_of_step_function_eq_product d.product_measure_property_witt_vector_measure.cell_step_eq d.product_measure_property_witt_vector_measure.cell_partition D
  have pr : ∀ (k : σ → ℤ) β, Over (d.mapped_generator β) ((d.mapped_generator β 0).probability_x p D (k β)) := fun _ _ => .over_of_apply 0 _
  obtain ⟨x, wt, val⟩ := list_prod_in_weighted_module (fun β => (full_step_window_sub β).witt_vector_product_weighted (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, finprod_mul d.unit_mul_preserves_order (pr k') fun β => hf β _,
      finprod_mul d.unit_mul_preserves_order (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem unit_stabilizes_submodule {S : W.M.Sub Unit} (h : ∀ β w, (d.mapped_generator β w).is_orthogonal_at_level S) (ξ : module_map_teichmuller.graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p σ (alg_closure_zmod_p_unitary_approximation_setup p)) :
    Stab (unit_from_witt_vector u ξ).1 S := stab_prod_of_list (fun β => (u β).stab_of_U _ (h β)) _

private theorem unit_commutes_with_measurable_set (ξ : module_map_teichmuller.graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p σ (alg_closure_zmod_p_unitary_approximation_setup p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (unit_from_witt_vector u ξ).1 (d.is_isometric_embedding_convex_comb.e (psi_beta ⁻¹' F)) :=
  d.is_isometric_embedding_convex_comb.stab_cell_commute_indicator (measurable_unitary_approximation_setup hF) (unit_stabilizes_submodule u (fun β w => d.cell_of_measurable_set_orthogonality β w hF) ξ)
    (unit_stabilizes_submodule u (fun β w => d.cell_of_measurable_set_orthogonality β w hF.compl) ξ)

private theorem cell_measure_invariance_under_map (ξ : module_map_teichmuller.graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p σ (alg_closure_zmod_p_unitary_approximation_setup p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).map_algEndo (unit_from_witt_vector u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.product_measure_property_witt_vector_measure.cell_characterization, ← d.transform_single_right 0]
  exact rank_antisymm_matroid_filtration_valuation_2 (unit_stabilizes_submodule u (fun β' w => d.transform_vanishes_when_s_zero β' w 0 rfl a) ξ) (unit_cardinality_invariance _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem measure_bound_composition_inverse (ξ ε : module_map_teichmuller.graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p σ (alg_closure_zmod_p_unitary_approximation_setup p)) (β : σ) :
    good_shift_structure ((unit_from_witt_vector u ε)⁻¹ * (unit_from_witt_vector u ξ)⁻¹ * unit_from_witt_vector u (ξ + ε)).1 (d.mapped_generator β 0).up (d.mapped_generator β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : module_map_teichmuller.graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p σ (alg_closure_zmod_p_unitary_approximation_setup p)) β, Over (d.mapped_generator β) ((u β).U (ξ β))⁻¹.1 := fun ξ β => ((u β).over _).mem_inv_x
  rw [Units.val_mul, Units.val_mul, unit_from_witt_vector_inv_fst, unit_from_witt_vector_inv_fst, unit_from_witt_vector_fst, finprod_mul d.unit_mul_preserves_order (inv ε) (inv ξ),
    finprod_mul d.unit_mul_preserves_order (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine bound_prod_of_list (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (unit_action_iff_pair.1 ((u β').conjugation_element_witt_ring_over_predicate_3 (ξ β') (ε β'))).1
  · have eval_with_bound := fun a w => (d.distinct_coordinates_orthogonal h w 0).1 a
    refine (good_shift_structure.zero_of_stab fun a => ?_).mono (by positivity)
    exact (((u β').stab_of_U_inv _ (eval_with_bound a)).mul ((u β').stab_of_U_inv _ (eval_with_bound a))).mul ((u β').stab_of_U _ (eval_with_bound a))

private theorem measure_bound_single_coordinate_change {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : good_shift_structure ((u β).U (z' β)).1 (filtered_measure ζ j E z (finset_sum_zf T) 0) (filtered_measure ζ j E z' (finset_sum_zf T) 0) (c / (p : ℝ) ^ D) := by
  have lower_step_map : ∀ T : Finset σ, β ∉ T → good_shift_structure ((u β).U (z' β)).1 (filtered_measure ζ j E z (finset_sum_zf T) 0) (filtered_measure ζ j E z' (finset_sum_zf T) 0) 0 :=
    fun T hT => by
    rw [d.coeff_congruence_on_T (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .zero_of_stab fun a => (u β).stab_of_U _ fun w => d.transform_vanishes_when_s_zero β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, d.coeff_insert_recursion z (T.notMem_erase β), d.coeff_insert_recursion z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (unit_action_iff_pair.1 ((u β).pt (z' β))).1.box (lower_step_map _ (T.notMem_erase β))
  · exact (lower_step_map T hβ).mono (by positivity)

private theorem measure_bound_list_coordinate_change (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    good_shift_structure (l.map fun β => ((u β).U (z β)).1).prod (filtered_measure ζ j E 0 (finset_sum_zf T) 0)
      (filtered_measure ζ j E (fun β => if β ∈ l then z β else 0) (finset_sum_zf T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using good_shift_structure.zero_of_stab fun a => Stab.one_2 ((filtered_measure ζ j E 0 (finset_sum_zf T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := measure_bound_single_coordinate_change u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem measure_bound_full_vector_change (z : σ → ℤ) (T : Finset σ) : good_shift_structure (unit_from_witt_vector u (module_map_teichmuller.graded_ideal_witt_constructions.int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z)).1 (filtered_measure ζ j E 0 (finset_sum_zf T) 0)
    (filtered_measure ζ j E z (finset_sum_zf T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := measure_bound_list_coordinate_change u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all
end filtered_measure_data

theorem filtered_measure_data.existence_nonempty_structure_for_large_D (d : filtered_measure_data ζ κ j E) (hp : p ≠ 2) : ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (transfer_cocycle_data d.is_isometric_embedding_convex_comb D c) := by
  choose c hc using fun β => eventually_bounded_lipschitz hp (d.b.X β) (d.b.log_cubed_bound β)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨Fintype.card σ * ⌈C⌉₊, (eventually_all.2 hc).mono fun D hD => ?_⟩
  let u : ∀ β, unitary_approximation_data (d.mapped_generator β) D ⌈C⌉₊ := fun β => (hD β).some.mono ((hC ⟨β, rfl⟩).trans (Nat.le_ceil C))
  have const : ((Fintype.card σ * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * (⌈C⌉₊ / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := unit_from_witt_vector u
            zero := unit_from_witt_vector_zero u
            poly := product_lift_congruence (fun β => (u β).over) fun β => (u β).submodule_pi_construction
            digit_factorization := product_lift_congruence (fun β ξ => ((u β).over ξ).mem_inv_x) fun β => (u β).filtration_data
            commute_u_x := fun ξ _ => unit_commutes_with_measurable_set u ξ
            cell_map_alg_endo := cell_measure_invariance_under_map u
            conjugation_element_witt_ring_over_predicate_3 := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ measure_bound_full_vector_change u (Nat.cast_nonneg _) z T a }⟩
  rw [const]
  exact (congrArg _ (d.product_measure_property_witt_vector_measure.cell_step_eq β a)).trans_le
    ((measure_bound_composition_inverse u (Nat.cast_nonneg _) ξ ε β a).trans_eq (d.product_measure_property_witt_vector_measure.cell_step_eq β _).symm)

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
