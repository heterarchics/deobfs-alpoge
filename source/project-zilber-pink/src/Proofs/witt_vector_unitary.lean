module

public import Proofs.cell_measure_l2_representative
public import Proofs.adelic_measure_cells
public import Proofs.nonempty_lift_local_data
import Proofs.weighted_degree_submonoid
import Proofs.cell_measure_expectation

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → saturation_set → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem basis_insert_decomposition {β : σ} {T : Finset σ} (h : β ∉ T) :
    Z_F_family (insert β T) = Pi.single β 1 + Z_F_family T := by
  funext x
  by_cases e : x = β <;> simp [Z_F_family, e, h]
namespace quaternion_structure
variable (d : quaternion_structure ζ κ j E)

private theorem height_function_insert_step (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    construct_M_F ζ j E z (Z_F_family (insert β T)) 0 = (d.lw_from_8 β (z β)).up ⊞₂ construct_M_F ζ j E z (Z_F_family T) 0 := by
  rw [basis_insert_decomposition h, ← d.left_single_evaluation z β, ← d.additivity_in_s_and_t, add_zero]
include d in
private theorem congruence_on_T {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    construct_M_F ζ j E z (Z_F_family T) 0 = construct_M_F ζ j E z' (Z_F_family T) 0 := by
  induction T using Finset.induction_on with
  | empty =>
    rw [d.span_implies z, d.span_implies z'] <;> intro <;> simp [Z_F_family]
  | @insert β T hβ ih =>
    rw [d.height_function_insert_step z hβ, d.height_function_insert_step z' hβ, h β (Finset.mem_insert_self β T),
      ih fun γ hγ => h γ (Finset.mem_insert_of_mem hγ)]
private theorem valuation_comap_le (β β' : σ) (h : β ≠ β') (w w') :
    (d.lw_from_8 β w).good_matrix_predicate (d.lw_from_8 β' w').up ∧ (d.lw_from_8 β w).good_matrix_predicate (d.lw_from_8 β' w').bounded_of_succ :=
  d.distinct_coordinates_orthogonality h w w'
variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, approximate_lift_structure (d.lw_from_8 β) D c)

private def unit_from_witt_vector (ξ : module_map_teichmuller.graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) : (weighted_family W.M)ˣ :=
  unit_of_over d.valuation_comap_le (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem componentwise_first (ξ : module_map_teichmuller.graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) :
    (unit_from_witt_vector u ξ).1 = finprod_unitary_approximation_setup fun β => ((u β).U (ξ β)).1 := rfl
private theorem inverse_componentwise (ξ : module_map_teichmuller.graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) :
    (unit_from_witt_vector u ξ)⁻¹.1 = finprod_unitary_approximation_setup fun β => ((u β).U (ξ β))⁻¹.1 := rfl
private theorem zero_is_identity_witt_vector_measure : unit_from_witt_vector u 0 = 1 :=
  Units.ext (by simp [componentwise_first, approximate_lift_structure.U_zero, const_one_unitary_approximation_setup])
private theorem preserves_D_structure {f : σ → WittVector p (peirce_condition p) → weighted_family W.M}
    {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → weighted_family W.M}
    (hf : ∀ β ξ, Over (d.lw_from_8 β) (f β ξ)) (to_onnf_abbrev : ∀ β, growth_data_exponential_sum_lattice_energy (d.lw_from_8 β 0) D (f β) (co β)) :
    d.to_transfer_data.digit_factorization_property D fun ξ => finprod_unitary_approximation_setup fun β => f β (ξ β) := by
  intro k k'
  obtain ⟨co, hw, hF⟩ := list_product_weighted_submonoid
    (fun β => (to_onnf_abbrev β).witt_vector_scalar_membership (k' β) (k β)) Finset.univ.toList
  refine ⟨co, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [hw I hI β, Finset.sum_map_toList]
    simp [Finset.univ_sum_single]
  have matrix_compatibility_under_map : ∀ β (i : ℤ), Over (d.lw_from_8 β) ((d.lw_from_8 β 0).probability_x p D i) := fun _ _ => Over.of_Over_pair 0 _
  have el := d.to_transfer_data.expectation_of_linear_combination_via_cells d.d_is_finite_measure.cell_step_eq d.d_is_finite_measure.cell_partition D
  rw [el, el,
    mul_unitary_approximation_setup d.valuation_comap_le (fun β => matrix_compatibility_under_map β (k' β)) (fun β => hf β (ξ β)),
    mul_unitary_approximation_setup d.valuation_comap_le (fun β => (matrix_compatibility_under_map β (k' β)).mul (hf β (ξ β))) (fun β => matrix_compatibility_under_map β (k β))]
  exact hF ξ
private theorem stabilizes_subgroup {S : W.M.Sub Unit} (h : ∀ β w, (d.lw_from_8 β w).is_orthogonal_at_level S)
    (ξ : module_map_teichmuller.graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) : Stab (unit_from_witt_vector u ξ).1 S :=
  stab_prod_of_stab_each (fun β => (u β).stab_of_witt_vector_component (ξ β) (h β)) _
private theorem commutes_measurable_preimage (ξ : module_map_teichmuller.graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) {F : Set (σ → ℝ)}
    (hF : MeasurableSet F) : Commute (unit_from_witt_vector u ξ).1 (d.to_transfer_data.e (abs_ev ⁻¹' F)) :=
  d.to_transfer_data.commute_expectation_cell_stab (measurable_real_valued_map hF) (stabilizes_subgroup u (fun β w => d.measurable_preimage_cell β w hF) ξ)
    (stabilizes_subgroup u (fun β w => d.measurable_preimage_cell β w hF.compl) ξ)
private theorem preserves_coordinate_cell (ξ : module_map_teichmuller.graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).sub_map_by_endomorphism (unit_from_witt_vector u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  have k : ∀ β' w, (d.lw_from_8 β' w).good_matrix_predicate (d.lex_surjective β).up := fun β' w =>
    d.right_single_evaluation 0 β ▸ d.implies_block_move_decomposition β' w 0 (s := 0) rfl
  rw [d.d_is_finite_measure.cell_characterization]
  exact congrArg (·.step a) (unit_action_trivial_on_full_stabilizer (u := unit_from_witt_vector u ξ) (x := (d.lex_surjective β).up) fun a' =>
    stabilizes_subgroup u (fun β' w => k β' w a') ξ)
variable (hc : 0 ≤ c)
include hc

private theorem cocycle_estimate (ξ ε : module_map_teichmuller.graded_ideal_witt_constructions.triplet_structure p σ (peirce_condition p)) (β : σ) :
    good_shift_structure ((unit_from_witt_vector u ε)⁻¹ * (unit_from_witt_vector u ξ)⁻¹ * unit_from_witt_vector u (ξ + ε)).1 (d.lw_from_8 β 0).up (d.lw_from_8 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have matrix_compatibility_under_map := fun β ξ => (u β).over ξ
  rw [Units.val_mul, Units.val_mul, inverse_componentwise, inverse_componentwise, componentwise_first,
    mul_unitary_approximation_setup d.valuation_comap_le (fun β => (matrix_compatibility_under_map β _).action_preserves_membership) (fun β => (matrix_compatibility_under_map β _).action_preserves_membership),
    mul_unitary_approximation_setup d.valuation_comap_le (fun β => ((matrix_compatibility_under_map β _).action_preserves_membership).mul (matrix_compatibility_under_map β _).action_preserves_membership) (fun β => matrix_compatibility_under_map β _)]
  refine (bound_prod_of_bound_each (c := c / (p : ℝ) ^ D) (fun β' => ?_) Finset.univ.toList).mono (by simp)
  by_cases hb : β' = β
  · subst hb
    exact (iff_conj_pair.1 ((u β').cocycle_property (ξ β') (ε β'))).1
  refine (good_shift_structure.stab_self_zero fun a => ?_).mono (div_nonneg hc (by positivity))
  have s := ((u β').lift_matrix_invariance _ fun z => (d.valuation_comap_le β' β hb z 0).1 a).1
  exact ((s _).2.mul (s _).2).mul (s _).1
private theorem single_index_perturbation {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0)
    (off : ∀ β', β' ≠ β → z' β' = z β') (T : Finset σ) :
    good_shift_structure ((u β).U (z' β)).1 (construct_M_F ζ j E z (Z_F_family T) 0) (construct_M_F ζ j E z' (Z_F_family T) 0)
      (c / (p : ℝ) ^ D) := by
  have fix := fun T (hT : β ∉ T) => good_shift_structure.stab_self_zero fun a =>
    (u β).stab_of_witt_vector_component (z' β) fun w => d.implies_block_move_decomposition β w z (s := Z_F_family T) (t := 0) (if_neg hT) a
  by_cases hT : β ∈ T
  · rw [← Finset.insert_erase hT, d.height_function_insert_step z (Finset.notMem_erase β T),
      d.height_function_insert_step z' (Finset.notMem_erase β T),
      congruence_on_T d (T := T.erase β) fun γ hγ => off γ (Finset.ne_of_mem_erase hγ), h₀, Int.cast_zero]
    exact ((iff_conj_pair.1 ((u β).pt (z' β))).1.box (fix _ (Finset.notMem_erase β T))).mono
      (add_zero _).le
  rw [← congruence_on_T d fun γ hγ => (off γ fun e => hT (e ▸ hγ)).symm]
  exact (fix T hT).mono (div_nonneg hc (by positivity))
private theorem prod_bound_over_nodup_list (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    good_shift_structure (l.map fun β => ((u β).U (z β)).1).prod (construct_M_F ζ j E 0 (Z_F_family T) 0)
      (construct_M_F ζ j E (fun β => if β ∈ l then z β else 0) (Z_F_family T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil =>
    rw [show (fun β : σ => if β ∈ ([] : List σ) then z β else 0) = 0 by funext; simp]
    simpa using good_shift_structure.stab_self_zero fun a => Stab.one_2 ((construct_M_F ζ j E 0 (Z_F_family T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have := (single_index_perturbation u hc (z := fun γ => if γ ∈ l then z γ else 0)
      (z' := fun γ => if γ ∈ β :: l then z γ else 0) (if_neg hβ)
      (fun γ hγ => by simp [hγ]) T).mul (ih hl)
    simpa [add_one_mul, add_comm] using this
private theorem prod_bound_over_full_type (z : σ → ℤ) (T : Finset σ) :
    good_shift_structure (unit_from_witt_vector u (module_map_teichmuller.graded_ideal_witt_constructions.int_to_witt_vector p (peirce_condition p) z)).1 (construct_M_F ζ j E 0 (Z_F_family T) 0)
      (construct_M_F ζ j E z (Z_F_family T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have := prod_bound_over_nodup_list u hc z T (Finset.nodup_toList Finset.univ)
  simp at this
  exact this
end quaternion_structure

theorem quaternion_structure.exists_nonempty_solution_for_odd_prime (d : quaternion_structure ζ κ j E) (hp : p ≠ 2) :
    ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (transfer_cocycle_data d.to_transfer_data D c) := by
  choose c hc using fun β => eventually_nonempty_lift hp (d.b.X β) (d.b.theta_log_map β)
  obtain ⟨C, hC⟩ := Finite.exists_le fun β => ⌈c β⌉₊
  refine ⟨Fintype.card σ * C, ?_⟩
  filter_upwards [Filter.eventually_all.2 hc] with D hD
  let u β : approximate_lift_structure (d.lw_from_8 β) D C := (hD β).some.mono ((Nat.le_ceil _).trans (Nat.cast_le.2 (hC β)))
  exact ⟨{
    U := quaternion_structure.unit_from_witt_vector u
    zero := quaternion_structure.zero_is_identity_witt_vector_measure u
    poly := quaternion_structure.preserves_D_structure (fun β => (u β).over)
      fun β => (u β).adjusted_value
    digit_factorization := quaternion_structure.preserves_D_structure (fun β ξ => ((u β).over ξ).action_preserves_membership) fun β => (u β).filtration_data
    commute_u_x := fun ξ _ hF => quaternion_structure.commutes_measurable_preimage u ξ hF
    cell_map_alg_endo := quaternion_structure.preserves_coordinate_cell u
    cocycle_property := fun ξ ε β a => by
      rw [show d.to_transfer_data.C = d.C from rfl, d.d_is_finite_measure.cell_step_eq, d.d_is_finite_measure.cell_step_eq]
      exact (quaternion_structure.cocycle_estimate u C.cast_nonneg ξ ε β).mono (by rw [Nat.cast_mul, mul_div_assoc]) a
    pt := fun z T a => (quaternion_structure.prod_bound_over_full_type u C.cast_nonneg z T).mono
      (by rw [Nat.cast_mul, mul_div_assoc]) a }⟩
end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
