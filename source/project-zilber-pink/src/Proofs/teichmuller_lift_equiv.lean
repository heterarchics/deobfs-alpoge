module

public import Proofs.cell_measure_l2_representative
public import Proofs.bounded_weight_p_adic_setup
public import Proofs.free_lattice_evaluation_3

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n}
  {κ : ℝ}

private def teichmuller_lift_by_cases (n : ℕ) :
    partition_block n → module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)
  | none => module_map_teichmuller.graded_ideal_witt_constructions.subtype_base_element n
  | some q => module_map_teichmuller.graded_ideal_witt_constructions.subtype_injection q

private theorem teichmuller_lift_fst (β : partition_block n) : (teichmuller_lift_by_cases n β).1 = (β.b_matrix_equality_from_gamma, β.snd_2) := by
  cases β <;> rfl
private theorem teichmuller_lift_bijective (n : ℕ) : Function.Bijective (teichmuller_lift_by_cases n) := by
  refine ⟨fun a b h => ?_, fun ⟨⟨l, k⟩, hk⟩ => ?_⟩
  · have h' := congrArg Subtype.val h
    rw [teichmuller_lift_fst, teichmuller_lift_fst] at h'
    rcases a with _ | ⟨a, i⟩ <;> rcases b with _ | ⟨b, k⟩ <;>
      simp_all [partition_block.b_matrix_equality_from_gamma, partition_block.snd_2, Fin.ext_iff, Prod.ext_iff] <;> omega
  by_cases hl : l = 6
  · subst hl
    obtain rfl : k = 0 := by simpa [module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq] using hk
    exact ⟨none, rfl⟩
  exact ⟨some (⟨l, Fin.lt_last_iff_ne_last.2 hl⟩,
    ⟨k, by simpa [module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq, hl] using hk⟩),
    Subtype.ext (by rw [teichmuller_lift_fst]; rfl)⟩
theorem sub_equiv_sum_equiv (n : ℕ) :
    ∃ e : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) ≃ partition_block n,
    ∀ β, (e β).b_matrix_equality_from_gamma = β.1.1 ∧ (e β).snd_2 = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (teichmuller_lift_bijective n)).symm, fun β => ?_⟩
  have h := teichmuller_lift_fst ((Equiv.ofBijective _ (teichmuller_lift_bijective n)).symm β)
  rw [Equiv.ofBijective_apply_symm_apply _ (teichmuller_lift_bijective n)] at h
  exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
def box_eqv (n : ℕ) : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) ≃ partition_block n :=
  (sub_equiv_sum_equiv n).choose
theorem eqv_mul_left (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) :
    (box_eqv n β).b_matrix_equality_from_gamma = β.1.1 :=
  ((sub_equiv_sum_equiv n).choose_spec β).1
theorem teichmuller_equiv_snd_component (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) :
    (box_eqv n β).snd_2 = β.1.2 :=
  ((sub_equiv_sum_equiv n).choose_spec β).2
def reindex_family_via_equiv_unitary_approximation_setup (E : seminorm_structure n → saturation_set → ZMod (p ^ n)) :
    module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) × Bool → saturation_set → ZMod (p ^ n) :=
  fun q => E (box_eqv n q.1, q.2)
private def prod_equiv_construction (n : ℕ) :
    module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) × Bool ≃ seminorm_structure n :=
  (box_eqv n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem reindex_preserves_pair_property {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (i : τ ≃ σ) {E : σ → saturation_set → ZMod (p ^ n)} (h : proper_analytic_action_data fun ω α => E α ω) :
    proper_analytic_action_data fun ω α => E (i α) ω :=
  h.comp (equiv_is_measurable (i.symm.arrowCongr (Equiv.refl _)))
theorem summability_invariant_under_teichmuller_reindex {E : seminorm_structure n → saturation_set → ZMod (p ^ n)} (h : proper_analytic_action_data fun ω α => E α ω) :
    proper_analytic_action_data fun ω α => reindex_family_via_equiv_unitary_approximation_setup E α ω :=
  reindex_preserves_pair_property (prod_equiv_construction n) h
theorem index_component_bounded_by_n (hn : 0 < n) (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) :
    alg_hom_rename _ β < n := by
  show β.1.2 < n
  have h := β.2
  unfold module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq at h
  split_ifs at h <;> omega
theorem subset_sum_approximation (hn : 0 < n) (l : Fin 7) :
    ∃ β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  show 0 < module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n l
  unfold module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq
  split_ifs <;> omega
theorem image_of_nonempty_finset_is_nonempty_unitary_approximation_setup_3 (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) :
    (gen_set_at_j (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := subset_sum_approximation hn l
  exact ⟨β, by simp [gen_set_at_j, hl]⟩
private theorem eq_card (T : Finset (Fin 7)) :
    count_in_set n T = (gen_set_at_j (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) T).card := by
  unfold count_in_set gen_set_at_j
  refine Finset.card_equiv (box_eqv n).symm fun β => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← eqv_mul_left ((box_eqv n).symm β), Equiv.apply_symm_apply]
section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [valued_complete_lattice L] (C : measure_cell_structure Ω L) {F : B → Set Ω}

variable [Fintype B]

private theorem cell_forall_iff_forall_cell [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : S ≤ C.cell {ω | ∀ β, q β ω} ↔ ∀ β, S ≤ C.cell {ω | q β ω} := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_forall, ← he.iInter_comp, C.cell_inter_eq_iInf fun k => hq (e k), le_iInf_iff, he.forall]
private theorem cell_exists_le_iff_forall_cell_le [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : C.cell {ω | ∃ β, q β ω} ≤ S ↔ ∀ β, C.cell {ω | q β ω} ≤ S := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_exists, ← he.iUnion_comp, C.cell_union_eq_iSup fun k => hq (e k), iSup_le_iff, he.forall]
end Finite

section subalgebra_extension_existence
variable (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n))
  (ω : OpSubgroupStructure (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)))

private theorem pi_single_compose_index :
    (Pi.single (box_eqv n β) 1 : partition_block n → ℝ≥0) ∘ box_eqv n = Pi.single β 1 := by
  funext γ
  simp [Pi.single_apply, (box_eqv n).injective.eq_iff]
private theorem eval_single_single_eq_coord : linear_combination_of_evaluations (Pi.single β 1) (Pi.single β 1) ω = abs_ev ω β := by
  rw [linear_combination_of_evaluations, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [abs_ev]
private theorem eval_zero_single_eq_snd : linear_combination_of_evaluations 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [linear_combination_of_evaluations, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
private theorem eval_zero_one_eq_sum : linear_combination_of_evaluations 0 1 ω = ∑ β, (ω β).2 := by
  simp [linear_combination_of_evaluations]
end subalgebra_extension_existence

variable {E : seminorm_structure n → saturation_set → ZMod (p ^ n)}
  (d : quaternion_structure ζ κ (alg_hom_rename (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) (reindex_family_via_equiv_unitary_approximation_setup E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem evaluation_compose_embedding (y : triplet_structure (ZMod (p ^ n))) (E : seminorm_structure n → saturation_set → ZMod (p ^ n)) :
    apply_group_element_at_index y E ∘ prod_equiv_construction n = shifted_basis (fun β => ((y β.1.1).val : ℤ)) (reindex_family_via_equiv_unitary_approximation_setup E) := by
  funext ⟨β, b⟩
  cases b <;> simp [apply_group_element_at_index, shifted_basis, reindex_family_via_equiv_unitary_approximation_setup, prod_equiv_construction, eqv_mul_left]
include d in
theorem eq_dY (x : step_data_transference_main (triplet_structure (ZMod (p ^ n))) n) : step_construction ζ E σ x =
    d.to_transfer_data.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ box_eqv n) (x.t ∘ box_eqv n) (x.β * σ) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  refine congrArg (fun y : W.M.F => y.step (x.β * σ)) (Eq.trans ?_ (zeta.sub _
    (prod_equiv_construction n).symm.toEmbedding _ (d.measurable_indicator_function _) fun q hq => (hq ⟨prod_equiv_construction n q.1, by simp⟩).elim).symm)
  congr 1
  · rw [Equiv.coe_toEmbedding, ← evaluation_compose_embedding x.y E, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id]
  · funext ⟨⟨β, b⟩, k⟩
    simp [wt, sparse_weight_function, prod_equiv_construction, alg_hom_rename, ← teichmuller_equiv_snd_component]
private theorem zero_cell (s t : partition_block n → ℝ≥0) (c : ℝ) :
    step_construction ζ E σ ⟨0, s, t, c⟩ = d.to_transfer_data.C.cell {ω | c * σ ≤ linear_combination_of_evaluations (s ∘ box_eqv n) (t ∘ box_eqv n) ω} := by
  rw [eq_dY d, ← d.to_transfer_data.transition_matrix_zero_u]
  congr 1
  funext β
  simp
private theorem cell_of_scaled_single (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n))
    (α : ℝ) :
    step_construction ζ E σ (sieve_parameter_context.atom_2 n (box_eqv n β) α) = d.to_transfer_data.C.cell {ω | α * σ ≤ abs_ev ω β} := by
  rw [sieve_parameter_context.atom_2, zero_cell d, pi_single_compose_index]
  simp only [eval_single_single_eq_coord]
private theorem eval_unit_vector_cell (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) :
    step_construction ζ E σ ⟨0, 0, Pi.single (box_eqv n β) 1, 0⟩ = d.to_transfer_data.C.cell {ω | 0 ≤ (ω β).2} := by
  rw [zero_cell d, pi_single_compose_index]
  simp only [Pi.zero_comp, zero_mul, eval_zero_single_eq_snd]
private theorem measurableSet_coord_ge (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n))
    (a : ℝ) :
    MeasurableSet {ω : OpSubgroupStructure _ | a ≤ abs_ev ω β} :=
  measurableSet_le measurable_const (by unfold abs_ev; fun_prop)
private theorem measurableSet_snd_nonneg (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) :
    MeasurableSet {ω : OpSubgroupStructure _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
variable {σ} {s : sieve_parameter_context} {P : valid_params_probabilistic_independence_bounds} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem eval_M_equals_dM_P : (s.M n).eval (step_construction ζ E σ) = d.to_transfer_data.M P := by
  have key : ∀ β, step_construction ζ E σ (sieve_parameter_context.atom_2 n (box_eqv n β) s.A) ⊓ step_construction ζ E σ
      ⟨0, 0, Pi.single (box_eqv n β) 1, 0⟩ =
      d.to_transfer_data.C.cell {ω | P.A ≤ abs_ev ω β ∧ 0 ≤ (ω β).2} := fun β => by
    rw [cell_of_scaled_single d, eval_unit_vector_cell d, ← d.to_transfer_data.C.cell_inter_inf _ _ (measurableSet_coord_ge β _) (measurableSet_snd_nonneg β), hA]
    rfl
  have := (box_eqv n).nonempty
  refine eq_of_forall_le_iff fun S => ?_
  unfold main_structure_unitary_approximation_setup.M valid_params_probabilistic_independence_bounds.matrix_is_real
  rw [cell_forall_iff_forall_cell _ ?_]
  · simp only [sieve_parameter_context.M, boolean_formula.append_eval_ge_iff, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
      true_implies, boolean_formula.eval_inf, boolean_formula.eval_atom, ← key]
    refine ⟨fun h β => h.2 _, fun h => ⟨?_, fun b => ?_⟩⟩
    · simpa only [Equiv.apply_symm_apply] using (le_inf_iff.1 (h ((box_eqv n).symm none))).1
    · simpa only [Equiv.apply_symm_apply] using h ((box_eqv n).symm b)
  exact fun β => (measurableSet_coord_ge β _).inter (measurableSet_snd_nonneg β)
include hA hN hΔ
theorem eval_equals_P : (s.main_hypotheses_bundle_automorphic_transfer_framework_2 n).eval (step_construction ζ E σ) = d.to_transfer_data.main_hypotheses_bundle_automorphic_transfer_framework_2 P := by
  have := (box_eqv n).nonempty
  have h_k_g_snd : step_construction ζ E σ (s.predicate_monotone_in_radius_v2 n 1 1) = d.to_transfer_data.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    rw [sieve_parameter_context.predicate_monotone_in_radius_v2, zero_cell d, hN, one_mul]
    congr 1; ext ω; simp [linear_combination_of_evaluations]
  have hvol : ∀ β, step_construction ζ E σ (sieve_parameter_context.atom_2 n (box_eqv n β) (s.A + s.ε * s.N)) =
      d.to_transfer_data.C.cell {ω | P.A + P.Δ ≤ abs_ev ω β} := fun β => by
    rw [cell_of_scaled_single d, hΔ, hA, hN, show (s.A + s.ε * s.N) * σ = s.A * σ + s.ε * (s.N * σ) by ring]
  rw [sieve_parameter_context.main_hypotheses_bundle_automorphic_transfer_framework_2, boolean_formula.eval_inf, eval_M_equals_dM_P d hA, main_structure_unitary_approximation_setup.main_hypotheses_bundle_automorphic_transfer_framework_2, valid_params_probabilistic_independence_bounds.escape_set,
    d.to_transfer_data.C.cell_inter_inf _ _ P.measurable_set_band_measure_sets_2 (.union ?_ ?_), d.to_transfer_data.C.cell_additive _ _ ?_ ?_]
  · refine congrArg₂ (· ⊓ ·) rfl (eq_of_forall_ge_iff fun S => ?_)
    rw [boolean_formula.cons_eval_le_iff_free_lattice_evaluation_3, sup_le_iff, cell_exists_le_iff_forall_cell_le _ fun β => measurableSet_coord_ge β (P.A + P.Δ)]
    simp only [boolean_formula.eval_atom, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies,
      h_k_g_snd, ← hvol]
    refine and_comm.trans (and_congr_left' ⟨fun h β => h _, fun h b => ?_⟩)
    simpa only [Equiv.apply_symm_apply] using h ((box_eqv n).symm b)
  all_goals first
    | exact measurableSet_le measurable_const (by fun_prop)
    | (rw [Set.ofPred_exists]; exact .iUnion fun β => measurableSet_coord_ge β _)
theorem eval_S_t_equals_inf_sup (z : triplet_structure (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) :
    (s.S n (.t z T θ)).eval (step_construction ζ E σ) =
    d.to_transfer_data.M P ⊓ d.to_transfer_data.Y (fun β => ((z β.1.1).val : ℤ)) (Z_F_family (gen_set_at_j _ T)) 0
      ((gen_set_at_j (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) T).card * P.A - θ * P.N) ⊔ d.to_transfer_data.main_hypotheses_bundle_automorphic_transfer_framework_2 P := by
  rw [sieve_parameter_context.S, boolean_formula.eval_sup, boolean_formula.eval_inf, boolean_formula.eval_atom, eval_M_equals_dM_P d hA, eval_equals_P d hA hN hΔ,
    sieve_parameter_context.Z_satisfies_relation, eq_dY d]
  refine congrArg (d.to_transfer_data.M P ⊓ · ⊔ d.to_transfer_data.main_hypotheses_bundle_automorphic_transfer_framework_2 P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [Z_F_family, gen_set_at_j, eqv_mul_left])
    | (dsimp only; rw [eq_card, hA, hN]; ring)
theorem val_of_algebra_map (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (step_construction ζ E σ) =
    d.to_transfer_data.M P ⊓ d.to_transfer_data.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.to_transfer_data.main_hypotheses_bundle_automorphic_transfer_framework_2 P := by
  rw [sieve_parameter_context.S, boolean_formula.eval_sup, boolean_formula.eval_inf, boolean_formula.eval_atom, eval_M_equals_dM_P d hA, eval_equals_P d hA hN hΔ,
    sieve_parameter_context.predicate_monotone_in_radius_v2, eq_dY d]
  refine congrArg (d.to_transfer_data.M P ⊓ · ⊔ d.to_transfer_data.main_hypotheses_bundle_automorphic_transfer_framework_2 P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [eqv_mul_left])
    | (dsimp only; rw [hN]; ring)
end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
