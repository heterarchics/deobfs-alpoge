module

public import Proofs.zeta_tower_measure_lift
public import Proofs.bounded_monomial_setup
public import Proofs.boolean_free_lattice_eval

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}

private def pair_decomposition_map_branching (n : ℕ) : partition_block n → module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)
  | none => module_map_teichmuller.graded_ideal_witt_constructions.subtype_base_element n
  | some q => module_map_teichmuller.graded_ideal_witt_constructions.subtype_injection q

private theorem pair_decomposition_fst_snd (β : partition_block n) : (pair_decomposition_map_branching n β).1 = (β.fst_2, β.snd_2) := by cases β <;> rfl

private theorem pair_decomposition_bijection (n : ℕ) : Function.Bijective (pair_decomposition_map_branching n) := by
  constructor
  · intro β β' h
    have h' : (β.fst_2, β.snd_2) = (β'.fst_2, β'.snd_2) := by rw [← pair_decomposition_fst_snd, ← pair_decomposition_fst_snd, h]
    obtain ⟨hl, hj⟩ := Prod.mk.inj h'
    rcases β with _ | ⟨l, j⟩ <;> rcases β' with _ | ⟨l', j'⟩
    · rfl
    · exact absurd hl.symm (Fin.castSucc_lt_last l').ne
    · exact absurd hl (Fin.castSucc_lt_last l).ne
    · exact congrArg some (Prod.ext (Fin.castSucc_injective _ hl) (Fin.ext hj))
  · rintro ⟨⟨l, j⟩, hj⟩
    induction l using Fin.lastCases with
    | last =>
      have : j = 0 := by simpa [module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq] using hj
      subst this
      exact ⟨none, rfl⟩
    | cast l =>
      have hl : l.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last l).ne
      exact ⟨some (l, ⟨j, by simpa [module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq, hl] using hj⟩), rfl⟩

theorem subset_sum_equiv_exists (n : ℕ) : ∃ e : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) ≃ partition_block n, ∀ β, (e β).fst_2 = β.1.1 ∧ (e β).snd_2 = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (pair_decomposition_bijection n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (pair_decomposition_bijection n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, pair_decomposition_fst_snd]
  exact ⟨rfl, rfl⟩
def box_eqv (n : ℕ) : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) ≃ partition_block n := (subset_sum_equiv_exists n).choose
theorem equiv_sigma_to_fin_fst (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) : (box_eqv n β).fst_2 = β.1.1 := ((subset_sum_equiv_exists n).choose_spec β).1
theorem equiv_sigma_to_fin_snd (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) : (box_eqv n β).snd_2 = β.1.2 := ((subset_sum_equiv_exists n).choose_spec β).2
def extend_family_with_bool (E : dimension_parameters n → product_finite_type → ZMod (p ^ n)) : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) × Bool → product_finite_type → ZMod (p ^ n) :=
  fun q => E (box_eqv n q.1, q.2)
private def equiv_sigma_bool_to_type (n : ℕ) : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) × Bool ≃ dimension_parameters n := (box_eqv n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem measurability_invariant_under_equiv {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (i : τ ≃ σ)
    {E : σ → product_finite_type → ZMod (p ^ n)} (h : proper_analytic_action_data fun ω α => E α ω) : proper_analytic_action_data fun ω α => E (i α) ω :=
  h.comp (equiv_preserves_independence_probabilistic_independence_bounds (i.symm.arrowCongr (Equiv.refl _)))
theorem measurability_of_extended_family {E : dimension_parameters n → product_finite_type → ZMod (p ^ n)} (h : proper_analytic_action_data fun ω α => E α ω) : proper_analytic_action_data fun ω α => extend_family_with_bool E α ω :=
  measurability_invariant_under_equiv (equiv_sigma_bool_to_type n) h
theorem valuation_lt_n (hn : 0 < n) (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) : alg_hom_rename _ β < n := by
  refine β.2.trans_le ?_
  unfold module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq
  split_ifs
  exacts [hn, le_rfl]
theorem existence_bounded_coupling (hn : 0 < n) (l : Fin 7) : ∃ β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  unfold module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq
  split_ifs
  exacts [one_pos, hn]
theorem image_of_nonempty_finset_is_nonempty_unitary_approximation_setup_2 (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) : (gen_set_at_j (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := existence_bounded_coupling hn l
  exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ β, hl⟩⟩
private theorem eq_card (T : Finset (Fin 7)) : count_in_set n T = (gen_set_at_j (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) T).card :=
  (Finset.card_equiv (box_eqv n) fun β => by simp [gen_set_at_j, equiv_sigma_to_fin_fst]).symm

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [valued_complete_lattice L] (C : measure_cell_structure Ω L) {F : B → Set Ω}

private theorem cell_of_inter_eq_inf (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_univ_eq_top
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.cell_inter_inf _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

private theorem cell_of_union_eq_sup (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_empty_eq_bot
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.cell_additive _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

private theorem cell_of_pi_le_iff (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_of_inter_eq_inf C hF]
  simp

private theorem cell_union_le_iff (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_of_union_eq_sup C hF]
  simp
end Finite

section subalgebra_extension_existence
variable (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) (ω : growth_parameters (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)))

private theorem pi_single_compose_equiv : (Pi.single (box_eqv n β) 1 : partition_block n → ℝ≥0) ∘ box_eqv n = Pi.single β 1 := by
  ext β'
  simp [Pi.single_apply]

private theorem eval_single_single_eq_coord : linear_map_preserves_reduction (Pi.single β 1) (Pi.single β 1) ω = second_projection_is_family ω β := by
  simp [linear_map_preserves_reduction, second_projection_is_family, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

private theorem eval_zero_single_eq_snd : linear_map_preserves_reduction 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [linear_map_preserves_reduction, Pi.single_apply, apply_ite NNReal.toReal]

private theorem mv_poly_sum_reindex : linear_map_preserves_reduction 0 1 ω = ∑ β, (ω β).2 := by
  simp [linear_map_preserves_reduction]
end subalgebra_extension_existence

variable {E : dimension_parameters n → product_finite_type → ZMod (p ^ n)} (d : enriched_data ζ κ (alg_hom_rename (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) (extend_family_with_bool E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem compose_unitary_approximation_setup (y : valuation_ring_structure (ZMod (p ^ n))) (E : dimension_parameters n → product_finite_type → ZMod (p ^ n)) :
    adjugate_matrix_from_b y E ∘ equiv_sigma_bool_to_type n = shifted_basis (fun β => ((y β.1.1).val : ℤ)) (extend_family_with_bool E) := by
  funext ⟨β, b⟩
  cases b
  · simp [equiv_sigma_bool_to_type, adjugate_matrix_from_b, shifted_basis, extend_family_with_bool, equiv_sigma_to_fin_fst]
  · rfl
include d in
theorem eq_dY (x : step_data_transference_main (valuation_ring_structure (ZMod (p ^ n))) n) : step_construction ζ E σ x =
    d.holds_commutation_under_algebra_map.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ box_eqv n) (x.t ∘ box_eqv n) (x.β * σ) := by
  obtain ⟨κ₁, l, hζ⟩ := d.ex.zeta
  have bool_generator : proper_analytic_action_data fun ω α => adjugate_matrix_from_b x.y E α ω := by
    have h := measurability_invariant_under_equiv (equiv_sigma_bool_to_type n).symm (d.eval_is_measurable_witt_vector_measure fun β => ((x.y β.1.1).val : ℤ))
    simpa only [← compose_unitary_approximation_setup, Function.comp_apply, Equiv.apply_symm_apply] using h
  have sub := hζ.sub (adjugate_matrix_from_b x.y E) (equiv_sigma_bool_to_type n).toEmbedding (wt x.s x.t) bool_generator
    fun q hq => absurd ((equiv_sigma_bool_to_type n).surjective q.1) hq
  have weights : (fun q : (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) × Bool) × Fin n => wt x.s x.t (equiv_sigma_bool_to_type n q.1, q.2)) =
      sparse_weight_function n (alg_hom_rename _) (x.s ∘ box_eqv n) (x.t ∘ box_eqv n) := by
    funext q
    simp [wt, sparse_weight_function, equiv_sigma_bool_to_type, equiv_sigma_to_fin_snd]
  rw [Equiv.coe_toEmbedding, compose_unitary_approximation_setup, weights] at sub
  exact congrArg (fun y : W.M.F => y.step (x.β * σ)) sub
private theorem zero_cell (s t : partition_block n → ℝ≥0) (c : ℝ) :
    step_construction ζ E σ ⟨0, s, t, c⟩ = d.holds_commutation_under_algebra_map.C.cell {ω | c * σ ≤ linear_map_preserves_reduction (s ∘ box_eqv n) (t ∘ box_eqv n) ω} := by
  rw [eq_dY d, ← d.holds_commutation_under_algebra_map.transition_matrix_zero_u]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rfl
private theorem single_cell_cell_eval_decomposition (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) (α : ℝ) :
    step_construction ζ E σ (ultrafilter_limit_structure_reduction_valuation_roth.atom_2 n (box_eqv n β) α) = d.holds_commutation_under_algebra_map.C.cell {ω | α * σ ≤ second_projection_is_family ω β} := by
  simp only [ultrafilter_limit_structure_reduction_valuation_roth.atom_2, zero_cell d, pi_single_compose_equiv, eval_single_single_eq_coord]
private theorem zero_single_cell (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) :
    step_construction ζ E σ ⟨0, 0, Pi.single (box_eqv n β) 1, 0⟩ = d.holds_commutation_under_algebra_map.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [zero_cell d, pi_single_compose_equiv, Pi.zero_comp, eval_zero_single_eq_snd, zero_mul]
private theorem measurableSet_coord_ge (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) (a : ℝ) : MeasurableSet {ω : growth_parameters _ | a ≤ second_projection_is_family ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_unitary_approximation_setup)
private theorem measurableSet_snd_nonneg (β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) : MeasurableSet {ω : growth_parameters _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)

variable {σ} {s : ultrafilter_limit_structure_reduction_valuation_roth} {P : sieve_parameter_conditions} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem sM_eval : (s.M n).eval (step_construction ζ E σ) = d.holds_commutation_under_algebra_map.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := cell_of_pi_le_iff d.holds_commutation_under_algebra_map.C (S := S) fun β => (measurableSet_coord_ge (n := n) β P.A).inter (measurableSet_snd_nonneg β)
  simp only [d.holds_commutation_under_algebra_map.C.cell_inter_inf _ _ (measurableSet_coord_ge _ _) (measurableSet_snd_nonneg _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  simp only [ultrafilter_limit_structure_reduction_valuation_roth.M, galois_setting.append_eval_le_iff, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const,
    galois_setting.eval_inf, galois_setting.eval_atom, le_inf_iff, (box_eqv n).forall_congr_right.symm, single_cell_cell_eval_decomposition d, zero_single_cell d, hA]
  refine and_iff_right_of_imp fun h => ?_
  rw [← (box_eqv n).apply_symm_apply none, single_cell_cell_eval_decomposition d]
  exact (h _).1
include hA hN hΔ
theorem s_eval : (s.computable_with_exp_bound n).eval (step_construction ζ E σ) = d.holds_commutation_under_algebra_map.computable_with_exp_bound P := by
  have measurable_set_psi_bound : MeasurableSet {ω : growth_parameters (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) | ∃ β, P.A + P.Δ ≤ second_projection_is_family ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurableSet_coord_ge β _
  have h_meas_set : MeasurableSet {ω : growth_parameters (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n)) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : step_construction ζ E σ (s.step_indicator_diff_orthogonal_pair_lattice_steps n 1 1) = d.holds_commutation_under_algebra_map.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [ultrafilter_limit_structure_reduction_valuation_roth.step_indicator_diff_orthogonal_pair_lattice_steps, zero_cell d, ← mv_poly_sum_reindex, one_mul, hN]
    rfl
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound, galois_setting.eval_inf, sM_eval d hA, main_structure_unitary_approximation_setup.computable_with_exp_bound, sieve_parameter_conditions.escape_set, d.holds_commutation_under_algebra_map.C.cell_inter_inf _ _ P.measurableSet_P_band_measure_sets_2 (measurable_set_psi_bound.union h_meas_set),
    d.holds_commutation_under_algebra_map.C.cell_additive _ _ measurable_set_psi_bound h_meas_set]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cell_union_le_iff d.holds_commutation_under_algebra_map.C fun β => measurableSet_coord_ge (n := n) β (P.A + P.Δ)).symm)
  simp only [galois_setting.cons_eval_le_iff_free_lattice_evaluation_2, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, galois_setting.eval_atom,
    (box_eqv n).forall_congr_right.symm, single_cell_cell_eval_decomposition d, cut, scale]
theorem sS_t_eval (z : valuation_ring_structure (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) : (s.S n (.t z T θ)).eval (step_construction ζ E σ) =
    d.holds_commutation_under_algebra_map.M P ⊓ d.holds_commutation_under_algebra_map.Y (fun β => ((z β.1.1).val : ℤ)) (chi_extended (gen_set_at_j _ T)) 0
      ((gen_set_at_j (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) T).card * P.A - θ * P.N) ⊔ d.holds_commutation_under_algebra_map.computable_with_exp_bound P := by
  have weight : (fun β : partition_block n => if β.fst_2 ∈ T then (1 : ℝ≥0) else 0) ∘ box_eqv n = chi_extended (gen_set_at_j _ T) := by
    funext β
    simp [chi_extended, gen_set_at_j, equiv_sigma_to_fin_fst]
  have scale : (count_in_set n T * s.A - θ * s.N) * σ = (gen_set_at_j (module_map_teichmuller.graded_ideal_witt_constructions.special_index_seq n) T).card * P.A - θ * P.N := by
    rw [eq_card, hA, hN]; ring
  simp only [ultrafilter_limit_structure_reduction_valuation_roth.S, galois_setting.eval_sup, galois_setting.eval_inf, galois_setting.eval_atom, sM_eval d hA, s_eval d hA hN hΔ, eq_dY d, ultrafilter_limit_structure_reduction_valuation_roth.of_target,
    weight, scale, Pi.zero_comp]
theorem sS_c_eval (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (step_construction ζ E σ) =
    d.holds_commutation_under_algebra_map.M P ⊓ d.holds_commutation_under_algebra_map.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.holds_commutation_under_algebra_map.computable_with_exp_bound P := by
  have weight : (fun β : partition_block n => ω β.fst_2) ∘ box_eqv n = fun β => ω β.1.1 := funext fun β => congrArg ω (equiv_sigma_to_fin_fst β)
  simp only [ultrafilter_limit_structure_reduction_valuation_roth.S, galois_setting.eval_sup, galois_setting.eval_inf, galois_setting.eval_atom, sM_eval d hA, s_eval d hA hN hΔ, ultrafilter_limit_structure_reduction_valuation_roth.step_indicator_diff_orthogonal_pair_lattice_steps, zero_cell d,
    d.holds_commutation_under_algebra_map.transition_matrix_zero_u, weight, Pi.zero_comp, hN, mul_assoc]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
