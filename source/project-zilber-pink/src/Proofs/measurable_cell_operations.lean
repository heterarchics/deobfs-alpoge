import Proofs.indexed_element_weight_transfer
import Proofs.transference_equidistribution
import Proofs.cell_measure_l2_representative
import Proofs.bounded_weight_p_adic_setup
import Proofs.witt_vector_evaluation_2
import Proofs.weighted_degree_components

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula sieve_parameter_context)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (quaternion_structure shifted_basis sparse_weight_function construct_M_F alg_hom_rename linear_combination_of_evaluations abs_ev OpSubgroupStructure Z_F_family gen_set_at_j valid_params_probabilistic_independence_bounds main_structure_unitary_approximation_setup measurable_real_valued_map)

namespace cell_eval_decomposition

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [valued_complete_lattice L] (C : measure_cell_structure Ω L) {F : B → Set Ω}

theorem cell_intersection_product (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_univ_eq_top
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.cell_inter_inf _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

theorem cell_finite_union_eq_sup (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_empty_is_bot
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.cell_additive _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

theorem cell_inter_le_iff (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_intersection_product C hF]
  simp

theorem cell_union_le_iff (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_finite_union_eq_sup C hF]
  simp
end Finite

section subalgebra_extension_existence
variable {B : Type} [Fintype B] [DecidableEq B] (β : B) (ω : OpSubgroupStructure B)

theorem eval_single_single_eq_coord : linear_combination_of_evaluations (Pi.single β 1) (Pi.single β 1) ω = abs_ev ω β := by
  simp [linear_combination_of_evaluations, abs_ev, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

theorem eval_zero_single_eq_snd : linear_combination_of_evaluations 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [linear_combination_of_evaluations, Pi.single_apply, apply_ite NNReal.toReal]

theorem eval_zero_one_eq_sum : linear_combination_of_evaluations 0 1 ω = ∑ β, (ω β).2 := by
  simp [linear_combination_of_evaluations]

theorem measurableSet_coord_ge (a : ℝ) : MeasurableSet {ω : OpSubgroupStructure B | a ≤ abs_ev ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_real_valued_map)
theorem measurableSet_snd_nonneg : MeasurableSet {ω : OpSubgroupStructure B | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
end subalgebra_extension_existence

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_support_given_positive_dep (hι : Nonempty ι) (not_indep_x : ∀ l, 0 < dep l) : Nonempty (partition_block dep) :=
  ⟨⟨(hι.some, 0), not_indep_x hι.some⟩⟩

theorem eq_card (T : Finset ι) : count_in_set dep T = (gen_set_at_j dep T).card := by
  unfold count_in_set gen_set_at_j partition_block.b_matrix_equality_from_gamma
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem M_eval_le_iff_coordwise {L : Type} [Lattice L] (s : sieve_parameter_context) {V : Type} [Zero V] (f : step_data_transference_main dep V → L)
    (hB : Nonempty (partition_block dep)) (S : L) :
    S ≤ (sieve_parameter_context.M dep s (V := V)).eval f ↔ ∀ β, S ≤ (sieve_parameter_context.atom_beta_pair dep s β).eval f := by
  have hmem : ∀ β : partition_block dep, β ∈ (Finset.univ : Finset (partition_block dep)).toList :=
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  unfold sieve_parameter_context.M
  split
  next h =>
    have := hmem hB.some
    rw [h] at this
    exact absurd this List.not_mem_nil
  next β₀ l h =>
    rw [boolean_formula.append_eval_ge_iff]
    simp only [List.forall_mem_map]
    constructor
    · rintro ⟨h0, hl⟩ β
      have hβ := hmem β
      rw [h] at hβ
      rcases List.mem_cons.1 hβ with rfl | hβ
      exacts [h0, hl β hβ]
    · intro H
      exact ⟨H β₀, fun β _ => H β⟩
end Blocks

section Atoms
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}

omit [Fact p.Prime] in
theorem eq_integer_lift (y : ι → ZMod (p ^ n)) (E : seminorm_structure dep → probabilistic_independence_bounds.saturation_set → ZMod (p ^ n)) :
    apply_group_element_at_index dep y E = shifted_basis (fun β : partition_block dep => ((y β.1.1).val : ℤ)) E := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  funext ⟨β, b⟩
  cases b
  · show E (β, false) + y β.1.1 • E (β, true) = E (β, false) + (((y β.1.1).val : ℤ) : ZMod (p ^ n)) • E (β, true)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl

theorem wt_eq (s t : partition_block dep → ℝ≥0) : wt dep (n := n) s t = sparse_weight_function n (alg_hom_rename dep) s t := rfl

variable {E : seminorm_structure dep → probabilistic_independence_bounds.saturation_set → ZMod (p ^ n)} (d : quaternion_structure ζ κ (alg_hom_rename dep) E) (σ : ℝ)

include d in
theorem eq_dY (x : step_data_transference_main dep (ι → ZMod (p ^ n))) : step_construction ζ E σ x =
    d.to_transfer_data.Y (fun β => ((x.y β.1.1).val : ℤ)) x.s x.t (x.β * σ) := by
  unfold step_construction
  rw [eq_integer_lift, wt_eq]
  rfl

theorem zero_cell (s t : partition_block dep → ℝ≥0) (c : ℝ) :
    step_construction ζ E σ ⟨0, s, t, c⟩ = d.to_transfer_data.C.cell {ω | c * σ ≤ linear_combination_of_evaluations s t ω} := by
  rw [eq_dY d, ← d.to_transfer_data.transition_matrix_zero_u]
  congr 1
  funext β
  simp

theorem cell_of_scaled_single (β : partition_block dep) (α : ℝ) :
    step_construction ζ E σ (sieve_parameter_context.atom_2 dep β α) = d.to_transfer_data.C.cell {ω | α * σ ≤ abs_ev ω β} := by
  simp only [sieve_parameter_context.atom_2, zero_cell d, eval_single_single_eq_coord]

theorem eval_unit_vector_cell (β : partition_block dep) :
    step_construction ζ E σ ⟨0, 0, Pi.single β 1, 0⟩ = d.to_transfer_data.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [zero_cell d, eval_zero_single_eq_snd, zero_mul]

variable {σ} {s : sieve_parameter_context} {P : valid_params_probabilistic_independence_bounds} (hB : Nonempty (partition_block dep)) (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hB hA in
theorem eval_M_equals_dM_P : (sieve_parameter_context.M dep s (V := ι → ZMod (p ^ n))).eval (step_construction ζ E σ) = d.to_transfer_data.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := cell_inter_le_iff d.to_transfer_data.C (S := S) fun β => (measurableSet_coord_ge (B := partition_block dep) β P.A).inter (measurableSet_snd_nonneg β)
  simp only [d.to_transfer_data.C.cell_inter_inf _ _ (measurableSet_coord_ge _ _) (measurableSet_snd_nonneg _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  rw [M_eval_le_iff_coordwise s _ hB]
  simp only [sieve_parameter_context.atom_beta_pair, boolean_formula.eval_inf, boolean_formula.eval_atom, le_inf_iff, cell_of_scaled_single d, eval_unit_vector_cell d, hA]

include hB hA hN hΔ
theorem eval_equals_P : (sieve_parameter_context.main_hypotheses_bundle_automorphic_transfer_framework_2 dep s (V := ι → ZMod (p ^ n))).eval (step_construction ζ E σ) = d.to_transfer_data.main_hypotheses_bundle_automorphic_transfer_framework_2 P := by
  have measurable_set_psi_bound : MeasurableSet {ω : OpSubgroupStructure (partition_block dep) | ∃ β, P.A + P.Δ ≤ abs_ev ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurableSet_coord_ge β _
  have h_meas_set : MeasurableSet {ω : OpSubgroupStructure (partition_block dep) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : step_construction ζ E σ (sieve_parameter_context.predicate_monotone_in_radius_v2 dep s 1 1) = d.to_transfer_data.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [sieve_parameter_context.predicate_monotone_in_radius_v2, zero_cell d, one_mul, hN]
    congr 1
    ext ω
    simp [linear_combination_of_evaluations]
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [sieve_parameter_context.main_hypotheses_bundle_automorphic_transfer_framework_2, boolean_formula.eval_inf, eval_M_equals_dM_P d hB hA, main_structure_unitary_approximation_setup.main_hypotheses_bundle_automorphic_transfer_framework_2, valid_params_probabilistic_independence_bounds.escape_set,
    d.to_transfer_data.C.cell_inter_inf _ _ P.measurable_set_band_measure_sets_2 (measurable_set_psi_bound.union h_meas_set), d.to_transfer_data.C.cell_additive _ _ measurable_set_psi_bound h_meas_set]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cell_union_le_iff d.to_transfer_data.C fun β => measurableSet_coord_ge (B := partition_block dep) β (P.A + P.Δ)).symm)
  simp only [boolean_formula.cons_eval_le_iff_free_lattice_evaluation_3, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, boolean_formula.eval_atom,
    cell_of_scaled_single d, cut, scale]

theorem eval_S_t_equals_inf_sup (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ) :
    (sieve_parameter_context.S dep s (.t z T θ)).eval (step_construction ζ E σ) =
      d.to_transfer_data.M P ⊓ d.to_transfer_data.Y (fun β => ((z β.1.1).val : ℤ)) (Z_F_family (gen_set_at_j dep T)) 0
        ((gen_set_at_j dep T).card * P.A - θ * P.N) ⊔ d.to_transfer_data.main_hypotheses_bundle_automorphic_transfer_framework_2 P := by
  have weight : (fun β : partition_block dep => if partition_block.b_matrix_equality_from_gamma β ∈ T then (1 : ℝ≥0) else 0) = Z_F_family (gen_set_at_j dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [Z_F_family, gen_set_at_j, partition_block.b_matrix_equality_from_gamma, h]
  have scale : (count_in_set dep T * s.A - θ * s.N) * σ = (gen_set_at_j dep T).card * P.A - θ * P.N := by
    rw [eq_card, hA, hN]; ring
  simp only [sieve_parameter_context.S, boolean_formula.eval_sup, boolean_formula.eval_inf, boolean_formula.eval_atom, eval_M_equals_dM_P d hB hA, eval_equals_P d hB hA hN hΔ, eq_dY d,
    sieve_parameter_context.Z_satisfies_relation, weight, scale]

theorem val_of_algebra_map (ω : ι → ℝ≥0) (γ : ℝ) :
    (sieve_parameter_context.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (step_construction ζ E σ) =
      d.to_transfer_data.M P ⊓ d.to_transfer_data.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.to_transfer_data.main_hypotheses_bundle_automorphic_transfer_framework_2 P := by
  simp only [sieve_parameter_context.S, boolean_formula.eval_sup, boolean_formula.eval_inf, boolean_formula.eval_atom, eval_M_equals_dM_P d hB hA, eval_equals_P d hB hA hN hΔ, sieve_parameter_context.predicate_monotone_in_radius_v2,
    zero_cell d, d.to_transfer_data.transition_matrix_zero_u, partition_block.b_matrix_equality_from_gamma, hN, mul_assoc]

end Atoms

section Mirror
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {n : ℕ}

theorem zmod_val_congruence_mod_p_pow_m {m : ℕ} (hm : m ≤ n) (y : ℤ) : (((y : ZMod (p ^ n)).val : ℤ)) ≡ y [ZMOD (p : ℤ) ^ m] := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold Int.ModEq
  rw [ZMod.val_intCast]
  push_cast
  exact Int.emod_emod_of_dvd y (pow_dvd_pow _ hm)

theorem zmod_reduction_cell_eval_decomposition_2 (not_indep_x : ∀ l, dep l ≤ n) (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ) :
    module_map_teichmuller.graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.positive_valuation_set p) (module_map_teichmuller.graded_ideal_witt_constructions.int_to_witt_vector p (probabilistic_independence_bounds.positive_valuation_set p) y) w θ =
      module_map_teichmuller.graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.positive_valuation_set p)
        (module_map_teichmuller.graded_ideal_witt_constructions.int_to_witt_vector p (probabilistic_independence_bounds.positive_valuation_set p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ :=
  module_map_teichmuller.graded_ideal_witt_constructions.weighted_ideal_truncation_eq fun l _ =>
    module_map_teichmuller.graded_ideal_witt_constructions.truncate_congr_graded_ideal_witt_constructions (zmod_val_congruence_mod_p_pow_m (not_indep_x l) _).symm

variable (p dep) {V : Type} (N : ℝ)
theorem zmod_reduction_cell_eval_decomposition_3 (not_indep_x : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (a : move_type ι V) :
    zmod_to_submodule p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) a = zmod_to_submodule p dep N y a := by
  cases a with
  | t z T θ =>
    exact congrArg (module_map_teichmuller.graded_ideal_witt_constructions.dual_annihilator_of_submodule p dep _ N)
      (module_map_teichmuller.graded_ideal_witt_constructions.weighted_ideal_truncation_eq fun l _ =>
        module_map_teichmuller.graded_ideal_witt_constructions.truncate_congr_graded_ideal_witt_constructions (zmod_val_congruence_mod_p_pow_m (not_indep_x l) _))
  | c ω γ => rfl

theorem zmod_reduction_cell_eval_decomposition_4 (not_indep_x : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (x x' : boolean_formula (move_type ι V)) :
    height_data_distance p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) x x' = height_data_distance p dep N y x x' := by
  have e : zmod_to_submodule p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) = zmod_to_submodule p dep N y :=
    funext (zmod_reduction_cell_eval_decomposition_3 p dep N not_indep_x y)
  rw [height_data_distance, height_data_distance, e]
end Mirror

end cell_eval_decomposition

theorem transference_principle_main : transference_struct :=
  ⟨fun d => cell_eval_decomposition.eval_M_equals_dM_P d, fun d => cell_eval_decomposition.eval_equals_P d, fun d => cell_eval_decomposition.eval_S_t_equals_inf_sup d,
    fun d => cell_eval_decomposition.val_of_algebra_map d, cell_eval_decomposition.zmod_reduction_cell_eval_decomposition_2⟩
end bounded_height_framework.G
