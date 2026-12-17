import Proofs.indexed_element_weight_transfer
import Proofs.transference_equidistribution
import Proofs.zeta_tower_measure_lift
import Proofs.bounded_monomial_setup
import Proofs.witt_vector_evaluation_3
import Proofs.graded_ideal_witt_constructions

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.G
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (enriched_data shifted_basis sparse_weight_function filtered_measure alg_hom_rename linear_map_preserves_reduction second_projection_is_family growth_parameters chi_extended gen_set_at_j sieve_parameter_conditions main_structure_unitary_approximation_setup measurable_unitary_approximation_setup)

namespace cell_eval_decomposition

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [valued_complete_lattice L] (C : measure_cell_structure Ω L) {F : B → Set Ω}

theorem cell_of_inter_eq_inf (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_univ_eq_top
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.cell_inter_inf _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

theorem cell_of_union_eq_sup (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_empty_eq_bot
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.cell_additive _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

theorem cell_of_pi_le_iff (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_of_inter_eq_inf C hF]
  simp

theorem cell_union_le_iff (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_of_union_eq_sup C hF]
  simp
end Finite

section subalgebra_extension_existence
variable {B : Type} [Fintype B] [DecidableEq B] (β : B) (ω : growth_parameters B)

theorem eval_single_single_eq_coord : linear_map_preserves_reduction (Pi.single β 1) (Pi.single β 1) ω = second_projection_is_family ω β := by
  simp [linear_map_preserves_reduction, second_projection_is_family, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

theorem eval_zero_single_eq_snd : linear_map_preserves_reduction 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [linear_map_preserves_reduction, Pi.single_apply, apply_ite NNReal.toReal]

theorem mv_poly_sum_reindex : linear_map_preserves_reduction 0 1 ω = ∑ β, (ω β).2 := by
  simp [linear_map_preserves_reduction]

theorem measurableSet_coord_ge (a : ℝ) : MeasurableSet {ω : growth_parameters B | a ≤ second_projection_is_family ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_unitary_approximation_setup)
theorem measurableSet_snd_nonneg : MeasurableSet {ω : growth_parameters B | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
end subalgebra_extension_existence

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_support_given_positive_dep (hι : Nonempty ι) (not_indep_x : ∀ l, 0 < dep l) : Nonempty (partition_block dep) :=
  ⟨⟨(hι.some, 0), not_indep_x hι.some⟩⟩

theorem eq_card (T : Finset ι) : count_in_set dep T = (gen_set_at_j dep T).card := by
  unfold count_in_set gen_set_at_j partition_block.fst_2
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem M_eval_le_iff_coordwise {L : Type} [Lattice L] (s : ultrafilter_limit_structure_reduction_valuation_roth) {V : Type} [Zero V] (f : step_data_transference_main dep V → L)
    (hB : Nonempty (partition_block dep)) (S : L) :
    S ≤ (ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := V)).eval f ↔ ∀ β, S ≤ (ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair dep s β).eval f := by
  have hmem : ∀ β : partition_block dep, β ∈ (Finset.univ : Finset (partition_block dep)).toList :=
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  unfold ultrafilter_limit_structure_reduction_valuation_roth.M
  split
  next h =>
    have := hmem hB.some
    rw [h] at this
    exact absurd this List.not_mem_nil
  next β₀ l h =>
    rw [galois_setting.append_eval_le_iff]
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
theorem eq_integer_lift (y : ι → ZMod (p ^ n)) (E : dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) :
    adjugate_matrix_from_b dep y E = shifted_basis (fun β : partition_block dep => ((y β.1.1).val : ℤ)) E := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  funext ⟨β, b⟩
  cases b
  · show E (β, false) + y β.1.1 • E (β, true) = E (β, false) + (((y β.1.1).val : ℤ) : ZMod (p ^ n)) • E (β, true)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl

theorem wt_eq (s t : partition_block dep → ℝ≥0) : wt dep (n := n) s t = sparse_weight_function n (alg_hom_rename dep) s t := rfl

variable {E : dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)} (d : enriched_data ζ κ (alg_hom_rename dep) E) (σ : ℝ)

include d in
theorem eq_dY (x : step_data_transference_main dep (ι → ZMod (p ^ n))) : step_construction ζ E σ x =
    d.holds_commutation_under_algebra_map.Y (fun β => ((x.y β.1.1).val : ℤ)) x.s x.t (x.β * σ) := by
  unfold step_construction
  rw [eq_integer_lift, wt_eq]
  rfl

theorem zero_cell (s t : partition_block dep → ℝ≥0) (c : ℝ) :
    step_construction ζ E σ ⟨0, s, t, c⟩ = d.holds_commutation_under_algebra_map.C.cell {ω | c * σ ≤ linear_map_preserves_reduction s t ω} := by
  rw [eq_dY d, ← d.holds_commutation_under_algebra_map.transition_matrix_zero_u]
  congr 1
  funext β
  simp

theorem single_cell_cell_eval_decomposition (β : partition_block dep) (α : ℝ) :
    step_construction ζ E σ (ultrafilter_limit_structure_reduction_valuation_roth.atom_2 dep β α) = d.holds_commutation_under_algebra_map.C.cell {ω | α * σ ≤ second_projection_is_family ω β} := by
  simp only [ultrafilter_limit_structure_reduction_valuation_roth.atom_2, zero_cell d, eval_single_single_eq_coord]

theorem zero_single_cell (β : partition_block dep) :
    step_construction ζ E σ ⟨0, 0, Pi.single β 1, 0⟩ = d.holds_commutation_under_algebra_map.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [zero_cell d, eval_zero_single_eq_snd, zero_mul]

variable {σ} {s : ultrafilter_limit_structure_reduction_valuation_roth} {P : sieve_parameter_conditions} (hB : Nonempty (partition_block dep)) (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hB hA in
theorem sM_eval : (ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := ι → ZMod (p ^ n))).eval (step_construction ζ E σ) = d.holds_commutation_under_algebra_map.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := cell_of_pi_le_iff d.holds_commutation_under_algebra_map.C (S := S) fun β => (measurableSet_coord_ge (B := partition_block dep) β P.A).inter (measurableSet_snd_nonneg β)
  simp only [d.holds_commutation_under_algebra_map.C.cell_inter_inf _ _ (measurableSet_coord_ge _ _) (measurableSet_snd_nonneg _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  rw [M_eval_le_iff_coordwise s _ hB]
  simp only [ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair, galois_setting.eval_inf, galois_setting.eval_atom, le_inf_iff, single_cell_cell_eval_decomposition d, zero_single_cell d, hA]

include hB hA hN hΔ
theorem s_eval : (ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := ι → ZMod (p ^ n))).eval (step_construction ζ E σ) = d.holds_commutation_under_algebra_map.computable_with_exp_bound P := by
  have measurable_set_psi_bound : MeasurableSet {ω : growth_parameters (partition_block dep) | ∃ β, P.A + P.Δ ≤ second_projection_is_family ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurableSet_coord_ge β _
  have h_meas_set : MeasurableSet {ω : growth_parameters (partition_block dep) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : step_construction ζ E σ (ultrafilter_limit_structure_reduction_valuation_roth.step_indicator_diff_orthogonal_pair_lattice_steps dep s 1 1) = d.holds_commutation_under_algebra_map.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [ultrafilter_limit_structure_reduction_valuation_roth.step_indicator_diff_orthogonal_pair_lattice_steps, zero_cell d, one_mul, hN]
    congr 1
    ext ω
    simp [linear_map_preserves_reduction]
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound, galois_setting.eval_inf, sM_eval d hB hA, main_structure_unitary_approximation_setup.computable_with_exp_bound, sieve_parameter_conditions.escape_set,
    d.holds_commutation_under_algebra_map.C.cell_inter_inf _ _ P.measurableSet_P_band_measure_sets_2 (measurable_set_psi_bound.union h_meas_set), d.holds_commutation_under_algebra_map.C.cell_additive _ _ measurable_set_psi_bound h_meas_set]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cell_union_le_iff d.holds_commutation_under_algebra_map.C fun β => measurableSet_coord_ge (B := partition_block dep) β (P.A + P.Δ)).symm)
  simp only [galois_setting.cons_eval_le_iff_free_lattice_evaluation_2, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, galois_setting.eval_atom,
    single_cell_cell_eval_decomposition d, cut, scale]

theorem sS_t_eval (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ) :
    (ultrafilter_limit_structure_reduction_valuation_roth.S dep s (.t z T θ)).eval (step_construction ζ E σ) =
      d.holds_commutation_under_algebra_map.M P ⊓ d.holds_commutation_under_algebra_map.Y (fun β => ((z β.1.1).val : ℤ)) (chi_extended (gen_set_at_j dep T)) 0
        ((gen_set_at_j dep T).card * P.A - θ * P.N) ⊔ d.holds_commutation_under_algebra_map.computable_with_exp_bound P := by
  have weight : (fun β : partition_block dep => if partition_block.fst_2 β ∈ T then (1 : ℝ≥0) else 0) = chi_extended (gen_set_at_j dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [chi_extended, gen_set_at_j, partition_block.fst_2, h]
  have scale : (count_in_set dep T * s.A - θ * s.N) * σ = (gen_set_at_j dep T).card * P.A - θ * P.N := by
    rw [eq_card, hA, hN]; ring
  simp only [ultrafilter_limit_structure_reduction_valuation_roth.S, galois_setting.eval_sup, galois_setting.eval_inf, galois_setting.eval_atom, sM_eval d hB hA, s_eval d hB hA hN hΔ, eq_dY d,
    ultrafilter_limit_structure_reduction_valuation_roth.of_target, weight, scale]

theorem sS_c_eval (ω : ι → ℝ≥0) (γ : ℝ) :
    (ultrafilter_limit_structure_reduction_valuation_roth.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (step_construction ζ E σ) =
      d.holds_commutation_under_algebra_map.M P ⊓ d.holds_commutation_under_algebra_map.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.holds_commutation_under_algebra_map.computable_with_exp_bound P := by
  simp only [ultrafilter_limit_structure_reduction_valuation_roth.S, galois_setting.eval_sup, galois_setting.eval_inf, galois_setting.eval_atom, sM_eval d hB hA, s_eval d hB hA hN hΔ, ultrafilter_limit_structure_reduction_valuation_roth.step_indicator_diff_orthogonal_pair_lattice_steps,
    zero_cell d, d.holds_commutation_under_algebra_map.transition_matrix_zero_u, partition_block.fst_2, hN, mul_assoc]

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
    module_map_teichmuller.graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.alg_closure p) (module_map_teichmuller.graded_ideal_witt_constructions.int_to_witt_vector p (probabilistic_independence_bounds.alg_closure p) y) w θ =
      module_map_teichmuller.graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.alg_closure p)
        (module_map_teichmuller.graded_ideal_witt_constructions.int_to_witt_vector p (probabilistic_independence_bounds.alg_closure p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ :=
  module_map_teichmuller.graded_ideal_witt_constructions.ideal_eq_under_truncation_agreement fun l _ =>
    module_map_teichmuller.graded_ideal_witt_constructions.truncate_teichmuller_congr (zmod_val_congruence_mod_p_pow_m (not_indep_x l) _).symm

variable (p dep) {V : Type} (N : ℝ)
theorem zmod_reduction_cell_eval_decomposition_3 (not_indep_x : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (a : move_type ι V) :
    zmod_to_submodule p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) a = zmod_to_submodule p dep N y a := by
  cases a with
  | t z T θ =>
    exact congrArg (module_map_teichmuller.graded_ideal_witt_constructions.dual_annihilator_of_submodule p dep _ N)
      (module_map_teichmuller.graded_ideal_witt_constructions.ideal_eq_under_truncation_agreement fun l _ =>
        module_map_teichmuller.graded_ideal_witt_constructions.truncate_teichmuller_congr (zmod_val_congruence_mod_p_pow_m (not_indep_x l) _))
  | c ω γ => rfl

theorem zmod_reduction_cell_eval_decomposition_4 (not_indep_x : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (x x' : galois_setting (move_type ι V)) :
    height_data_distance p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) x x' = height_data_distance p dep N y x x' := by
  have e : zmod_to_submodule p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) = zmod_to_submodule p dep N y :=
    funext (zmod_reduction_cell_eval_decomposition_3 p dep N not_indep_x y)
  rw [height_data_distance, height_data_distance, e]
end Mirror

end cell_eval_decomposition

theorem transference_principle_main : transference_struct :=
  ⟨fun d => cell_eval_decomposition.sM_eval d, fun d => cell_eval_decomposition.s_eval d, fun d => cell_eval_decomposition.sS_t_eval d,
    fun d => cell_eval_decomposition.sS_c_eval d, cell_eval_decomposition.zmod_reduction_cell_eval_decomposition_2⟩
end bounded_height_framework_2.G
