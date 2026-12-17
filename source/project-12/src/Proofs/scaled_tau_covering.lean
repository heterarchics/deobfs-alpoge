module

public import Proofs.geodesic_valuation_bound
public import Proofs.bounded_vector_construction
import Proofs.adjugate_partial_update

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions adjugate_partial_update

def scaled_tau_function (R : ultrafilter_growth_data) (τ : Fin 7 → ℝ≥0) : solution_structure_valuation_derivation_core R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.fst_2 * R.J i
  | (_, true) => R.log_J_squared

variable {R : ultrafilter_growth_data} {τ : Fin 7 → ℝ≥0} {Z : solution_structure_valuation_derivation_core R.n → indexed_integer_family_abbrev} {y : main_hypothesis_structure_valuation_geometric_conditions_2 integer_sequences}

private theorem scaled_tau_properties (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : solution_structure_valuation_derivation_core R.n) :
    R.sequence_growth_bounds (scaled_tau_function R τ α) ∧ R.S_bound (scaled_tau_function R τ α) = matrix_selector (fun β => τ β.fst_2) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [and_of_scaled_J (hτ β.fst_2).1 (hτ β.fst_2).2, and_of_adjugate_partial_update]

theorem exists_weighted_cover (R : ultrafilter_growth_data) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z, R.indexed_family_independence Z (scaled_tau_function R τ) := by
  obtain ⟨Z, morphism_evaluation_at_points, -⟩ := ultrafilter_growth_data.exists_independent_family_with_extension_property (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (scaled_tau_properties hτ α).1
  exact ⟨Z, morphism_evaluation_at_points⟩

theorem integer_valued_predicate (hτ : ∀ l, 0 < τ l) (y : main_hypothesis_structure_valuation_geometric_conditions_2 ℤ) : good_sequence_properties R τ fun l => (y l : integer_sequences) := by
  refine fun l => ⟨ultrafilter_growth_data.const_ultrafilter_limit_independence _, ?_⟩
  exact (ultrafilter_growth_data.limit_of_eventually_constant (log_abs_int_over_J_tendsto_zero (y l))).trans_lt (hτ l)

theorem at_zero_holds (hτ : ∀ l, 0 < τ l) : good_sequence_properties R τ 0 := integer_valued_predicate hτ 0

private theorem pairing_preserves_covering (hy : good_sequence_properties R τ y) {V : solution_structure_valuation_derivation_core R.n → indexed_integer_family_abbrev} (h : R.indexed_family_independence V (scaled_tau_function R τ)) (β : partition_block R.n) :
    R.indexed_family_independence (row_update_decay.eval_succ_poly (β, false) (β, true) (y β.fst_2) V) (scaled_tau_function R τ) :=
  row_update_decay.decay_preserved_under_row_update h (by simp) (eventually_J_abs_u_exp_le_exp_tJ (log_abs_u_over_J_tendsto_limit_adjugate_partial_update_2 (hy β.fst_2).1) (hy β.fst_2).2)

theorem addition_preserves_covering (h : R.indexed_family_independence Z (scaled_tau_function R τ)) (hy : good_sequence_properties R τ y) : R.indexed_family_independence (step_update y Z) (scaled_tau_function R τ) :=
  induction_on_update (P := fun V => R.indexed_family_independence V (scaled_tau_function R τ)) h fun _ β hV => pairing_preserves_covering hy hV β

theorem opaque_predicate_preserved_under_addition {E} (h : R.zmod_equidistribution_main Z E) : R.zmod_equidistribution_main (step_update y Z) fun p => step_update (project_x p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := entropy_asymptotic_bounds.transfer_relation_via_surjective_hom h (Z' := step_update y Z) (fun p => adjugate_matrix_additive_endomorphism (project_x p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => step_additive_hom_surjective _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [adjugate_matrix_additive_endomorphism, step_update, project_x]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)

def weighted_pair_construction (Z : solution_structure_valuation_derivation_core R.n → indexed_integer_family_abbrev) (y : main_hypothesis_structure_valuation_geometric_conditions_2 integer_sequences) (s t : partition_block R.n → ℝ≥0) : W.X := W.K (step_update y Z) (wt s t)

def tau_weighted_element (τ : Fin 7 → ℝ≥0) (Z : solution_structure_valuation_derivation_core R.n → indexed_integer_family_abbrev) (y : main_hypothesis_structure_valuation_geometric_conditions_2 integer_sequences) : W.X := weighted_pair_construction W Z y (fun β => τ β.fst_2) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.indexed_family_independence Z (scaled_tau_function R τ)) (hy : good_sequence_properties R τ y)
include hn hτ h

section
include hy

theorem pair_additive (s s' t t' : partition_block R.n → ℝ≥0) : weighted_pair_construction W Z y (s + s') (t + t') = weighted_pair_construction W Z y s t ⊞ weighted_pair_construction W Z y s' t' := by
  rw [weighted_pair_construction, wt_additive_transference_main, W.tocone_framework.K_additive (.is_good_family_intro (addition_preserves_covering h hy)), weighted_pair_construction, weighted_pair_construction]

theorem homogeneity_of_valuation_sum (ξ : ℝ≥0) (s t : partition_block R.n → ℝ≥0) : weighted_pair_construction W Z y (ξ • s) (ξ • t) = ξ • weighted_pair_construction W Z y s t := by
  rw [weighted_pair_construction, wt_smul_transference_main, W.tocone_framework.K_smul (.is_good_family_intro (addition_preserves_covering h hy)), weighted_pair_construction]

theorem pair_eq_zero_iff {s t : partition_block R.n → ℝ≥0} : weighted_pair_construction W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← wt_eq_zero_iff_transference_main hn]
  refine ⟨K_vanishes_without_solution W.tocone_framework (.is_good_family_intro (addition_preserves_covering h hy)), fun e => ?_⟩
  rw [weighted_pair_construction, e, W.tocone_framework.K_zero_eq_zero (.is_good_family_intro (addition_preserves_covering h hy))]

theorem pair_independent_of_Z_when_dominated {s t : partition_block R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.fst_2 = 0) : weighted_pair_construction W Z y s t = weighted_pair_construction W Z 0 s t := by
  rw [weighted_pair_construction, weighted_pair_construction, zero_eq_id]
  refine (induction_on_update (P := fun V => R.indexed_family_independence V (scaled_tau_function R τ) ∧ W.K V (wt s t) = W.K Z (wt s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨pairing_preserves_covering hy hV β, ?_⟩).2
  rw [← e, row_update_decay.eval_succ_poly]
  rcases hst β with le | zero
  · have size := (pairing_preserves_covering hy hV β).implies_pointwise (β, false)
    rw [row_update_decay.eval_succ_poly, Function.update_self] at size
    have := W.K_update_invariance V (β, false) (β, true) 1 (y β.fst_2) (wt s t) (by simp) (cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro hV).1 hV.independence_implies
      (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) (hy β.fst_2).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [wt_false_case hn, wt_true_case hn] using monotone_in_time _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem derivative_of_valuation_sum (s t : partition_block R.n → ℝ≥0) : W.D (weighted_pair_construction W Z y s t) = inner_product_form (weighted_pair_construction W Z y s t) (tau_weighted_element W τ Z y) := by
  rw [tau_weighted_element, weighted_pair_construction, weighted_pair_construction, wt_as hn (fun β => τ β.fst_2) 0]
  refine W.depth_equals_distance hn (addition_preserves_covering h hy) _ (fun α => (scaled_tau_properties hτ α).2.symm) fun α j hj => .inl ?_
  rw [wt_as hn]
  exact ite_eq_right hj.ne'

theorem cross_pairing_vanishes (s t : partition_block R.n → ℝ≥0) : inner_product_form (weighted_pair_construction W Z y s 0) (weighted_pair_construction W Z y 0 t) = 0 := by
  rw [weighted_pair_construction, weighted_pair_construction, W.tocone_framework.K_inner_product_formula (.is_good_family_intro (addition_preserves_covering h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem top_element_at_depth_one {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hd : 𝔭.depth R = 1) : W.tocone_framework.Top 𝔭 (tau_weighted_element W τ Z y) := by
  let e : partition_block R.n ↪ solution_structure_valuation_derivation_core R.n := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have flat_case_split := cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro (addition_preserves_covering h hy)
  have off : ∀ p, p.1 ∉ Set.range e → wt (fun β => τ β.fst_2) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [tau_weighted_element, weighted_pair_construction, W.K_embedding_invariance _ e _ flat_case_split.1 flat_case_split.2 off, wt_as hn]
  exact W.constructed_element_is_top hn h_intro_var_4 hd ((addition_preserves_covering h hy).comp e) (to_fin_conversion hn) (t := fun β => τ β.fst_2)
    fun β => ⟨(hτ β.fst_2).1, (scaled_tau_properties hτ (β, false)).2.symm⟩

omit hτ in
theorem tower_valuation_pairing {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < 𝔭.depth R) (s s' t t' : partition_block R.n → ℝ≥0) :
    W.tocone_framework.dense_subspace_structure 𝔭 (weighted_pair_construction W Z y s t) (weighted_pair_construction W Z y s' t') :=
  W.tocone_framework.geodesic_direction_property h_intro_var_4 (.is_good_family_intro (addition_preserves_covering h hy))
    (W.p_adic_property_univ hn h_intro_var_4 hd _ _ (addition_preserves_covering h hy) fun _ => trivial) _ _

theorem valuation_equality_at_fin {u : ℕ → ℕ} (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < (place_type_measure_minkowski_constructions.fin u).depth R)
    (h2 : 2 * (place_type_measure_minkowski_constructions.fin u).depth R < τ 6) (e : y 6 = subfield_x u) {s : partition_block R.n → ℝ≥0}
    (hs : ∀ β, s β = if partition_block.fst_2 β = 6 then 1 else 0) :
    W.ν (.fin u) (weighted_pair_construction W Z y s 0) = W.ν (.fin u) (weighted_pair_construction W Z 0 s 0) := by
  have small : R.choice_admissibility (Z (none, true)) := by simpa using scalar_mul_preserves_adjugate_partial_update (h.implies_pointwise (none, true)) 1
  have indep := independence_of_distinct_coordinates h (α := (none, false)) (γ := (none, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.measure_invariant_under_addition hu hd (o := to_fin_conversion hn none) rfl (h.implies_pointwise (none, false))
    (h2.trans_eq (scaled_tau_properties hτ (none, false)).2.symm) (h.1 (none, true)) indep small
  rw [weighted_pair_construction, weighted_pair_construction, zero_eq_id, wt_indicator_none hn hs, W.tocone_framework.kernel_single_coordinate_decompose (.is_good_family_intro (addition_preserves_covering h hy)),
    W.tocone_framework.kernel_single_coordinate_decompose (.is_good_family_intro h)]
  rw [← e] at this
  exact this

end

theorem nu_independent_of_y_at_depth_one (hs : W.tocone_framework.scale_params) {u : ℕ → ℕ} (hu : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R) (hd : (place_type_measure_minkowski_constructions.inf u).depth R = 1)
    (y : main_hypothesis_structure_valuation_geometric_conditions_2 ℤ) : W.ν (.inf u) (tau_weighted_element W τ Z fun l => (y l : integer_sequences)) = W.ν (.inf u) (tau_weighted_element W τ Z 0) := by
  have hy := integer_valued_predicate (R := R) (fun l => (hτ l).1) y
  rw [tau_weighted_element, tau_weighted_element, weighted_pair_construction, weighted_pair_construction, zero_eq_id]
  set w := wt (fun β : partition_block R.n => τ β.fst_2) 0 with hw
  refine (induction_on_update (P := fun V => R.indexed_family_independence V (scaled_tau_function R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨pairing_preserves_covering hy hV β, ?_⟩).2
  have one := W.nu_invariant_y_independence hn hs hu hd (to_fin_conversion hn β) (hV.implies_pointwise (β, false)) (hτ β.fst_2).1
    (scaled_tau_properties hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y β.fst_2 * ·))
    (independence_of_distinct_coordinates hV (γ := (β, true)) (by simp) (y β.fst_2)) (scalar_mul_preserves_adjugate_partial_update (hV.implies_pointwise (β, true)) _)
  have all := W.tocone_framework.update_K_distance_squared_bound hu (W.p_adic_property_univ hn hu (hd ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (pairing_preserves_covering hy hV β) w (wt_false_case hn _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, row_update_decay.eval_succ_poly]
  simpa using all

end entropy_decomposition_determinant.module_map_teichmuller
