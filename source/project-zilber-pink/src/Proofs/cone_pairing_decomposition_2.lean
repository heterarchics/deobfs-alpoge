module

public import Proofs.weight_function_kernel
public import Proofs.span_valuation_inequalities

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (span_structure orthogonal_positive_inner_product_zero Span finset_sum_eq_zero_of_all_zero delta_approx_iff_pointwise iff_not_succ)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (scalar_mul_diameter)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Span
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Span (span_of_finset_pairwise)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Span
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive field_data (T : ∀ l : Λ, algebraic_cocycle_data D n η l) (E : saturation_set → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | cons_vector (l : Λ) {j : ℕ} (hj : j ≤ n) : field_data T E ((T l).G j E) (digit_weighted_sum D n (truncated_weight_function_cone_pairing_decomposition η l j) E)
  | def_complement_element : field_data T E (complement_weight_element D n η Λ E) (complement_weight_element D n η Λ E)
  | top : field_data T E (gamma_condition W E) (gamma_condition W E)
def span_membership_set (T : ∀ l : Λ, algebraic_cocycle_data D n η l) (E : saturation_set → ZMod (p ^ n)) : Set W.M.F :=
  {x | ∃ y, Span (field_data T E) x y}
structure valid_partition_condition_cone_pairing_decomposition (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, valid_params_probabilistic_independence_bounds p η l
  disjoint_spans_preserved : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_expand η l ≤ lo η l'

variable (T : ∀ l : Λ, algebraic_cocycle_data D n η l) (E : saturation_set → ZMod (p ^ n))
theorem g_j_in_cone (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ span_membership_set T E := ⟨_, .gen (.cons_vector l hj)⟩
theorem W_E_in_cone : gamma_condition W E ∈ span_membership_set T E := ⟨_, .gen .top⟩
theorem weighted_sum_in_span_cone_pairing_decomposition (a : Λ × Fin n → ℝ≥0) : Span (field_data T E) (weighted_sum_from_family T a E)
    (span_of_finset_pairwise Finset.univ fun q => a q • digit_weighted_sum D n (truncated_weight_function_cone_pairing_decomposition η q.1 (q.2 + 1)) E) :=
  Span.span_of_finset_pairwise fun q _ => .smul _ (.gen (.cons_vector q.1 q.2.isLt))
theorem weighted_sum_in (a : Λ × Fin n → ℝ≥0) : weighted_sum_from_family T a E ∈ span_membership_set T E := ⟨_, weighted_sum_in_span_cone_pairing_decomposition T E a⟩
variable [W.IsDense] {E} (hE : proper_analytic_action_data E)
include hE
omit T in
theorem tower_step_measurable : stabilizer_of_coloring E (complement_weight_element D n η Λ E) :=
  (weight_family_is_admissible fun _ => indicator_satisfies_property_p).eqv.span_implies hE
theorem field_data.span_implies {T : ∀ l : Λ, algebraic_cocycle_data D n η l} {x y : W.M.F} (h : field_data T E x y) : stabilizer_of_coloring E x := by
  cases h
  exacts [((T _).G_satisfies_property _ ‹_›).eqv.span_implies hE, tower_step_measurable hE, W_Z_satisfies_predicate hE.1]
theorem nonneg_inner_product (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : stabilizer_of_coloring E u) :
    0 ≤ fin_sum_inclusion ((T l).G j E) u :=
  nonneg_pairing_probabilistic_independence_bounds_3 ((T l).G_satisfies_property j hj) ((T l).G_monotone_in_A j j le_rfl hj) hE (hu.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hE.1)
theorem g_j_distance_lower_bound (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * log_ratio_expr η ≤ fin_sum_inclusion ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := quadratic_bound_via_local_section ((T l).G_satisfies_property j hn) (ϱ := 1) (by simpa using (T l).g_bounded_by_scaled_W j hn) hE.1
    (f := id) hE (((T l).G_satisfies_property j' hj').eqv.span_implies hE)
    (delta_approx_iff_pointwise.1 (iff_not_succ.1 ((T l).G_monotone_in_A j j' hj hj')) E hE)
  simpa [((T l).inner_product_top_with_g_formula j hn E hE).2] using this
variable {T} (h : valid_partition_condition_cone_pairing_decomposition p η Λ)
include h
private theorem relation_distance_inequality (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : field_data T E x y) :
    fin_sum_inclusion (digit_weighted_sum D n (truncated_weight_function_cone_pairing_decomposition η l j) E) y ≤ fin_sum_inclusion ((T l).G j E) x := by
  have fix := field_data.span_implies hE hx
  have hl := h.par l l.2
  cases hx with
  | @cons_vector l' j' hj' =>
    by_cases e : l = l'
    · subst e
      rcases le_total j j' with j_eq_j_prime | j_eq_j_prime
      · exact (inner_product_between_weighted_elements_at_levels_j_jprime hE hl j_eq_j_prime hj').trans_le (g_j_distance_lower_bound T hE l j_eq_j_prime hj')
      · simpa only [hermitian_trace_form_symmetric] using (inner_product_between_weighted_elements_at_levels_j_jprime hE hl j_eq_j_prime hj).trans_le (g_j_distance_lower_bound T hE l j_eq_j_prime hj)
    · exact (cross_level_inner_product_zero hE h.disjoint_spans_preserved l.2 l'.2 (e <| Subtype.ext ·) hj j').trans_le
        (nonneg_inner_product T hE l hj fix)
  | def_complement_element => exact (inner_product_with_total_is_zero hE l.2 hj).trans_le (nonneg_inner_product T hE l hj fix)
  | top => rw [inner_product_truncated_with_top hE hl hj, hermitian_trace_form_symmetric, ((T l).inner_product_top_with_g_formula j hj E hE).1]
private theorem g_measure_monotone {x y x' y' : W.M.F} (hx : field_data T E x y) (hx' : field_data T E x' y') :
    fin_sum_inclusion y y' ≤ fin_sum_inclusion x x' := by
  cases hx with
  | cons_vector l hj => exact relation_distance_inequality hE h l hj hx'
  | def_complement_element => cases hx' with
    | cons_vector l hj => simpa only [hermitian_trace_form_symmetric] using relation_distance_inequality hE h l hj .def_complement_element
    | _ => exact le_rfl
  | top => cases hx' with
    | cons_vector l hj => simpa only [hermitian_trace_form_symmetric] using relation_distance_inequality hE h l hj .top
    | _ => exact le_rfl
variable (T) in
theorem g_operator_surjectivity : ∃ h_dense_subspace, span_structure (weighted_sum_construction_probabilistic_independence_bounds W n E) h_dense_subspace (polynomial_span_set D E) (field_data T E) ∧
    ∀ u : W.M.F, global_stabilizer u → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (weighted_sum_construction_probabilistic_independence_bounds W n E) h_dense_subspace u ∧ fin_sum_inclusion (weighted_sum_construction_probabilistic_independence_bounds W n E) u = 0 := by
  obtain ⟨_, _, ind⟩ := integer_module_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.dep_surjective_index ind.symm
  obtain ⟨weight_inverse_exists, ⟨h_log_cubed_2, j_invariant_formula_sigma_embedding_derivations⟩, ⟨domination_bound, h_nhd_mem⟩, transitive_via, -⟩ := main_decomposition_properties (D := D) hE hB
  refine ⟨_, ⟨weight_inverse_exists, span_is_submodule hE, fun _ ⟨γ, hγ, e⟩ => e ▸ transitive_via γ hγ, fun x y hx => ?_,
    fun x y hx => ?_, fun _ _ _ _ => g_measure_monotone hE h⟩,
    fun u hu => (orthogonal_positive_inner_product_zero weight_inverse_exists ⟨h_log_cubed_2, j_invariant_formula_sigma_embedding_derivations.field_ext_property_implies hE.1⟩ ⟨domination_bound, h_nhd_mem.field_ext_property_implies⟩ hu).imp_right And.left⟩ <;>
    cases hx
  exacts [⟨_, fun i => low_preserves_property _ _ i, rfl⟩, ⟨_, fun _ => indicator_satisfies_property_p, rfl⟩,
    ⟨_, fun _ => one_is_unit_mod_p, (unit_weight_recovers_W hE).symm⟩, (T _).g_satisfies_truncated_pairing _ ‹_› E hE, .identity_2 _ _, .identity_2 _ _]
variable (T) in
theorem is_cone_pairing_decomposition : convex_hull_like_set (span_membership_set T E) :=
  let ⟨_, hG, _⟩ := g_operator_surjectivity T hE h
  hG.span_left_total_subsingleton
theorem membership_conditions {x : W.M.F} (hx : x ∈ span_membership_set T E) : is_nonpositive_on_special_set x ∧ stabilizer_of_coloring E x := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨_, hG, hk⟩ := g_operator_surjectivity T hE h
  obtain ⟨γ, hγ, rfl⟩ := hG.span_second_in_B hy
  refine ⟨?_, hy.span_member_in_closed_set (fixed_set_of_cocycle_nonempty_closed E).1 fun _ _ => field_data.span_implies hE⟩
  simpa using witt_congruence_pair.valid_implies_well_formed hG.weight_inverse_exists (hG.transitive_via _ (hG.span_second_in_B hy)) (hG.span_implies_approximation_span_relation_properties hy)
    ((weight_family_is_admissible hγ).valid_implies_well_formed E hE) hk 0
variable (T)
theorem up_map_distance_exact (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    fin_sum_inclusion ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * log_ratio_expr η else 0 := by
  obtain ⟨_, hG, -⟩ := g_operator_surjectivity T hE h
  have hl := h.par l l.2
  rw [hG.span_valuation_equality (.gen (.cons_vector l hj)) (.gen (.cons_vector l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with j_eq_j_prime | j_eq_j_prime
    · rw [inner_product_between_weighted_elements_at_levels_j_jprime hE hl j_eq_j_prime hj', min_eq_left j_eq_j_prime]
    · rw [hermitian_trace_form_symmetric, inner_product_between_weighted_elements_at_levels_j_jprime hE hl j_eq_j_prime hj, min_eq_right j_eq_j_prime]
  · exact cross_level_inner_product_zero hE h.disjoint_spans_preserved l.2 l'.2 (e <| Subtype.ext ·) hj j'
theorem sup_decomposition_of_W :
    span_of_finset_pairwise Finset.univ (fun l => (T l).G n E) ⊞₂ complement_weight_element D n η Λ E = gamma_condition W E := by
  obtain ⟨_, hG, -⟩ := g_operator_surjectivity T hE h
  have s := (Span.span_of_finset_pairwise (S := field_data T E) (s := .univ) fun l _ => .gen (.cons_vector l le_rfl)).box (.gen .def_complement_element)
  rw [sup_of_levels_equals_total hE h.disjoint_spans_preserved] at s
  exact hG.span_left_cancel s (.gen .top)
theorem satisfies_cone_pairing_decomposition_3 (a : Λ × Fin n → ℝ≥0) : witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W n E) (weighted_sum_from_family T a E)
    (digit_weighted_sum D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • interval_indicator_probabilistic_independence_bounds_3 η q.1 else 0) E) := by
  obtain ⟨_, hG, -⟩ := g_operator_surjectivity T hE h
  convert hG.span_implies_approximation_span_relation_properties (weighted_sum_in_span_cone_pairing_decomposition T E a) using 1
  rw [finite_sum_congruence_scaled_grid_lattice_3 fun q _ => (evaluation_smul_cone_pairing_decomposition hE (low_preserves_property q.1 (q.2 + 1)) (a q)).symm,
    evaluation_finite_sum_cone_pairing_decomposition (γ := fun q => a q • truncated_weight_function_cone_pairing_decomposition η q.1 (q.2 + 1)) hE _
      fun q i => (low_preserves_property _ _ i).smul (a q)]
  congr with i : 1
  simp [Finset.sum_apply, truncated_weight_function_cone_pairing_decomposition, Nat.lt_add_one_iff, smul_ite]
private theorem scaled_generator_in (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) :
    a q • (T q.1).G (q.2 + 1) E ∈ span_membership_set T E :=
  ⟨_, .smul _ (.gen (.cons_vector q.1 q.2.isLt))⟩
theorem additive_cone_pairing_decomposition (a b : Λ × Fin n → ℝ≥0) :
    weighted_sum_from_family T (a + b) E = weighted_sum_from_family T a E ⊞₂ weighted_sum_from_family T b E := by
  simp only [weighted_sum_from_family, Pi.add_apply, ← op_smul_add]
  exact (is_cone_pairing_decomposition T hE h).finset_sum_distributes_over_binary_op (fun q _ => scaled_generator_in T hE h a q) fun q _ => scaled_generator_in T hE h b q
theorem single_support_cone_pairing_decomposition {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    weighted_sum_from_family T a E = a q • (T q.1).G (q.2 + 1) E :=
  (is_cone_pairing_decomposition T hE h).finprod_single (Finset.mem_univ q) (scaled_generator_in T hE h a q)
    fun q' _ e => by rw [ha q' e, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
theorem distance_to_expansion {z : W.M.F} (hz : z ∈ span_membership_set T E) (a : Λ × Fin n → ℝ≥0) :
    fin_sum_inclusion z (weighted_sum_from_family T a E) = ∑ l, ∑ j, a (l, j) * fin_sum_inclusion z ((T l).G (j + 1) E) := by
  simp only [weighted_sum_from_family, (is_cone_pairing_decomposition T hE h).pairing_finset_sum hz fun q _ => scaled_generator_in T hE h a q, inner_smul_right_normed_cone_structure]
  exact Fintype.sum_prod_type _
private theorem distance_to_generator_formula (l : Λ) (j' : Fin n) (a : Λ × Fin n → ℝ≥0) :
    fin_sum_inclusion (weighted_sum_from_family T a E) ((T l).G (j' + 1) E) =
      ∑ j : Fin n, (a (l, j) : ℝ) * ((min (j : ℕ) j' + 1 : ℕ) * log_ratio_expr η) := by
  rw [hermitian_trace_form_symmetric, distance_to_expansion T hE h (g_j_in_cone T E l j'.isLt), Finset.sum_eq_single l
    (fun l' _ e => Finset.sum_eq_zero fun j _ => by simp [up_map_distance_exact T hE h l l' _ j.isLt, Ne.symm e])
    (by simp)]
  simp [up_map_distance_exact T hE h l l j'.isLt (Fin.isLt _), min_add_add_right, min_comm]
theorem distance_between_elements (a b : Λ × Fin n → ℝ≥0) : fin_sum_inclusion (weighted_sum_from_family T a E) (weighted_sum_from_family T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * log_ratio_expr η := by
  simp only [distance_to_expansion T hE h (weighted_sum_in T E a), distance_to_generator_formula T hE h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem distance_to_W_expansion (a : Λ × Fin n → ℝ≥0) :
    fin_sum_inclusion (weighted_sum_from_family T a E) (gamma_condition W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * log_ratio_expr η := by
  simp [hermitian_trace_form_symmetric _ (gamma_condition W E), distance_to_expansion T hE h (W_E_in_cone T E), ((T _).inner_product_top_with_g_formula _ (Fin.isLt _) E hE).1,
    mul_assoc]
omit hE in
theorem transform_nonneg_output (a : Λ × Fin n → ℝ≥0) : eqv_and_measurable_structure (weighted_sum_from_family T a) := by
  refine ⟨fun g E' h_k_exists_3 => ?_, fun E' h_k_exists_3 => (membership_conditions h_k_exists_3 h (weighted_sum_in T E' a)).1⟩
  simp only [weighted_sum_from_family, smul_finite_sum, smul_comm g, ((T _).G_satisfies_property _ (Fin.isLt _)).eqv g E' h_k_exists_3]
omit [W.IsDense] hE h
theorem transform_zero_vanishes (E : saturation_set → ZMod (p ^ n)) : weighted_sum_from_family T 0 E = 0 :=
  finset_sum_eq_zero_of_all_zero fun _ _ => normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3 _
theorem transform_smul_linear (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : saturation_set → ZMod (p ^ n)) :
    weighted_sum_from_family T (t • a) E = t • weighted_sum_from_family T a E :=
  (scalar_mul_diameter _ _ _).trans (finite_sum_congruence_scaled_grid_lattice_3 fun q _ => (mul_smul t (a q) _).symm) |>.symm
theorem transform_unit_mult_invariant (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : proper_analytic_action_data E) :
    weighted_sum_from_family T a (fun ω => β * E ω) = weighted_sum_from_family T a E :=
  finite_sum_congruence_scaled_grid_lattice_3 fun q _ => by rw [(T q.1).g_invariant_under_unit_scaling _ q.2.isLt β E hE]
theorem transform_congruence_invariant (a : Λ × Fin n → ℝ≥0) {E E' : saturation_set → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    weighted_sum_from_family T a E = weighted_sum_from_family T a E' :=
  finite_sum_congruence_scaled_grid_lattice_3 fun q _ => by
    by_cases hq : a q = 0
    · simp [hq]
    · rw [(T q.1).cocycle_well_defined _ q.2.isLt E E' (e q.1 q.2 hq)]
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition
