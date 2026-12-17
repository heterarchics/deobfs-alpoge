module

public import Proofs.weight_filtration_units
public import Proofs.span_closure_distance_bound

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive good_element_structure_derivation_valuation_approximation (T : ∀ l : Λ, algebraic_cocycle_data D n η l) (E : product_finite_type → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | truncation_submodule (l : Λ) {j : ℕ} (hj : j ≤ n) : good_element_structure_derivation_valuation_approximation T E ((T l).G j E) (digit_weighted_sum D n (truncated_indicator η l j) E)
  | epsilon_index : good_element_structure_derivation_valuation_approximation T E (default_weighted_sum D n η Λ E) (default_weighted_sum D n η Λ E)
  | top : good_element_structure_derivation_valuation_approximation T E (kernel_quotient_path_construction W E) (kernel_quotient_path_construction W E)
def span_set (T : ∀ l : Λ, algebraic_cocycle_data D n η l) (E : product_finite_type → ZMod (p ^ n)) : Set W.M.F := {x | ∃ y, Span (good_element_structure_derivation_valuation_approximation T E) x y}
structure valid_partition_condition_cone_pairing_decomposition (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, sieve_parameter_conditions p η l
  disjoint_spans_preserved : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_embedding η l ≤ lo η l'

variable (T : ∀ l : Λ, algebraic_cocycle_data D n η l) (E : product_finite_type → ZMod (p ^ n))
theorem g_j_in_cone (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ span_set T E := ⟨_, .gen (.truncation_submodule l hj)⟩
theorem top_mem_D : kernel_quotient_path_construction W E ∈ span_set T E := ⟨_, .gen .top⟩
theorem span_decomposition_cone_pairing_decomposition (a : Λ × Fin n → ℝ≥0) : Span (good_element_structure_derivation_valuation_approximation T E) (weighted_sum_of_functions T a E)
    (box_finset_sum Finset.univ fun q => a q • digit_weighted_sum D n (truncated_indicator η q.1 (q.2 + 1)) E) :=
  Span.box_finset_sum fun q _ => .smul _ (.gen (.truncation_submodule q.1 q.2.2))
theorem span_implies_in_radius (a : Λ × Fin n → ℝ≥0) : weighted_sum_of_functions T a E ∈ span_set T E := ⟨_, span_decomposition_cone_pairing_decomposition T E a⟩

variable [W.IsDense] {E} (hE : uniform_random_variable E)
include hE
omit T in
theorem step_map_is_measurable : stabilizer_of_fixed_point E (default_weighted_sum D n η Λ E) := (weighted_measure_well_defined fun _ => remainder_function_is_unit).eqv.holds_operator_norm_indicator_properties hE
theorem good_element_structure_derivation_valuation_approximation.holds_operator_norm_indicator_properties {T : ∀ l : Λ, algebraic_cocycle_data D n η l} {x y : W.M.F} (h : good_element_structure_derivation_valuation_approximation T E x y) : stabilizer_of_fixed_point E x := by
  cases h with
  | truncation_submodule l hj => exact ((T l).S_G_is _ hj).eqv.holds_operator_norm_indicator_properties hE
  | epsilon_index => exact step_map_is_measurable hE
  | top => exact satisfies_probabilistic_independence_bounds_2 hE.1

theorem nonneg_pairing_G_j (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : stabilizer_of_fixed_point E u) : 0 ≤ inner_product_form ((T l).G j E) u :=
  nonneg_pairing_probabilistic_independence_bounds_2 ((T l).S_G_is j hj) ((T l).g_monotone_in_gamma j j le_rfl hj) hE (hu.satisfies_loc_implies_periodic hE.1)
theorem pairing_lower_bound_G (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * kernel_weight η ≤ inner_product_form ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := le_variance_inequality (ϱ := 1) ((T l).S_G_is j hn) (by simpa using (T l).g_bounded_by_lambda_W j hn) hE.1 (f := id) hE
    (((T l).S_G_is j' hj').eqv.holds_operator_norm_indicator_properties hE) (approx_iff_eventwise.1 (instance_size_le_iff.1 ((T l).g_monotone_in_gamma j j' hj hj')) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, ((T l).S_G_dense_approximation_value j hn E hE).2] at this

variable {T} (h : valid_partition_condition_cone_pairing_decomposition p η Λ)
include h
private theorem pairing_bound_relation (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : good_element_structure_derivation_valuation_approximation T E x y) :
    inner_product_form (digit_weighted_sum D n (truncated_indicator η l j) E) y ≤ inner_product_form ((T l).G j E) x := by
  have fix := hx.holds_operator_norm_indicator_properties hE
  cases hx with
  | epsilon_index => exact (inner_product_truncated_diagonal_zero hE l.2 hj).trans_le (nonneg_pairing_G_j T hE l hj fix)
  | top => rw [inner_product_truncated_top hE (h.par l l.2) hj, dist_symm_normed_cone_structure, ((T l).S_G_dense_approximation_value j hj E hE).1]
  | @truncation_submodule l' j' hj' =>
    rcases eq_or_ne l l' with rfl | e
    · rcases le_total j j' with j_eq_j_prime | j_eq_j_prime
      · exact (inner_product_two_truncations hE (h.par l l.2) j_eq_j_prime hj').trans_le (pairing_lower_bound_G T hE l j_eq_j_prime hj')
      · rw [dist_symm_normed_cone_structure, dist_symm_normed_cone_structure ((T l).G j E)]
        exact (inner_product_two_truncations hE (h.par l l.2) j_eq_j_prime hj).trans_le (pairing_lower_bound_G T hE l j_eq_j_prime hj)
    · exact (pairing_shift_bilinear_expansion hE h.disjoint_spans_preserved l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j').trans_le (nonneg_pairing_G_j T hE l hj fix)

private theorem g_monotone_in_y {x y x' y' : W.M.F} (hx : good_element_structure_derivation_valuation_approximation T E x y) (hx' : good_element_structure_derivation_valuation_approximation T E x' y') : inner_product_form y y' ≤ inner_product_form x x' := by
  cases hx with
  | truncation_submodule l hj => exact pairing_bound_relation hE h l hj hx'
  | epsilon_index =>
    cases hx' with
    | truncation_submodule l hj => rw [dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (default_weighted_sum D n η Λ E)]; exact pairing_bound_relation hE h l hj .epsilon_index
    | epsilon_index => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | truncation_submodule l hj => rw [dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (kernel_quotient_path_construction W E)]; exact pairing_bound_relation hE h l hj .top
    | epsilon_index => exact le_rfl
    | top => exact le_rfl

variable (T) in
theorem exists_dual_optimal : ∃ h_dense_subspace, span_structure (taylor_expand_map W n E) h_dense_subspace (unit_coefficient_set D E) (good_element_structure_derivation_valuation_approximation T E) ∧
    ∀ u : W.M.F, pointwise_stabilizer u → step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (taylor_expand_map W n E) h_dense_subspace u ∧ inner_product_form (taylor_expand_map W n E) u = 0 := by
  obtain ⟨E', -, ind⟩ := exists_independent_surjective Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.indep_exists_block ind.symm
  obtain ⟨H_dominates_image, frobenius_twist_def, h_is_integral_3, step_bound_transfer, -⟩ := base_and_box_sum_properties (D := D) hE hB
  refine ⟨box_sum_with_base W n B E, ⟨H_dominates_image, unit_coefficient_set_is_dense hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => g_monotone_in_y hE h⟩, fun u hu => ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact step_bound_transfer γ hγ
  · cases hx with
    | truncation_submodule l hj => exact ⟨_, low_is_valid_measure l _, rfl⟩
    | epsilon_index => exact ⟨_, fun _ => remainder_function_is_unit, rfl⟩
    | top => exact ⟨_, fun _ => one_is_unit_mod_p, (weighted_measure_ones_equals_plain hE).symm⟩
  · cases hx with
    | truncation_submodule l hj => exact (T l).S_G_relation _ hj E hE
    | epsilon_index => exact witt_congruence_pair.id_2 _ _
    | top => exact witt_congruence_pair.id_2 _ _
  · have := orthogonal_complement_projection_zero H_dominates_image ⟨frobenius_twist_def.1, frobenius_twist_def.2.fixes_implies_periodic hE.1⟩ ⟨h_is_integral_3.1, h_is_integral_3.2.fixes_implies_periodic⟩ hu
    exact ⟨this.1, this.2.1⟩

variable (T) in
theorem cone_is_closed_cone_pairing_decomposition : convex_hull_like_set (span_set T E) :=
  let ⟨_, G, _⟩ := exists_dual_optimal T hE h
  G.span_zero_in_domain

theorem cone_element_properties_cone_pairing_decomposition {x : W.M.F} (hx : x ∈ span_set T E) : is_nonpositive_on_special_set x ∧ stabilizer_of_fixed_point E x := by
  obtain ⟨y, hx⟩ := hx
  obtain ⟨_, G, inv⟩ := exists_dual_optimal T hE h
  refine ⟨?_, hx.span_source_in_set (config_range_nonempty_closed E).1 fun _ _ hS => hS.holds_operator_norm_indicator_properties hE⟩
  obtain ⟨γ, hγ, rfl⟩ := G.span_target_in_B hx
  simpa using (G.span_relation_implies hx).phi_satisfies_property G.H_dominates_image (G.step_bound_transfer _ (G.span_target_in_B hx)) ((weighted_measure_well_defined hγ).phi_satisfies_property E hE) inv 0

variable (T)
theorem pairing_G_formula (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    inner_product_form ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * kernel_weight η else 0 := by
  obtain ⟨_, G, -⟩ := exists_dual_optimal T hE h
  rw [G.span_distance_equality (.gen (.truncation_submodule l hj)) (.gen (.truncation_submodule l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with j_eq_j_prime | j_eq_j_prime
    · rw [inner_product_two_truncations hE (h.par l l.2) j_eq_j_prime hj', min_eq_left j_eq_j_prime]
    · rw [dist_symm_normed_cone_structure, inner_product_two_truncations hE (h.par l l.2) j_eq_j_prime hj, min_eq_right j_eq_j_prime]
  · exact pairing_shift_bilinear_expansion hE h.disjoint_spans_preserved l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j'
theorem sum_G_n_equals_W_E : box_finset_sum Finset.univ (fun l => (T l).G n E) ⊞₂ default_weighted_sum D n η Λ E = kernel_quotient_path_construction W E := by
  obtain ⟨_, G, -⟩ := exists_dual_optimal T hE h
  refine G.span_source_uniqueness ?_ (.gen .top)
  rw [← sum_decomposition_equals_total (D := D) hE h.disjoint_spans_preserved]
  exact .box (Span.box_finset_sum fun l _ => .gen (.truncation_submodule l le_rfl)) (.gen .epsilon_index)

theorem main_construction_membership (a : Λ × Fin n → ℝ≥0) : witt_congruence_pair (taylor_expand_map W n E) (weighted_sum_of_functions T a E)
    (digit_weighted_sum D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • interval_indicator_probabilistic_independence_bounds_2 η q.1 else 0) E) := by
  obtain ⟨_, G, -⟩ := exists_dual_optimal T hE h
  have := G.span_relation_implies (span_decomposition_cone_pairing_decomposition T E a)
  simp only [← smul_linear_cone_pairing_decomposition hE (low_is_valid_measure _ _)] at this
  rw [additive_map_sum_decomposition hE _ (γ := fun q : Λ × Fin n => a q • truncated_indicator η q.1 (q.2 + 1)) fun q i =>
    (low_is_valid_measure _ _ i).smul (a q)] at this
  convert this using 3 with i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, truncated_indicator, Nat.lt_succ_iff, smul_ite, _root_.smul_zero]

private theorem generator_scaled_in_set (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) : a q • (T q.1).G (q.2 + 1) E ∈ span_set T E :=
  (cone_is_closed_cone_pairing_decomposition T hE h).smul _ _ (g_j_in_cone T E q.1 q.2.2)
theorem construction_additive (a b : Λ × Fin n → ℝ≥0) : weighted_sum_of_functions T (a + b) E = weighted_sum_of_functions T a E ⊞₂ weighted_sum_of_functions T b E := by
  rw [weighted_sum_of_functions, weighted_sum_of_functions, weighted_sum_of_functions,
    ← (cone_is_closed_cone_pairing_decomposition T hE h).finsum_distrib (fun q _ => generator_scaled_in_set T hE h a q) fun q _ => generator_scaled_in_set T hE h b q]
  exact finsum_congr_probabilistic_independence_bounds fun q _ => (midpoint_smul_add _ _ _).symm
theorem fst_divisor_height_single {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    weighted_sum_of_functions T a E = a q • (T q.1).G (q.2 + 1) E :=
  (cone_is_closed_cone_pairing_decomposition T hE h).finsum_single_eq (Finset.mem_univ q) (generator_scaled_in_set T hE h a q) fun q' _ e => by
    rw [ha q' e, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]
theorem weighted_sum_bilinear_form {z : W.M.F} (hz : z ∈ span_set T E) (a : Λ × Fin n → ℝ≥0) :
    inner_product_form z (weighted_sum_of_functions T a E) = ∑ l, ∑ j, a (l, j) * inner_product_form z ((T l).G (j + 1) E) := by
  rw [weighted_sum_of_functions, (cone_is_closed_cone_pairing_decomposition T hE h).pair_finsum_distrib hz fun q _ => generator_scaled_in_set T hE h a q, Fintype.sum_prod_type]
  simp only [bregman_smul_right]
theorem pairing_of_two_constructions (a b : Λ × Fin n → ℝ≥0) : inner_product_form (weighted_sum_of_functions T a E) (weighted_sum_of_functions T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * kernel_weight η := by
  rw [dist_symm_normed_cone_structure, weighted_sum_bilinear_form T hE h (span_implies_in_radius T E b)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dist_symm_normed_cone_structure, weighted_sum_bilinear_form T hE h (g_j_in_cone T E l j.2), Finset.sum_eq_single l (fun l' _ e => Finset.sum_eq_zero
    fun j' _ => by rw [pairing_G_formula T hE h l l' j.2 j'.2, ite_eq_right e.symm, mul_zero]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [pairing_G_formula T hE h l l j.2 j'.2, ite_eq_left rfl, Nat.succ_min_succ]
  push_cast
  ring
theorem pairing_with_reference_element (a : Λ × Fin n → ℝ≥0) :
    inner_product_form (weighted_sum_of_functions T a E) (kernel_quotient_path_construction W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * kernel_weight η := by
  rw [dist_symm_normed_cone_structure, weighted_sum_bilinear_form T hE h (top_mem_D T E)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [((T l).S_G_dense_approximation_value _ j.2 E hE).1]
  push_cast
  ring

omit hE in
theorem construction_is_equivalence (a : Λ × Fin n → ℝ≥0) : eqv_and_measurable_structure (weighted_sum_of_functions T a) where
  eqv g E hE := by
    rw [weighted_sum_of_functions, smul_finsum_x]
    exact finsum_congr_probabilistic_independence_bounds fun q _ => by rw [smul_comm, ((T q.1).S_G_is _ q.2.2).eqv g E hE]
  phi_satisfies_property E hE := (cone_element_properties_cone_pairing_decomposition hE h (span_implies_in_radius T E a)).1

omit [W.IsDense] hE h
theorem zero_in_span (E : product_finite_type → ZMod (p ^ n)) : weighted_sum_of_functions T 0 E = 0 := finsum_eq_zero_of_all_zero_probabilistic_independence_bounds fun _ _ => normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2 _
theorem negative_part_smul (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : product_finite_type → ZMod (p ^ n)) : weighted_sum_of_functions T (t • a) E = t • weighted_sum_of_functions T a E := by
  rw [weighted_sum_of_functions, weighted_sum_of_functions, finsum_smul_distrib_probabilistic_independence_bounds]
  exact finsum_congr_probabilistic_independence_bounds fun q _ => mul_smul _ _ _
theorem construction_unit_invariance (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : uniform_random_variable E) :
    weighted_sum_of_functions T a (fun ω => β * E ω) = weighted_sum_of_functions T a E :=
  finsum_congr_probabilistic_independence_bounds fun q _ => by rw [(T q.1).S_G_unit_scaling_invariant _ q.2.2 β E hE]
theorem construction_congruence (a : Λ × Fin n → ℝ≥0) {E E' : product_finite_type → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    weighted_sum_of_functions T a E = weighted_sum_of_functions T a E' :=
  finsum_congr_probabilistic_independence_bounds fun q _ => by
    rcases eq_or_ne (a q) 0 with h0 | h0
    · rw [h0, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]
    · rw [(T q.1).cocycle_well_defined _ q.2.2 E E' (e q.1 q.2 h0)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition
