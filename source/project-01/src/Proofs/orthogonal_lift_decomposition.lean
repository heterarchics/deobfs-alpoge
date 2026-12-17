module

public import Proofs.empty_module_11
public import Proofs.orthogonality_sum_bounds
public import Proofs.teichmuller_lift_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j}

theorem finsum_pair {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (u : ℕ → X) :
    box_finset_sum ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  have perm := Finset.toList_insert (a := 0) (s := ({1} : Finset ℕ)) (by simp)
  rw [Finset.toList_singleton] at perm
  rcases List.perm_pair.1 perm with e | e <;> simp [box_finset_sum, e, add2_comm]
abbrev two_point_finsupp_orthogonal_lift_decomposition (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)
private theorem two_point_finsupp_eval (ϱ : ℝ≥0) (i : ℕ) : two_point_finsupp_orthogonal_lift_decomposition ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := by
  rcases i with _ | _ | i <;> simp
abbrev matrix_det_factorization (g : transfer_structure_congruence p j) (s : OnePoint (ZMod p)) : finsupp_zmod_p p := one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g 0)) (reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g 1)) s
abbrev map_to_w_mf (q y : reduction_structure_residue_map_module_structure W (j + 1)) (g : transfer_structure_congruence p j) : OnePoint (ZMod p) → W.M.F := approximation_step_frobenius_approximation_convergence q y (lift_to_zmod_p_pow (adjugate_matrix_from_b g 0)) (lift_to_zmod_p_pow (adjugate_matrix_from_b g 1))
theorem lifted_element_nonzero (g : transfer_structure_congruence p j) (s) : matrix_det_factorization g s ≠ 0 := transformed_vector_nonzero (finite_product_ghost_components g) s
theorem eventually_approximation_probabilistic_independence_bounds.closure_subset_range {g : transfer_structure_congruence p j} {β} {u : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) : u ∈ closure_approximable_set G g := subset_closure ⟨β, hu⟩

variable [W.IsDense] (O : valuation_lift_structure D η l G) (h : sieve_parameter_conditions p η l) (hG : good_basis_data D η l j G)
abbrev V' (g : transfer_structure_congruence p j) : O.T.N.F := O.G' (adjugate_matrix_from_b g 0) ⊞₂ O.G' (adjugate_matrix_from_b g 1)
abbrev common_fixed_set (g : transfer_structure_congruence p j) : O.T.N.F → Prop := common_orthogonal (O.G' (adjugate_matrix_from_b g 0)) (O.low_on_finite_set g 0) (O.G' (adjugate_matrix_from_b g 1)) (O.low_on_finite_set g 1)
include h hG
theorem equivalence_up_j_plus_one : Eqv (G.up (j + 1)) := (hG.G_up_n_properties h j.le_succ).1.eqv
theorem computable_binary_composition_computable_function_closure_5 (g : transfer_structure_congruence p j) : paired_orthogonality (O.G' (adjugate_matrix_from_b g 0)) (O.low_on_finite_set g 0) (O.G' (adjugate_matrix_from_b g 1)) (O.low_on_finite_set g 1) :=
  ⟨(O.g_i_relation_and_vanishing h hG g 0).1, (O.g_i_relation_and_vanishing h hG g 1).1,
    ((O.g_i_relation_and_vanishing h hG g 0).1.step_decomposition_iff _).1 ((O.g_i_relation_and_vanishing h hG g 0).2 _ (frame_element_satisfies_relation (equivalence_up_j_plus_one h hG) g)).1⟩
theorem condition_holds_for_zf (g : transfer_structure_congruence p j) {γ} (hγ : measurable_bdd_above_condition p γ) {d : finsupp_zmod_p p} (hd : d ≠ 0) : common_fixed_set O g (O.Z.F γ d) :=
  ⟨((O.g_i_relation_and_vanishing h hG g 0).1.step_decomposition_iff _).1 (O.orbit_filtration_orthogonality h hG hγ g 0 hd).1,
    ((O.g_i_relation_and_vanishing h hG g 1).1.step_decomposition_iff _).1 (O.orbit_filtration_orthogonality h hG hγ g 1 hd).1⟩
theorem condition_holds_for {y : W.M.F} (hy : independent_of_all p j y) : common_fixed_set O 1 (O.subring_of_pairs y) :=
  ⟨((O.g_i_relation_and_vanishing h hG 1 0).1.step_decomposition_iff _).1 ((O.g_i_relation_and_vanishing h hG 1 0).2 _ (independent_of_all.sqrt_2 hy 0)).1,
    ((O.g_i_relation_and_vanishing h hG 1 1).1.step_decomposition_iff _).1 ((O.g_i_relation_and_vanishing h hG 1 1).2 _ (independent_of_all.sqrt_2 hy 1)).1⟩
theorem lift_at_zero (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.lift_one_zero_succ h hG).smul h hG ϱ
private theorem V_prime_equals (g : transfer_structure_congruence p j) : V' O g = O.subring_of_pairs (mf_from_group_finset G g {0, 1}) := by
  rw [mf_from_group_finset, finsum_pair]
  exact (map_preserves_dist_and_structure h hG O.T (eventually_approximation_probabilistic_independence_bounds.closure_subset_range ((O.lift_one_zero_succ h hG).lift_finsupp_single h hG g 0))
    (eventually_approximation_probabilistic_independence_bounds.closure_subset_range ((O.lift_one_zero_succ h hG).lift_finsupp_single h hG g 1))).2.1.symm
theorem V_prime_squared (g : transfer_structure_congruence p j) : hermitian_norm (V' O g) ^ 2 = 2 * (j * eval_option_pl_u η) := by
  have one : ∀ i, hermitian_norm (O.G' (adjugate_matrix_from_b g i)) ^ 2 = j * eval_option_pl_u η := fun i => by
    have mem := eventually_approximation_probabilistic_independence_bounds.closure_subset_range ((O.lift_one_zero_succ h hG).lift_finsupp_single h hG g i)
    rw [← dist_self_eq_norm_sq, (map_preserves_dist_and_structure h hG O.T mem mem).2.2, (O.lift_one_zero_succ h hG).inner_prod_lift _ (module_property_holds g i), NNReal.coe_one, one_mul]
  rw [norm_add_sq_2, one, one, ((O.g_i_relation_and_vanishing h hG g 0).2 _ (frame_element_satisfies_relation (equivalence_up_j_plus_one h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : reduction_structure_residue_map_module_structure W (j + 1)}
theorem lift_decomposition_two_cocycles (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (g : transfer_structure_congruence p j) (s) : eventually_approximation_probabilistic_independence_bounds G g (two_point_finsupp_orthogonal_lift_decomposition ϱ) (map_to_w_mf q q' g s) ∧
    O.subring_of_pairs (map_to_w_mf q q' g s) = O.Z.F γ (matrix_det_factorization g s) ⊞₂ O.Z.F γ' (matrix_det_factorization g (one_point_inversion s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', f⟩ := exists_related_frame g s
  have m := hq.lift_finsupp_single h hG g' 0
  have m' := hq'.lift_finsupp_single h hG g' 1
  have ind := finite_product_ghost_components g'
  rw [map_to_w_mf, approximation_step_frobenius_approximation_convergence, ← f.line, ← f.lift_swap_eq]
  refine ⟨(m.box h hG m').congr h hG (span_equal_implies_map_equal h hG g' g _ _ f.span ϱ _ _ (two_point_finsupp_eval ϱ) (two_point_finsupp_eval ϱ)), ?_⟩
  rw [valuation_lift_structure.subring_of_pairs, (map_preserves_dist_and_structure h hG O.T (eventually_approximation_probabilistic_independence_bounds.closure_subset_range m) (eventually_approximation_probabilistic_independence_bounds.closure_subset_range m')).2.1]
  refine (congrArg₂ _ (hq.lift_eval_nonzero h hG (ind.ne_zero 0)) (hq'.lift_eval_nonzero h hG (ind.ne_zero 1))).trans ?_
  refine ((computable_binary_composition_computable_function_closure_5 O h hG g').shift_rearrange (condition_holds_for_zf O h hG g' hq.invariant_extends_to_all_levels (ind.ne_zero 0))
    (condition_holds_for_zf O h hG g' hq'.invariant_extends_to_all_levels (ind.ne_zero 1)) ϱ).trans ?_
  rw [V_prime_equals O h hG, ← span_equality_implies_G_equality h hG g' g _ _ f.span, ← V_prime_equals O h hG, matrix_det_factorization, matrix_det_factorization, ← f.reduce_mod_p_eq_eval, ← f.h_cross_relation]
  rfl
theorem lift_decomposition_single_cocycle (hq : O.Lift ϱ γ q) (g : transfer_structure_congruence p j) (s) :
    eventually_approximation_probabilistic_independence_bounds G g (two_point_finsupp_orthogonal_lift_decomposition ϱ) (map_to_w_mf q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.subring_of_pairs (map_to_w_mf q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (matrix_det_factorization g s) ⊞₂ ϱ • V' O g := by
  simpa only [B_F_zero _ (lifted_element_nonzero g _), infop_zero_right] using lift_decomposition_two_cocycles h hG hq (lift_at_zero O h hG ϱ) g s
abbrev chi_extended (O : valuation_lift_structure D η l G) (γ : ℝ → ℝ≥0) (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := map_fiber_function p C fun v => O.Z.F γ (matrix_det_factorization g v)
theorem finset_sum_zf_in_target (hγ : measurable_bdd_above_condition p γ) (g : transfer_structure_congruence p j) (C) (s) : common_fixed_set O g (chi_extended O γ g C s) :=
  (computable_binary_composition_computable_function_closure_5 O h hG g).common_orthogonal_sum (fun v _ => condition_holds_for_zf O h hG g hγ (lifted_element_nonzero g v)) s
theorem lift_finset_sum_evaluation (hq : O.Lift ϱ γ q) (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p))) (s) :
    map_fiber_function p C (map_to_w_mf q (fun E => ϱ • G.up (j + 1) E) g) s ∈ closure_approximable_set G g ∧
    O.subring_of_pairs (map_fiber_function p C (map_to_w_mf q (fun E => ϱ • G.up (j + 1) E) g) s) =
      chi_extended O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (lift_decomposition_single_cocycle h hG hq g v).1
  refine ⟨eventually_approximation_probabilistic_independence_bounds.closure_subset_range (eventually_approximation_probabilistic_independence_bounds.ef h hG C mem s), (lift_finset_card_scaling h hG O.T C mem s).trans ?_⟩
  rw [sum_congr_left C s fun v _ => (lift_decomposition_single_cocycle h hG hq g v).2]
  exact (computable_binary_composition_computable_function_closure_5 O h hG g).sum_shift_by_pair (fun v _ => condition_holds_for_zf O h hG g hq.invariant_extends_to_all_levels (lifted_element_nonzero g v)) ϱ s
theorem split (hq : O.Lift ϱ γ q) (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, independent_of_all p j (y v)) (s) :
    map_fiber_function p C (fun v => map_to_w_mf q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      map_fiber_function p C (map_to_w_mf q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ map_fiber_function p C y s := by
  have T := computable_binary_composition_computable_function_closure_5 O h hG 1
  have max_valuation := fun v => (lift_decomposition_single_cocycle h hG hq 1 v).1
  have my := fun v ratio_le_sum_cross => base_case_box_relation_zero h hG 1 (hy v ratio_le_sum_cross)
  have h_box_height_bound := fun v ratio_le_sum_cross => (max_valuation v).box h hG (my v ratio_le_sum_cross)
  have local_system_index_fintype := fun v => condition_holds_for_zf O h hG 1 hq.invariant_extends_to_all_levels (lifted_element_nonzero (1 : transfer_structure_congruence p j) v)
  have span_decomposition_modular := fun v ratio_le_sum_cross => condition_holds_for O h hG (hy v ratio_le_sum_cross)
  obtain ⟨mem, def_X⟩ := lift_finset_sum_evaluation h hG hq 1 C s
  have mem' := eventually_approximation_probabilistic_independence_bounds.closure_subset_range (eventually_approximation_probabilistic_independence_bounds.ef h hG C my s)
  have label : ∀ v ∈ C, O.subring_of_pairs (map_to_w_mf q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      O.Z.F γ (matrix_det_factorization (1 : transfer_structure_congruence p j) v) ⊞₂ O.subring_of_pairs (y v) ⊞₂ ϱ • V' O 1 := fun v ratio_le_sum_cross => by
    rw [valuation_lift_structure.subring_of_pairs, (map_preserves_dist_and_structure h hG O.T (eventually_approximation_probabilistic_independence_bounds.closure_subset_range (max_valuation v)) (eventually_approximation_probabilistic_independence_bounds.closure_subset_range (my v ratio_le_sum_cross))).2.1, add2_comm,
      add2_comm (O.Z.F γ _), T.shift_assoc (span_decomposition_modular v ratio_le_sum_cross) (local_system_index_fintype v)]
    exact congrArg _ (lift_decomposition_single_cocycle h hG hq 1 v).2
  refine dist_eq_zero.1 ((map_preserves_dist_and_structure h hG O.T (eventually_approximation_probabilistic_independence_bounds.closure_subset_range (eventually_approximation_probabilistic_independence_bounds.ef h hG C h_box_height_bound s))
    ((range_is_closed_set h hG 1).1.box _ mem _ mem')).1.symm.trans (dist_eq_zero.2 ?_))
  rw [lift_finset_card_scaling h hG O.T C h_box_height_bound s, sum_congr_left C s label, T.sum_shift_by_pair (fun v ratio_le_sum_cross => T.common_orthogonal_add (local_system_index_fintype v) (span_decomposition_modular v ratio_le_sum_cross)),
    (O.Z.split_over_sum (finite_product_ghost_components 1) hq.invariant_extends_to_all_levels C _ (fun v ratio_le_sum_cross => O.mapped_elem_has_nonzero_measure h hG (hy v ratio_le_sum_cross)) s).1,
    (map_preserves_dist_and_structure h hG O.T mem mem').2.1, lift_finset_card_scaling h hG O.T C my s, add2_comm (O.T.subring_of_pairs.to_module_map (map_fiber_function p C _ s)),
    add2_comm (map_fiber_function p C _ s),
    T.shift_assoc (T.common_orthogonal_sum span_decomposition_modular s) (finset_sum_zf_in_target h hG hq.invariant_extends_to_all_levels 1 C s)]
  exact congrArg _ def_X.symm
private theorem norm_squared_decomposition {g : transfer_structure_congruence p j} {u : W.M.F} (mem : u ∈ closure_approximable_set G g) {x : O.T.N.F} {c : ℝ≥0}
    (e : O.subring_of_pairs u = x ⊞₂ c • V' O g) (hx : common_fixed_set O g x) (greedy_orthogonal_outside : ∀ i, reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b g i) ≠ 0 → inner_product_def x (O.G' (adjugate_matrix_from_b g i)) = 0) :
    hermitian_norm u ^ 2 = 2 * c ^ 2 * (j * eval_option_pl_u η) + hermitian_norm x ^ 2 := by
  rw [← dist_self_eq_norm_sq, ← (map_preserves_dist_and_structure h hG O.T mem mem).2.2, dist_self_eq_norm_sq, ← valuation_lift_structure.subring_of_pairs, e, norm_add_sq_2, bregman_smul_right,
    (computable_binary_composition_computable_function_closure_5 O h hG g).quadratic_form_and_relation hx.1, greedy_orthogonal_outside 0 ((finite_product_ghost_components g).ne_zero 0), greedy_orthogonal_outside 1 ((finite_product_ghost_components g).ne_zero 1), gauss_valuation_smul, mul_pow,
    V_prime_squared O h hG]
  ring
private theorem zf_orthogonal_to_gprime (hγ : measurable_bdd_above_condition p γ) {d : finsupp_zmod_p p} (hd : d ≠ 0) {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) :
    inner_product_def (O.Z.F γ d) (O.G' a) = 0 := (dist_symm_normed_cone_structure _ _).trans (((O.nonzero_elem_has_nonzero_measure h hG ha).invariant_extends_to_all_levels hγ).1 _ hd)
theorem pythagorean_norm_identity (hq : O.Lift ϱ γ q) (g : transfer_structure_congruence p j) (s) :
    hermitian_norm (map_to_w_mf q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 = 2 * ϱ ^ 2 * (j * eval_option_pl_u η) + hermitian_norm (O.Z.F γ (matrix_det_factorization g s)) ^ 2 :=
  norm_squared_decomposition h hG (eventually_approximation_probabilistic_independence_bounds.closure_subset_range (lift_decomposition_single_cocycle h hG hq g s).1) (lift_decomposition_single_cocycle h hG hq g s).2
    (condition_holds_for_zf O h hG g hq.invariant_extends_to_all_levels (lifted_element_nonzero g s)) fun _ => zf_orthogonal_to_gprime h hG hq.invariant_extends_to_all_levels (lifted_element_nonzero g s)
theorem lift_finset_norm_squared_formula (hq : O.Lift ϱ γ q) (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p))) (s) :
    hermitian_norm (map_fiber_function p C (map_to_w_mf q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * eval_option_pl_u η) + hermitian_norm (chi_extended O γ g C s) ^ 2 := by
  obtain ⟨mem, def_X⟩ := lift_finset_sum_evaluation h hG hq g C s
  exact_mod_cast norm_squared_decomposition h hG mem def_X (finset_sum_zf_in_target h hG hq.invariant_extends_to_all_levels g C s) fun i hi =>
    eval_sum_zero_on_orthogonal (O.g_i_relation_and_vanishing h hG g i).1 (fun v _ => ⟨zf_orthogonal_to_gprime h hG hq.invariant_extends_to_all_levels (lifted_element_nonzero g v) hi,
      (dist_symm_normed_cone_structure _ _).trans (O.orbit_filtration_orthogonality h hG hq.invariant_extends_to_all_levels g i (lifted_element_nonzero g v)).2⟩) s
theorem lift_finset_distance_identity (hq : O.Lift ϱ γ q) (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (map_fiber_function p C (map_to_w_mf q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • map_to_w_mf q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (chi_extended O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (matrix_det_factorization g s)) := by
  obtain ⟨mem, def_X⟩ := lift_finset_sum_evaluation h hG hq g C s
  obtain ⟨mem', label⟩ := lift_decomposition_single_cocycle h hG hq g s
  rw [← (map_preserves_dist_and_structure h hG O.T mem (eventually_approximation_probabilistic_independence_bounds.closure_subset_range (mem'.smul h hG _))).1, O.T.limit_map_preserves_smul, ← valuation_lift_structure.subring_of_pairs, ← valuation_lift_structure.subring_of_pairs, def_X, label,
    smul_sup_2 _ (O.Z.F γ _), smul_smul, ← O.Z.F_nnreal_smul hq.invariant_extends_to_all_levels _ (lifted_element_nonzero g s)]
  exact (computable_binary_composition_computable_function_closure_5 O h hG g).shift_isometry (finset_sum_zf_in_target h hG hq.invariant_extends_to_all_levels g C s)
    (condition_holds_for_zf O h hG g (hq.invariant_extends_to_all_levels.smul _) (lifted_element_nonzero g s)) _

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
