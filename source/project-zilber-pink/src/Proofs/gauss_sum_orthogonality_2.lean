module

public import Proofs.empty_module_11
public import Proofs.orthogonal_lift_decomposition_2
public import Proofs.teichmuller_map_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j}

theorem finsum_pair_eq_add {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (u : ℕ → X) :
    span_of_finset_pairwise ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  rw [show span_of_finset_pairwise ({0, 1} : Finset ℕ) u =
      span_of_finset_pairwise {0, 1} fun i => if i ∈ ({0, 1} : Finset ℕ) then u i else 0 by
    unfold span_of_finset_pairwise; congr 1; exact List.map_congr_left fun i hi => by simp [Finset.mem_toList.1 hi],
    digit_extraction_teichmuller_units.finsum_subset_pair_eq_add (by decide) subset_rfl fun i hi => by simp [hi]]
  simp

abbrev finsupp_single_zero_one (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)

abbrev evaluate_group_homomorphism_at_point (g : transfer_structure_congruence p j) (s : OnePoint (ZMod p)) : finsupp_zmod_p p := one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 0)) (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 1)) s

abbrev scaled_grid_construction (q y : divisibility_structure W (j + 1)) (g : transfer_structure_congruence p j) : OnePoint (ZMod p) → W.M.F :=
  scaled_ker_projection q y (lift_to_zmod_p_pow (apply_group_element_at_index g 0)) (lift_to_zmod_p_pow (apply_group_element_at_index g 1))

theorem group_homomorphism_evaluation_nonzero (g : transfer_structure_congruence p j) (s) : evaluate_group_homomorphism_at_point g s ≠ 0 := nonzero_orthogonal_lift_decomposition (independence_of_family_from_finset g) s

theorem eventually_approximation_probabilistic_independence_bounds.closure_subset_2 {g : transfer_structure_congruence p j} {β} {u : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) : u ∈ closure_approximable_set G g :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.eventually_approximation_probabilistic_independence_bounds.lift_zero_mem hu

variable [W.IsDense] (O : valuation_lift_structure D η l G) (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)

abbrev V' (g : transfer_structure_congruence p j) : O.T.N.F := O.G' (apply_group_element_at_index g 0) ⊞₂ O.G' (apply_group_element_at_index g 1)

abbrev common_eigenspace_of_embedding (g : transfer_structure_congruence p j) : O.T.N.F → Prop :=
  combined_hypotheses_zeta_frobenius_hypotheses_2 (O.G' (apply_group_element_at_index g 0)) (O.low_truncation_spectral_lift_constructions g 0) (O.G' (apply_group_element_at_index g 1)) (O.low_truncation_spectral_lift_constructions g 1)

include h hG

theorem equiv_up_j_plus_one : Eqv (G.up (j + 1)) := (good_function_structure_probabilistic_independence_bounds.G_up_properties h hG (n := j + 1) (Nat.le_succ j)).1.eqv

theorem iterate_R_ge_two (g : transfer_structure_congruence p j) : paired_relation_structure (O.G' (apply_group_element_at_index g 0)) (O.low_truncation_spectral_lift_constructions g 0) (O.G' (apply_group_element_at_index g 1)) (O.low_truncation_spectral_lift_constructions g 1) :=
  ⟨O.relation_G_prime_and h hG g 0, O.relation_G_prime_and h hG g 1,
    (O.relation_G_prime_and h hG g 0).witness_equivalence_under_condition.1 ((O.relation_and_orthogonality_of_G_prime h hG g 0).2 _ (equivalence_class_membership (equiv_up_j_plus_one h hG) g)).1⟩

theorem admissibility_of_Z_F (g : transfer_structure_congruence p j) {γ} (hγ : measurable_bdd_above_on_Ico p γ) {d : finsupp_zmod_p p} (hd : d ≠ 0) :
    common_eigenspace_of_embedding O g (O.Z.F γ d) :=
  ⟨(O.relation_G_prime_and h hG g 0).witness_equivalence_under_condition.1 (O.valuation_zero_on_filtration h hG hγ g 0 hd).1,
    (O.relation_G_prime_and h hG g 1).witness_equivalence_under_condition.1 (O.valuation_zero_on_filtration h hG hγ g 1 hd).1⟩

theorem admissibility_of {y : W.M.F} (hy : independent_of_all p j y) : common_eigenspace_of_embedding O 1 (O.to_onnf_abbrev y) :=
  ⟨(O.relation_G_prime_and h hG 1 0).witness_equivalence_under_condition.1 ((O.relation_and_orthogonality_of_G_prime h hG 1 0).2 y (independent_of_all.identity_lift_in_equivalence_class hy 0)).1,
    (O.relation_G_prime_and h hG 1 1).witness_equivalence_under_condition.1 ((O.relation_and_orthogonality_of_G_prime h hG 1 1).2 y (independent_of_all.identity_lift_in_equivalence_class hy 1)).1⟩

theorem lift_zero_scalar (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := O.lift_zero_scalar h hG ϱ

theorem V_prime_squared_identity (g : transfer_structure_congruence p j) : p_adic_norm_formula (V' O g) ^ 2 = 2 * (j * log_ratio_expr η) := by
  rw [V', normed_smul_metric_space.norm_sq_expansion, ← normed_smul_metric_space.norm_sq_eq_sq_norm, ← normed_smul_metric_space.norm_sq_eq_sq_norm, O.g_prime_self_inner_product h hG g 0, O.g_prime_self_inner_product h hG g 1]
  change _ + 2 * fin_sum_inclusion (O.G' (apply_group_element_at_index g 0)) (O.to_onnf_abbrev _) = _
  rw [((O.relation_and_orthogonality_of_G_prime h hG g 0).2 _ (equivalence_class_membership (equiv_up_j_plus_one h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : divisibility_structure W (j + 1)}

abbrev Z_F_family (O : valuation_lift_structure D η l G) (γ : ℝ → ℝ≥0) (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := fibonacci_map_zmod_p p C fun v => O.Z.F γ (evaluate_group_homomorphism_at_point g v)

theorem Z_F_family_admissible (hγ : measurable_bdd_above_on_Ico p γ) (g : transfer_structure_congruence p j) (C) (s) : common_eigenspace_of_embedding O g (Z_F_family O γ g C s) :=
  (iterate_R_ge_two O h hG g).paired_relation_at (fun v _ => admissibility_of_Z_F O h hG g hγ (group_homomorphism_evaluation_nonzero g v)) s

private theorem norm_squared_with_V_prime (g : transfer_structure_congruence p j) {x : O.T.N.F} (hx : common_eigenspace_of_embedding O g x)
    (hi : ∀ i, fin_sum_inclusion x (O.G' (apply_group_element_at_index g i)) = 0) (c : ℝ≥0) :
    p_adic_norm_formula (x ⊞₂ c • V' O g) ^ 2 = 2 * c ^ 2 * (j * log_ratio_expr η) + p_adic_norm_formula x ^ 2 := by
  rw [normed_smul_metric_space.norm_sq_expansion, norm_smul_nnreal, mul_pow, V_prime_squared_identity O h hG g, inner_smul_right_normed_cone_structure,
    (iterate_R_ge_two O h hG g).weight_additive_on_sum hx.1, hi 0, hi 1]
  ring

variable (hq : O.Lift ϱ γ q)
include hq

private theorem Z_F_orthogonal_to_G_prime (g : transfer_structure_congruence p j) (i : ℕ) (s) : fin_sum_inclusion (O.Z.F γ (evaluate_group_homomorphism_at_point g s)) (O.G' (apply_group_element_at_index g i)) = 0 := by
  have k := O.valuation_zero_on_filtration h hG hq.is_orthogonal_to_span_generalized g i (group_homomorphism_evaluation_nonzero g s)
  have e : fin_sum_inclusion _ (O.G' (apply_group_element_at_index g i)) + fin_sum_inclusion _ (O.low_truncation_spectral_lift_constructions g i) = 0 := (O.relation_G_prime_and h hG g i).witness_equivalence_under_condition.1 k.1
  rw [hermitian_trace_form_symmetric _ (O.low_truncation_spectral_lift_constructions g i), k.2] at e; linarith

theorem lift_decomposition_orthogonal_lift_decomposition (hq' : O.Lift ϱ γ' q') (g : transfer_structure_congruence p j) (s) :
    eventually_approximation_probabilistic_independence_bounds G g (finsupp_single_zero_one ϱ) (scaled_grid_construction q q' g s) ∧
    O.to_onnf_abbrev (scaled_grid_construction q q' g s) = O.Z.F γ (evaluate_group_homomorphism_at_point g s) ⊞₂ O.Z.F γ' (evaluate_group_homomorphism_at_point g (one_point_swap_infinity_and_zero s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', hg'⟩ := exists_compatible_lift_orthogonal_lift_decomposition g s
  have almost_every : scaled_grid_construction q q' g s = q (lift_to_zmod_p_pow (apply_group_element_at_index g' 0)) ⊞₂ q' (lift_to_zmod_p_pow (apply_group_element_at_index g' 1)) := by
    simp only [scaled_grid_construction, scaled_ker_projection, hg'.line, hg'.lift_swap_eq]
  have hd₀ : reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g' 0) ≠ 0 := hg'.reduce_mod_p_eq_eval ▸ group_homomorphism_evaluation_nonzero g s
  have hd₁ : reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g' 1) ≠ 0 := hg'.h_cross_relation ▸ group_homomorphism_evaluation_nonzero g (one_point_swap_infinity_and_zero s)
  have h_u0_le_u := hq.lift_eval_on_single h hG g' 0
  have hu₁ := hq'.lift_eval_on_single h hG g' 1
  have hw : ∀ i, finsupp_single_zero_one ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  refine ⟨almost_every ▸ entropy_decomposition_determinant.probabilistic_independence_bounds.eventually_approximation_probabilistic_independence_bounds.congr h hG (entropy_decomposition_determinant.probabilistic_independence_bounds.eventually_approximation_probabilistic_independence_bounds.box h hG h_u0_le_u hu₁)
    (lift_eq_of_span_eq h hG g' g {0, 1} {0, 1} hg'.span ϱ _ _ hw hw), ?_⟩
  rw [almost_every, O.O_map_add h hG h_u0_le_u.lift_zero_mem hu₁.lift_zero_mem, hq.lift_eval_on_atom h hG hd₀, hq'.lift_eval_on_atom h hG hd₁,
    (iterate_R_ge_two O h hG g').shift_rearrangement (admissibility_of_Z_F O h hG g' hq.is_orthogonal_to_span_generalized hd₀) (admissibility_of_Z_F O h hG g' hq'.is_orthogonal_to_span_generalized hd₁),
    hg'.reduce_mod_p_eq_eval, hg'.h_cross_relation]
  congr 2
  simp only [V']
  rw [← O.O_map_add h hG (valuation_lift_structure.G_up_lift h hG g' 0).lift_zero_mem (valuation_lift_structure.G_up_lift h hG g' 1).lift_zero_mem,
    ← O.O_map_add h hG (valuation_lift_structure.G_up_lift h hG g 0).lift_zero_mem (valuation_lift_structure.G_up_lift h hG g 1).lift_zero_mem,
    hg'.line, hg'.lift_swap_eq]
  have key := Le.entropy_scalar_mult (equiv_up_j_plus_one h hG) (equiv_up_j_plus_one h hG)
    (good_function_structure_probabilistic_independence_bounds.G_up_properties h hG (n := j + 1) (Nat.le_succ j)).2.1
  induction s using OnePoint.rec with
  | infty => simp only [one_point_linear_combo, one_point_swap_combo]; rw [op_commutativity]
  | coe s =>
    simp only [one_point_linear_combo, one_point_swap_combo]
    simpa only [nsmul_eq_mul] using congrArg O.to_onnf_abbrev (key s.val (teichmuller_pair_is_unit g))

theorem lift_decomposition_zero_param (g : transfer_structure_congruence p j) (s) :
    eventually_approximation_probabilistic_independence_bounds G g (finsupp_single_zero_one ϱ) (scaled_grid_construction q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.to_onnf_abbrev (scaled_grid_construction q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (evaluate_group_homomorphism_at_point g s) ⊞₂ ϱ • V' O g := by
  have key := lift_decomposition_orthogonal_lift_decomposition h hG hq (O.lift_zero_scalar h hG ϱ) g s
  rwa [B_F_zero_is_zero O.Z (group_homomorphism_evaluation_nonzero g _), op_zero_right] at key

theorem lifted_sum_decomposition (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p))) (s) :
    fibonacci_map_zmod_p p C (scaled_grid_construction q (fun E => ϱ • G.up (j + 1) E) g) s ∈ closure_approximable_set G g ∧
    O.to_onnf_abbrev (fibonacci_map_zmod_p p C (scaled_grid_construction q (fun E => ϱ • G.up (j + 1) E) g) s) =
      Z_F_family O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (lift_decomposition_zero_param h hG hq g v).1
  refine ⟨(entropy_decomposition_determinant.probabilistic_independence_bounds.eventually_approximation_probabilistic_independence_bounds.box_sum_over_finite_set h hG C mem s).lift_zero_mem, ?_⟩
  show O.T.to_onnf_abbrev.to_module_map (fibonacci_map_zmod_p p C _ s) = _
  rw [lift_finset_sum_decomposition h hG O.T C mem s, sum_map_congruence C s (fun v _ => (lift_decomposition_zero_param h hG hq g v).2)]
  exact (iterate_R_ge_two O h hG g).sum_shift_scales_by_cardinality (fun v _ => admissibility_of_Z_F O h hG g hq.is_orthogonal_to_span_generalized (group_homomorphism_evaluation_nonzero g v)) _ s

theorem split (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, independent_of_all p j (y v)) (s) :
    fibonacci_map_zmod_p p C (fun v => scaled_grid_construction q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      fibonacci_map_zmod_p p C (scaled_grid_construction q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ fibonacci_map_zmod_p p C y s := by
  have T := iterate_R_ge_two O h hG 1
  have local_system_index_fintype := fun v => admissibility_of_Z_F O h hG 1 hq.is_orthogonal_to_span_generalized (group_homomorphism_evaluation_nonzero (1 : transfer_structure_congruence p j) v)
  have period_domain_implies_product_expansion := fun v boolean_component_weight => admissibility_of O h hG (hy v boolean_component_weight)
  have max_bound_bounded_arithmetic_instances_3_2 := fun v (_ : v ∈ C) => (lift_decomposition_zero_param h hG hq 1 v).1
  have my := fun v boolean_component_weight => zero_weight_in_box h hG 1 (hy v boolean_component_weight)
  have h_box_height_bound := fun v boolean_component_weight => eventually_approximation_probabilistic_independence_bounds.box h hG (max_bound_bounded_arithmetic_instances_3_2 v boolean_component_weight) (my v boolean_component_weight)
  have e : ∀ v ∈ C, O.to_onnf_abbrev (scaled_grid_construction q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      (O.Z.F γ (evaluate_group_homomorphism_at_point 1 v) ⊞₂ O.to_onnf_abbrev (y v)) ⊞₂ ϱ • V' O 1 := fun v boolean_component_weight => by
    rw [O.O_map_add h hG (max_bound_bounded_arithmetic_instances_3_2 v boolean_component_weight).lift_zero_mem (my v boolean_component_weight).lift_zero_mem, (lift_decomposition_zero_param h hG hq 1 v).2,
      op_commutativity _ (O.to_onnf_abbrev (y v)), ← T.shift_associativity (period_domain_implies_product_expansion v boolean_component_weight) (local_system_index_fintype v), op_commutativity (O.to_onnf_abbrev (y v))]
  have fx := eventually_approximation_probabilistic_independence_bounds.box_sum_over_finite_set h hG C max_bound_bounded_arithmetic_instances_3_2 s
  have successor_x := eventually_approximation_probabilistic_independence_bounds.box_sum_over_finite_set h hG C my s
  refine O.O_injective h hG (eventually_approximation_probabilistic_independence_bounds.box_sum_over_finite_set h hG C h_box_height_bound s).lift_zero_mem (eventually_approximation_probabilistic_independence_bounds.box h hG fx successor_x).lift_zero_mem ?_
  rw [O.O_map_add h hG fx.lift_zero_mem successor_x.lift_zero_mem, (lifted_sum_decomposition h hG hq 1 C s).2]
  change O.T.to_onnf_abbrev.to_module_map _ = _ ⊞₂ O.T.to_onnf_abbrev.to_module_map _
  rw [lift_finset_sum_decomposition h hG O.T C h_box_height_bound s, lift_finset_sum_decomposition h hG O.T C my s, sum_map_congruence C s e]
  show _ = _ ⊞₂ fibonacci_map_zmod_p p C (fun v => O.to_onnf_abbrev (y v)) s
  rw [T.sum_shift_scales_by_cardinality (z := fun v => O.Z.F γ (evaluate_group_homomorphism_at_point 1 v) ⊞₂ O.to_onnf_abbrev (y v))
      (fun v boolean_component_weight => T.relation_closed_under_addition (local_system_index_fintype v) (period_domain_implies_product_expansion v boolean_component_weight)),
    (O.Z.convolution_split_over_finset (independence_of_family_from_finset 1) hq.is_orthogonal_to_span_generalized C _ (fun v boolean_component_weight => O.Z_property_of_transformed h hG (hy v boolean_component_weight)) s).1]
  exact ((congrArg (· ⊞₂ _) (op_commutativity _ _)).trans
    (T.shift_associativity (T.paired_relation_at period_domain_implies_product_expansion s) (Z_F_family_admissible h hG hq.is_orthogonal_to_span_generalized 1 C s) _)).trans (op_commutativity _ _)

theorem lifted_element_norm_squared (g : transfer_structure_congruence p j) (s) :
    p_adic_norm_formula (scaled_grid_construction q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 =
      2 * ϱ ^ 2 * (j * log_ratio_expr η) + p_adic_norm_formula (O.Z.F γ (evaluate_group_homomorphism_at_point g s)) ^ 2 := by
  rw [← O.quadratic_form_invariant_under_O, (lift_decomposition_zero_param h hG hq g s).2]
  exact norm_squared_with_V_prime h hG g (admissibility_of_Z_F O h hG g hq.is_orthogonal_to_span_generalized (group_homomorphism_evaluation_nonzero g s))
    (Z_F_orthogonal_to_G_prime h hG hq g · s) ϱ

theorem lifted_sum_norm_squared (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p))) (s) :
    p_adic_norm_formula (fibonacci_map_zmod_p p C (scaled_grid_construction q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * log_ratio_expr η) + p_adic_norm_formula (Z_F_family O γ g C s) ^ 2 := by
  rw [← O.quadratic_form_invariant_under_O, (lifted_sum_decomposition h hG hq g C s).2, norm_squared_with_V_prime h hG g (Z_F_family_admissible h hG hq.is_orthogonal_to_span_generalized g C s) fun i =>
    weight_vanishes_on_shifted_sum (O.relation_G_prime_and h hG g i) (fun v _ =>
      ⟨Z_F_orthogonal_to_G_prime h hG hq g i v, (hermitian_trace_form_symmetric _ _).trans (O.valuation_zero_on_filtration h hG hq.is_orthogonal_to_span_generalized g i (group_homomorphism_evaluation_nonzero g v)).2⟩) s]
  push_cast; ring

theorem lifted_sum_distance_identity (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (fibonacci_map_zmod_p p C (scaled_grid_construction q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • scaled_grid_construction q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (Z_F_family O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (evaluate_group_homomorphism_at_point g s)) := by
  rw [← O.O_dist_eq h hG (lifted_sum_decomposition h hG hq g C s).1
      ((box_is_closed_and_compact h hG g).1.smul _ _ (lift_decomposition_zero_param h hG hq g s).1.lift_zero_mem), (lifted_sum_decomposition h hG hq g C s).2,
    O.O_map_smul, (lift_decomposition_zero_param h hG hq g s).2, box_equivariant (C.card : ℝ≥0), smul_smul,
    ← O.Z.f_map_smul hq.is_orthogonal_to_span_generalized _ (group_homomorphism_evaluation_nonzero g s)]
  exact (iterate_R_ge_two O h hG g).shift_preserves_distance_orthogonal_shift_algebra ((iterate_R_ge_two O h hG g).paired_relation_at (fun v _ =>
    admissibility_of_Z_F O h hG g hq.is_orthogonal_to_span_generalized (group_homomorphism_evaluation_nonzero g v)) s)
    (admissibility_of_Z_F O h hG g (hq.smul h hG (C.card : ℝ≥0)).is_orthogonal_to_span_generalized (group_homomorphism_evaluation_nonzero g s)) _

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
