module

public import Proofs.probabilistic_independence

public import Proofs.inner_product_normed_cone

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}

section heights_valuations_kahler

variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

@[simp] theorem inv_fun_left_id_one_point (v : OnePoint (ZMod p)) :
    Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (onepoint_embedding_zmodp_to_k p v) = v :=
  Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective v

theorem sum_congr_fun (h : ∀ v ∈ N, z v = z' v) : fibonacci_map_zmod_p p N z s = fibonacci_map_zmod_p p N z' s := by
  unfold fibonacci_map_zmod_p
  refine sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  simpa only [inv_fun_left_id_one_point] using h u hu

theorem sum_dist_triangle_ineq : dist (fibonacci_map_zmod_p p N z s) (fibonacci_map_zmod_p p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  unfold fibonacci_map_zmod_p; refine (sum_dist_le_sum_dist p _ _ _ _).trans_eq ?_; simp only [Finset.sum_map, inv_fun_left_id_one_point]

theorem vanishing_of_constant_function : fibonacci_map_zmod_p p N (fun _ => (0 : M.F)) s = 0 := by unfold fibonacci_map_zmod_p; exact sum_zero_probabilistic_independence_bounds p _ _

theorem sum_indep_of_second_arg (s') : norm_from_origin (fibonacci_map_zmod_p p N z s) = norm_from_origin (fibonacci_map_zmod_p p N z s') := by unfold fibonacci_map_zmod_p; exact norm_independent_of_basepoint_probabilistic_independence_bounds_3 p _ _ _ _

variable {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, valid_params_probabilistic_independence_bounds n n' (z v))

include hn hk

theorem relation_at : valid_params_probabilistic_independence_bounds n n' (fibonacci_map_zmod_p p N z s) := by
  refine (hn.step_partition_characterization _).1 (closeness_preserved_under_frobenius_sum p _ _ _ hn fun v boolean_component_weight => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  rw [inv_fun_left_id_one_point]; exact (hn.step_partition_characterization _).2 (hk u hu)

theorem sum_add_scalar (c : ℝ≥0) :
    fibonacci_map_zmod_p p N (fun v => z v ⊞₂ c • n) s = fibonacci_map_zmod_p p N z s ⊞₂ (N.card * c) • n := by
  unfold fibonacci_map_zmod_p
  rw [sum_add_smul_eq p _ _ _ hn (fun v boolean_component_weight => ?_) (fun _ => c), Finset.sum_const, Finset.card_map,
    nsmul_eq_mul]
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  rw [inv_fun_left_id_one_point]; exact (hn.step_partition_characterization _).2 (hk u hu)

end heights_valuations_kahler

section good_family_preservation

variable {s t : OnePoint (ZMod p)}

theorem first_coord_times_third_eq_zero (s : OnePoint (ZMod p)) : one_point_embedding s (one_point_to_finsupp s) = 0 := by
  cases s <;> simp [one_point_embedding, one_point_to_finsupp, basis_eval_at_index_probabilistic_independence_bounds]

theorem pairing_cross_nonzero (h : s ≠ t) : one_point_embedding s (one_point_to_finsupp t) ≠ 0 := by
  cases s <;> cases t <;> simp_all [one_point_embedding, one_point_to_finsupp, basis_eval_at_index_probabilistic_independence_bounds, sub_eq_zero, eq_comm]

theorem dual_basis_linear_independent_lipschitz_homomorphism_fiber_function (h : s ≠ t) : LinearIndependent (ZMod p) ![one_point_to_finsupp s, one_point_to_finsupp t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [first_coord_times_third_eq_zero, pairing_cross_nonzero h.symm] using congrArg (one_point_embedding t) hab
  · simpa [first_coord_times_third_eq_zero, pairing_cross_nonzero h] using congrArg (one_point_embedding s) hab

theorem dual_pair_linear_independent (h : s ≠ t) : LinearIndependent (ZMod p) ![one_point_embedding s, one_point_embedding t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [first_coord_times_third_eq_zero, pairing_cross_nonzero h] using LinearMap.congr_fun hab (one_point_to_finsupp t)
  · simpa [first_coord_times_third_eq_zero, pairing_cross_nonzero h.symm] using LinearMap.congr_fun hab (one_point_to_finsupp s)

end good_family_preservation

private theorem additive_on_inverse_pair {n n' y : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (h1 : 0 ≤ inner_product_form y n)
    (h2 : 0 ≤ inner_product_form y n') : valid_params_probabilistic_independence_bounds n n' y := by
  have := hn.determinant_increases_distance y; unfold valid_params_probabilistic_independence_bounds; linarith

variable (B : admissible_data_probabilistic_independence_bounds p M)

abbrev integral_step_def (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (one_point_to_finsupp s)

abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (one_point_embedding s)

def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)

def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (dual_eval_map p 0) ⊞₂ B.H γ (dual_eval_map p 1)

def half_sum_def (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (integral_step_def B γ s ⊞₂ hyp B γ s)

abbrev embed_M0_to_M (x : B.M₀.F) : M.F := finite_strict_complete_distance.lift_filter_from_submodule B.φ (B.is_pow_of_succ Unit) x

private theorem embed_M0_to_M_add (x y : B.M₀.F) : embed_M0_to_M B (x ⊞₂ y) = embed_M0_to_M B x ⊞₂ embed_M0_to_M B y :=
  finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation _ _ x y

private theorem embed_M0_to_M_smul (t : ℝ≥0) (x : B.M₀.F) : embed_M0_to_M B (t • x) = t • embed_M0_to_M B x :=
  finite_strict_complete_distance.map_preserves_smul _ _ t x

include B in
theorem sub_unit_trivial : M.top_val = 1 := admissible_data_probabilistic_independence_bounds.val_eq_M_val B

variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') {s t : OnePoint (ZMod p)}

include hγ

theorem F_as_step_function (d) : B.F γ d = embed_M0_to_M B ((B.B.weighted_step_function ⟨γ, hγ⟩).F d) := by
  unfold admissible_data_probabilistic_independence_bounds.F; exact dite_eq_left hγ

theorem H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 (φ) : B.H γ φ = embed_M0_to_M B ((B.B.weighted_step_function ⟨γ, hγ⟩).H φ) := by
  unfold admissible_data_probabilistic_independence_bounds.H; exact dite_eq_left hγ

theorem V_decomposes_as_sum : V B γ = embed_M0_to_M B (B.B.weighted_step_function ⟨γ, hγ⟩).V := by
  rw [V, F_as_step_function B hγ, F_as_step_function B hγ, ← embed_M0_to_M_add]; rfl

theorem V_prime_commutes_with_embed : V' B γ = embed_M0_to_M B (B.B.weighted_step_function ⟨γ, hγ⟩).V' := by
  rw [V', H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 B hγ, H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 B hγ, ← embed_M0_to_M_add]; rfl

theorem half_convolution_commutes_with_embed (s) : half_sum_def B γ s = embed_M0_to_M B ((B.B.weighted_step_function ⟨γ, hγ⟩).half_sum_def s) := by
  rw [half_sum_def, full_equivalence_data.half_sum_def, embed_M0_to_M_smul, embed_M0_to_M_add, ← F_as_step_function B hγ, ← H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 B hγ]

theorem V_V_prime_orthogonal : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (V B γ) (V' B γ) := by
  rw [V_decomposes_as_sum B hγ, V_prime_commutes_with_embed B hγ]; exact finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation _ _ (full_equivalence_data.V_V_prime_orthogonal _)

theorem half_convolution_independent (h : s ≠ t) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (half_sum_def B γ s) (half_sum_def B γ t) := by
  rw [half_convolution_commutes_with_embed B hγ, half_convolution_commutes_with_embed B hγ]; exact finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation _ _ (full_equivalence_data.distinct_index_orthogonality _ h)

theorem half_convolution_decomposition (s) : half_sum_def B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = integral_step_def B γ s ∧
    half_sum_def B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [half_convolution_commutes_with_embed B hγ, V_decomposes_as_sum B hγ, V_prime_commutes_with_embed B hγ, integral_step_def, hyp, F_as_step_function B hγ, H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 B hγ, ← embed_M0_to_M_smul, ← embed_M0_to_M_add,
    ← embed_M0_to_M_smul, ← embed_M0_to_M_add, (full_equivalence_data.half_convolution_decomposition _ s).1, (full_equivalence_data.half_convolution_decomposition _ s).2]
  exact ⟨rfl, rfl⟩

include hγ' in
theorem nonneg_pairing_implies_VV (s) : valid_params_probabilistic_independence_bounds (V B γ) (V' B γ) (half_sum_def B γ' s) ∧ valid_params_probabilistic_independence_bounds (V B γ) (V' B γ) (integral_step_def B γ' s) ∧
    valid_params_probabilistic_independence_bounds (V B γ) (V' B γ) (hyp B γ' s) := by
  obtain ⟨h1, h2, h3⟩ := (B.B.sub_right_in ⟨γ', hγ'⟩ ⟨γ, hγ⟩).equivalent_pair_V_orthogonality s
  have k : ∀ {a}, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.B.weighted_step_function ⟨γ, hγ⟩).V (B.B.weighted_step_function ⟨γ, hγ⟩).V' a →
      valid_params_probabilistic_independence_bounds (V B γ) (V' B γ) (embed_M0_to_M B a) := fun h => ((V_V_prime_orthogonal B hγ).step_partition_characterization _).1 <| by
    rw [V_decomposes_as_sum B hγ, V_prime_commutes_with_embed B hγ]; exact (preserves_relation_matroid_filtration_valuation_3 B.φ (B.is_pow_of_succ Unit)).2 h
  rw [half_convolution_commutes_with_embed B hγ', integral_step_def, hyp, F_as_step_function B hγ', H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 B hγ']
  exact ⟨k h1, k h2, k h3⟩

theorem v_vprime_decomposition_lipschitz_homomorphism_fiber_function (h : s ≠ t) :
    V B γ = integral_step_def B γ s ⊞₂ integral_step_def B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have pr := fun u => (nonneg_pairing_implies_VV B hγ hγ u).1
  have hz : half_sum_def B γ s ⊞₂ half_sum_def B γ t = 0 := half_convolution_independent B hγ h
  constructor
  · rw [← (half_convolution_decomposition B hγ s).1, ← (half_convolution_decomposition B hγ t).1, add_smul_combine (V B γ) _ _
      (valid_params_probabilistic_independence_bounds.weight_self_box_sum (V_V_prime_orthogonal B hγ) (pr s) (pr t)), hz, midpoint_zero_left, add_halves, one_smul]
  · rw [← (half_convolution_decomposition B hγ s).2, ← (half_convolution_decomposition B hγ t).2, add_smul_combine (V' B γ) _ _
      (valid_params_probabilistic_independence_bounds.weight_self_box_sum ((op_commutativity _ _).trans (V_V_prime_orthogonal B hγ)) (pr s).symm (pr t).symm), hz,
      midpoint_zero_left, add_halves, one_smul]

section Products

open Classical

include hγ'

theorem inner_product_vv_same_diff (s t) :
    inner_product_form (integral_step_def B γ s) (integral_step_def B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact admissible_data_probabilistic_independence_bounds.f_f_inner_product B hγ hγ' (one_point_embedding_nonzero s)
  · exact admissible_data_probabilistic_independence_bounds.f_f_indep_zero B hγ hγ' (dual_basis_linear_independent_lipschitz_homomorphism_fiber_function hst)

theorem inner_product_vh_same_diff (s t) :
    inner_product_form (integral_step_def B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with hst
  · subst hst; exact admissible_data_probabilistic_independence_bounds.f_h_vanishing_zero B hγ hγ' (one_point_pairing_finite_support s) (one_point_embedding_nonzero s) (first_coord_times_third_eq_zero s)
  · exact admissible_data_probabilistic_independence_bounds.f_h_inner_product B hγ hγ' (one_point_pairing_finite_support t) (pairing_cross_nonzero (Ne.symm hst))

theorem inner_product_hh_same_diff (s t) :
    inner_product_form (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact admissible_data_probabilistic_independence_bounds.h_h_inner_product B hγ hγ' (one_point_pairing_finite_support s)
  · exact admissible_data_probabilistic_independence_bounds.h_h_indep_zero B hγ hγ' (one_point_pairing_finite_support s) (one_point_pairing_finite_support t) (dual_pair_linear_independent hst)

theorem inner_products_vanish_when_disjoint (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : inner_product_form (integral_step_def B γ s) (integral_step_def B γ' t) = 0 ∧
    inner_product_form (integral_step_def B γ s) (hyp B γ' t) = 0 ∧ inner_product_form (hyp B γ s) (hyp B γ' t) = 0 := by
  have hint : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp [← NNReal.coe_mul, h0]
  rw [inner_product_vv_same_diff B hγ hγ', inner_product_vh_same_diff B hγ hγ', inner_product_hh_same_diff B hγ hγ', hint, neg_zero]
  exact ⟨ite_self 0, ite_self 0, ite_self 0⟩

end Products

omit hγ in
def nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ inner_product_form y (integral_step_def B γ s) ∧ 0 ≤ inner_product_form y (hyp B γ s)

variable {B} {y y' : M.F}

theorem nonneg_pairing_of_positive (h : B.is_orthogonal_to_span y) : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ y := fun s =>
  ⟨le_of_eq ((admissible_data_probabilistic_independence_bounds.is_orthogonal_to_span.weighted_step_function h hγ).1 _ (one_point_embedding_nonzero s)).symm,
    le_of_eq ((admissible_data_probabilistic_independence_bounds.is_orthogonal_to_span.weighted_step_function h hγ).2.1 _ (one_point_pairing_finite_support s)).symm⟩

include hγ' in
theorem nonneg_pairing_v_element (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ' (integral_step_def B γ s) := fun t =>
  ⟨le_of_eq (inner_products_vanish_when_disjoint B hγ hγ' h0 s t).1.symm,
    le_of_eq (inner_products_vanish_when_disjoint B hγ hγ' h0 s t).2.1.symm⟩

omit hγ in
theorem nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3.box (h : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ y) (h' : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ y') : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ (y ⊞₂ y') := fun s => by
  rw [inner_symm_normed_cone_structure, inner_symm_normed_cone_structure _ (hyp B γ s)]
  exact ⟨nonneg_addition_preserves_nonneg (by rw [inner_symm_normed_cone_structure]; exact (h s).1) (by rw [inner_symm_normed_cone_structure]; exact (h' s).1),
    nonneg_addition_preserves_nonneg (by rw [inner_symm_normed_cone_structure]; exact (h s).2) (by rw [inner_symm_normed_cone_structure]; exact (h' s).2)⟩

omit hγ in
private theorem nonneg_pairing_lipschitz_homomorphism_fiber_function (h : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ y) (s : OnePoint (ZMod p)) : 0 ≤ inner_product_form y (half_sum_def B γ s) := by
  rw [half_sum_def, inner_smul_right_normed_cone_structure]; exact mul_nonneg (by positivity) (nonneg_addition_preserves_nonneg (h s).1 (h s).2)

omit hγ in
private theorem zero_maps_to_zero_cone_evaluation_bounds_3 :
    onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  simp [onepoint_embedding_zmodp_to_k]

omit hγ in
private theorem embedding_one :
    onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  simp [onepoint_embedding_zmodp_to_k]

omit hγ in
private theorem embedding_infinity :
    onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p OnePoint.infty = (OnePoint.infty : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := rfl

theorem nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3.nonneg_pairing_implies_VV (h : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ y) : valid_params_probabilistic_independence_bounds (V B γ) (V' B γ) y := by
  obtain ⟨hV, hV'⟩ := v_vprime_decomposition_lipschitz_homomorphism_fiber_function B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine additive_on_inverse_pair (V_V_prime_orthogonal B hγ) ?_ ?_
  · rw [hV]; exact nonneg_addition_preserves_nonneg (h _).1 (h _).1
  · rw [hV']; exact nonneg_addition_preserves_nonneg (h _).2 (h _).2

theorem nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3.nonneg_pairing_implies_vh (h : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ y) (hst : t ≠ s) : valid_params_probabilistic_independence_bounds (integral_step_def B γ s) (hyp B γ t) y :=
  additive_on_inverse_pair (admissible_data_probabilistic_independence_bounds.top_relation B hγ (one_point_pairing_finite_support t) (pairing_cross_nonzero hst)) (h s).1 (h t).2

theorem nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3.equivalent_pair_orthogonality_transfer (h : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ y) (hst : s ≠ t) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (half_sum_def B γ s) (half_sum_def B γ t) y :=
  (half_convolution_independent B hγ hst).witness_equivalence_under_condition.2
    (additive_on_inverse_pair (half_convolution_independent B hγ hst) (nonneg_pairing_lipschitz_homomorphism_fiber_function h s) (nonneg_pairing_lipschitz_homomorphism_fiber_function h t))

open Classical in
theorem indicator_invfun_summable {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    separated_section_structure p fun v => half_sum_def B γ (Function.invFun (onepoint_embedding_zmodp_to_k p) v) := by
  refine ⟨fun s s' h => by simpa only [inv_fun_left_id_one_point] using half_convolution_independent B hγ h, fun s => ?_⟩
  have hT : ({((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), OnePoint.infty} :
      Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) = Finset.map (onepoint_embedding_zmodp_to_k p)
        {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
          OnePoint.infty} := by
    simp [onepoint_embedding_zmodp_to_k]
  have h3 := full_equivalence_data.is_extremal_condition.scaled_cardinality B.mass (B.B.indicator_is_extremal I ⟨γ, hγ⟩ fun μ => congrFun hI μ) _
    (Finset.card_eq_three.2 ⟨_, _, _, by simp, OnePoint.coe_ne_infty 0, OnePoint.coe_ne_infty 1,
      rfl⟩) s
  rw [hT, inv_fun_left_id_one_point, half_convolution_commutes_with_embed B hγ, ← h3]
  simp only [half_convolution_commutes_with_embed B hγ]
  exact commorphism_preserves_weighted_sum p _ _ _ B.φ (B.is_pow_of_succ Unit)

theorem nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3.invfun_summable_of_mem (h : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ y) : triple_collinearity (fun v => half_sum_def B γ (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) y := by
  have height_zero_one_bound_2 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) :=
    fun e => zero_ne_one (OnePoint.coe_injective e)
  simp only [triple_collinearity, ← zero_maps_to_zero_cone_evaluation_bounds_3, ← embedding_one, ← embedding_infinity, inv_fun_left_id_one_point]
  exact ⟨h.equivalent_pair_orthogonality_transfer hγ height_zero_one_bound_2, h.equivalent_pair_orthogonality_transfer hγ (OnePoint.coe_ne_infty 0),
    h.equivalent_pair_orthogonality_transfer hγ (OnePoint.coe_ne_infty 1)⟩

omit hγ in
theorem step_commute_scalar {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hy : valid_params_probabilistic_independence_bounds n n' y) (hy' : valid_params_probabilistic_independence_bounds n n' y')
    (c : ℝ≥0) : y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [op_commutativity y y', valid_params_probabilistic_independence_bounds.associativity_x (antipodal_smul hn c) (hy'.relation_smul_left c) (hy.relation_smul_left c), op_commutativity y']

theorem weighted_sum_decomposition_lipschitz_homomorphism_fiber_function_3 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (N : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ (y v))
    (s) : fibonacci_map_zmod_p p N (fun v => ω • integral_step_def B γ v ⊞₂ y v) s =
      ((N.card * ω - limit_delta_constant_weight N ω) / 2) • V B γ ⊞₂ limit_delta_constant_weight N ω • integral_step_def B γ (transform_state N ω s) ⊞₂ fibonacci_map_zmod_p p N y s := by
  have top_relation := V_V_prime_orthogonal B hγ
  have graph_subalgebra := fun v => (nonneg_pairing_implies_VV B hγ hγ v).1
  have mixed_sub : ∀ v ∈ N, ω • integral_step_def B γ v ⊞₂ y v = (ω • half_sum_def B γ v ⊞₂ y v) ⊞₂ (ω * (1 / 2)) • V B γ :=
    fun v boolean_component_weight => by
      rw [← (half_convolution_decomposition B hγ v).1, smul_dist_add, smul_smul]
      exact step_commute_scalar top_relation ((graph_subalgebra v).smul ω) ((hy v boolean_component_weight).nonneg_pairing_implies_VV hγ) _
  have second_order_expansion_identity_derivation_extension : fibonacci_map_zmod_p p N (fun v => ω • half_sum_def B γ v ⊞₂ y v) s =
      limit_delta_constant_weight N ω • half_sum_def B γ (transform_state N ω s) ⊞₂ fibonacci_map_zmod_p p N y s := by
    have := weighted_sum_decomposition_probabilistic_independence_bounds_3 p (sub_unit_trivial B) (indicator_invfun_summable hγ hI) N
      (fun v => y (Function.invFun (onepoint_embedding_zmodp_to_k p) v))
      (fun v boolean_component_weight => by rw [inv_fun_left_id_one_point]; exact (hy v boolean_component_weight).invfun_summable_of_mem hγ) (fun _ => ω) (fun _ => ω)
      (fun _ _ => rfl) s
    rwa [inv_fun_left_id_one_point] at this
  have hd : limit_delta_constant_weight N ω ≤ N.card * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using density_upper_bound_probabilistic_independence_bounds N (fun _ => ω)
  have hk : limit_delta_constant_weight N ω * (1 / 2) + (N.card * ω - limit_delta_constant_weight N ω) / 2 = N.card * (ω * (1 / 2)) := by
    apply NNReal.eq; push_cast [NNReal.coe_sub hd]; ring
  rw [sum_congr_fun N s mixed_sub,
    sum_add_scalar N s top_relation (fun v boolean_component_weight => valid_params_probabilistic_independence_bounds.box top_relation ((graph_subalgebra v).smul ω) ((hy v boolean_component_weight).nonneg_pairing_implies_VV hγ)), second_order_expansion_identity_derivation_extension,
    ← (half_convolution_decomposition B hγ _).1, smul_dist_add, smul_smul, op_commutativity _ (_ • half_sum_def B γ _ ⊞₂ _),
    (((graph_subalgebra _).smul _).scalar_multiple_compatibility top_relation _ _).1, hk,
    step_commute_scalar top_relation ((graph_subalgebra _).smul _) (relation_at N s top_relation fun v boolean_component_weight => (hy v boolean_component_weight).nonneg_pairing_implies_VV hγ)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function
