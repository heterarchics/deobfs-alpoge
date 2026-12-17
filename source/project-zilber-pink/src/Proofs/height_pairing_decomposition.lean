module

public import Proofs.ceil_power_truncation_action
public import Proofs.normed_cone_level_properties
public import Proofs.scaled_eval_closure
import Proofs.sign_function_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
open normed_smul_metric_space katet_metric_space full_equivalence_data

theorem pairing_vanishes_by_induction {L : Type*} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L}
    (h : ∀ t, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (x.step t)) y = 0) (hy : y.step_mean = 0) : fin_sum_inclusion x y = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.pairing_integral_formula_orthogonal_pair_lattice_steps]; simp [h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} {Y : full_equivalence_data a} (Φ : approximation_structure_probabilistic_independence_bounds Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem base_height_identity : valid_params_probabilistic_independence_bounds (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h := Φ.phi_from_scaled 0 (by norm_num)
  rw [codimension_irreducible_component_dimension_3] at h; exact le_antisymm (Y.weight_inverse_exists.determinant_increases_distance _) (by linarith)

theorem hat_height_expansion : ((p : ℝ) + 1) ^ 2 * p_adic_norm_formula (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.scaled_length -
    2 * p * (p + 1) * ((p + 1) * p_adic_norm_formula (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * p_adic_norm_formula (Y.f 0) ^ 2 := by
  have h : fin_sum_inclusion Φ.H₀ (Y.f 0) + fin_sum_inclusion Φ.H₀ (Y.h 0) = 0 := base_height_identity Φ
  rw [hat, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, Φ.H0_norm_squared_eq, Y.H_phi_equals_f0 (basis_vector_is_finite_support 0),
    eq_neg_of_add_eq_zero_right h, approximation_structure_probabilistic_independence_bounds.g]
  push_cast; field_simp; ring

theorem local_height_decomposition (s : OnePoint (ZMod p)) :
    a.to_module_map (reindex_hom_x p nat_succ_embedding (choose_morphism_galois_descent_heights s)) (hat Φ) =
      Φ.H (one_point_to_finsupp s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  rw [hat, group_action_on_matroid.to_module_map, map_preserves_addition_matroid_filtration_valuation, map_preserves_smul, ← group_action_on_matroid.to_module_map, ← group_action_on_matroid.to_module_map, Φ.module_map_eq _ _ (basis_ne_zero_x 0), map_eval_zero_eq_first_value,
    Y.module_map_eq _ _ (basis_vector_is_finite_support 0)]
  exact congrArg (fun φ => _ ⊞₂ _ • Y.H φ) (restriction_fixes_outside_vector nat_succ_embedding _ (by simp [nat_succ_embedding]))

variable {d : equivariant_matroid_morphism a b} {Y' : full_equivalence_data b} (hY : d.perm_preserves_agreement_sets Y Y')
include hY
theorem pairing_agrees_on_subspace {u : N.F} (hu : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (Y'.f 0) (Y'.h 0) u) (h0 : fin_sum_inclusion u (Y'.h 0) = 0) :
    fin_sum_inclusion (d.to_module_map (hat Φ)) u = fin_sum_inclusion (d.to_module_map Φ.H₀) u := by
  rw [hY.1, hY.2] at hu; rw [hY.2] at h0
  have ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (Y.f 0)) (d.to_module_map (Y.h 0)) := by rw [← hY.1, ← hY.2]; exact Y'.weight_inverse_exists
  have hp : fin_sum_inclusion Φ.H₀ (Y.f 0) + fin_sum_inclusion Φ.H₀ (Y.h 0) = 0 := base_height_identity Φ
  obtain ⟨-, e₁, e₂⟩ : _ ∧ fin_sum_inclusion (d.to_module_map Φ.H₀) (d.to_module_map (Y.f 0)) = _ ∧
      fin_sum_inclusion (d.to_module_map Φ.H₀) (d.to_module_map (Y.h 0)) = _ :=
    relation_triple_preserved_under_embedding d.tochain_transfer_class ho (Y.weight_inverse_exists.witness_equivalence_under_condition.2 hp)
  have hu' : fin_sum_inclusion u (d.to_module_map (Y.f 0)) + fin_sum_inclusion u (d.to_module_map (Y.h 0)) = 0 := ho.witness_equivalence_under_condition.1 hu
  rw [hat]
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht := (ho.smul t).symm
  have key := ht.additive_pairing (x := d.to_module_map Φ.H₀) (z := u)
    (ht.witness_equivalence_under_condition.2 (by simp only [valid_params_probabilistic_independence_bounds, inner_smul_right_normed_cone_structure]; linear_combination t * (e₁ + e₂ + hp)))
    (ht.witness_equivalence_under_condition.2 (by simp only [valid_params_probabilistic_independence_bounds, inner_smul_right_normed_cone_structure]; linear_combination t * hu'))
  have hb := inverse_isometry_additive_under_condition d.tochain_transfer_class (x := Φ.H₀) (y := t • Y.h 0) (by
    rw [inverse_isometry_preserves_smul, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure]; exact (congrArg _ e₂).le)
  rw [inverse_isometry_preserves_smul] at hb
  rw [show d.to_module_map (Φ.H₀ ⊞₂ t • Y.h 0) = d.to_module_map Φ.H₀ ⊞₂ t • d.to_module_map (Y.h 0) from hb, hermitian_trace_form_symmetric, key,
    inner_smul_right_normed_cone_structure, h0, mul_zero, add_zero, hermitian_trace_form_symmetric]

theorem pairing_agrees_on_f_elements {W : full_equivalence_data b} (hW : all_four_evals_vanish W Y') (i : ℕ) :
    fin_sum_inclusion (d.to_module_map (hat Φ)) (W.f (i + 1)) = fin_sum_inclusion (d.to_module_map Φ.H₀) (W.f (i + 1)) := by
  have hn : (dual_eval_map p 0) (e p (i + 1)) = 0 := by simp
  refine pairing_agrees_on_subspace Φ hY (hW.equiv_relation_F_H_pairing (basis_vector_is_finite_support 0) (by simp) (basis_ne_zero_x _) (.inl hn)) ?_
  simpa only [hn, ↓reduceIte] using hW.f_h_inner_product (basis_vector_is_finite_support 0) (basis_ne_zero_x (i + 1))

theorem pairing_agrees_on_h_elements {W : full_equivalence_data b} (hW : all_four_evals_vanish W Y') (i : ℕ) :
    fin_sum_inclusion (d.to_module_map (hat Φ)) (W.h (i + 1)) = fin_sum_inclusion (d.to_module_map Φ.H₀) (W.h (i + 1)) := by
  have hn : (dual_eval_map p (i + 1)) (e p 0) = 0 := by simp
  have hk := hW.equiv_relation_H_H_pairing (basis_vector_is_finite_support 0) (by simp) (basis_vector_is_finite_support (i + 1)) (.inl hn)
  refine pairing_agrees_on_subspace Φ hY hk ?_
  have h := hW.symm.f_h_inner_product (basis_vector_is_finite_support (i + 1)) (basis_ne_zero_x 0)
  simp only [hn, ↓reduceIte] at h
  have hp : fin_sum_inclusion (W.h (i + 1)) (Y'.f 0) + fin_sum_inclusion (W.h (i + 1)) (Y'.h 0) = 0 := Y'.weight_inverse_exists.witness_equivalence_under_condition.1 hk
  rw [hermitian_trace_form_symmetric] at h
  change fin_sum_inclusion (W.h (i + 1)) (Y'.f 0) = 0 at h
  linarith

theorem lower_bound_on_pairing_galois_descent_heights : (p + 1) * p_adic_norm_formula (Y.f 0) ^ 2 / 2 - Φ.g ≤ fin_sum_inclusion (d.to_module_map (hat Φ)) (Y'.f 1) := by
  rw [pairing_agrees_on_f_elements Φ hY Y'.reflexive_bounded_linear_combination_extremality 0, show Y'.f (0 + 1) = d.to_module_map (Y.f 1) from hY.F (basis_ne_zero_x 1),
    ← Φ.f1_decomposition]
  exact inverse_isometry_distance_increases d.tochain_transfer_class _ _

omit hY
variable [IsAlgClosed K] (hM : M.lift_sum_formula = 1) (hN : N.lift_sum_formula = 1)
include hM in
theorem quadratic_form_lower_bound_galois_descent_heights : (p ^ 2 + p + 1) * (Y.scaled_length - p * p_adic_norm_formula (Y.f 0) ^ 2) ≤
    norm_at_infty (small_truncation_span (b.comp (reindex_hom_x p nat_succ_embedding)) (d.to_module_map (hat Φ))) ^ 2 := by
  refine (Φ.lift_additivity_formula.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _)
    ((height_monotone_under_map_probabilistic_independence_bounds hM d.tochain_transfer_class _).trans_eq (congrArg norm_at_infty (funext fun s => ?_))) 2)
  rw [small_truncation_span, group_action_on_matroid.comp_coe_x, ← equivariant_matroid_morphism.morphism_equivariance, local_height_decomposition]; rfl

variable {X : full_equivalence_data a} {X' : full_equivalence_data b} (hX : d.perm_preserves_agreement_sets X X') (B : hilbert_space_like_structure X')
  (hK : codimension_irreducible_component_dimension_3 (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem eval_one_component_vanishes (δ) : fin_sum_inclusion (d.to_module_map Φ.H₀) (((B.lift_zmod_equidistribution_approximation hN nat_succ_embedding).is_orthogonal_to_span_generalized δ).f 1) = 0 ∧
    fin_sum_inclusion (d.to_module_map Φ.H₀) (((B.lift_zmod_equidistribution_approximation hN nat_succ_embedding).is_orthogonal_to_span_generalized δ).h 1) = 0 := by
  have tail_span := fun t => (B.lift_zmod_equidistribution_approximation hN nat_succ_embedding).vanishing_of_scaled_evals_finite hN 1 ((d.to_module_map Φ.H₀).step t) (fun v φ hφ h0 boolean_component_weight => by
    have hu : lmap_domain_finsupp nat_succ_embedding v ≠ 0 := fun h => boolean_component_weight (by rw [← restrict_embed_inverse nat_succ_embedding, h, map_zero])
    have ho := X'.F_H_compatibility (hφ.comap_domain_linear nat_succ_embedding) (d := lmap_domain_finsupp nat_succ_embedding v) (by rwa [restrict_embed_inverse])
    rw [hX.F hu, hX.H (hφ.comap_domain_linear nat_succ_embedding)] at ho
    show step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X'.F (lmap_domain_finsupp nat_succ_embedding v)) (X'.H (comap_domain_linear nat_succ_embedding φ)) _
    rw [hX.F hu, hX.H (hφ.comap_domain_linear nat_succ_embedding)]
    exact (relation_triple_preserved_under_embedding d.tochain_transfer_class ho (Φ.bilinear_and_vanishing_at_h0 hK hφ (h0 0 one_pos) boolean_component_weight).1).1 t)
    δ (e p 1) (dual_eval_map p 1) (basis_vector_is_finite_support 1) (by simp) (by simp)
  exact ⟨pairing_vanishes_by_induction (fun t => (tail_span t).1) (F_d_vanishes _ (basis_ne_zero_x 1)),
    pairing_vanishes_by_induction (fun t => (tail_span t).2) (H_phi_vanishes _ (basis_vector_is_finite_support 1))⟩

include hM in
theorem bound_on_transformed_quantity (d : equivariant_matroid_morphism a b) (B₁ : hilbert_space_like_structure (X'.lift_zmod_equidistribution_approximation nat_succ_embedding)) (c) :
    idx_2 B₁ (small_truncation_span (b.comp (reindex_hom_x p nat_succ_embedding)) (d.to_module_map (hat Φ))) c ≤
      p * ((p + 1) ^ 2 * p_adic_norm_formula (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g -
        p_adic_norm_formula ((B₁.is_orthogonal_to_span_generalized c).f 0) ^ 2) := by
  rw [conditional_quadratic_form_expansion, show p_adic_norm_formula (d.to_module_map (hat Φ)) = p_adic_norm_formula (hat Φ) from inverse_isometry_preserves_norm d.tochain_transfer_class _]
  nlinarith [quadratic_form_lower_bound_galois_descent_heights Φ hM (d := d), hat_height_expansion Φ, size_squared_decomposition hM Y]

variable {γ : bounded_measurable_function (p := p)} (hγ : d.perm_preserves_agreement_sets Y (B.is_orthogonal_to_span_generalized γ))
include hX hK hγ in
theorem satisfaction_of_condition : structure_rational_lift_with_offset (B.lift_zmod_equidistribution_approximation hN nat_succ_embedding) (d.to_module_map (hat Φ)) := by
  intro δ
  have h₀ := eval_one_component_vanishes Φ hN hX B hK δ
  simp only [hilbert_space_like_structure.commutes_with_basis_map_pairwise_distance_and_global_maps_3, reindex_f_eq, reindex_h_commutes] at h₀ ⊢
  exact ⟨(pairing_agrees_on_f_elements Φ hγ (B.sub_right_in δ γ) 1).trans h₀.1, (pairing_agrees_on_h_elements Φ hγ (B.sub_right_in δ γ) 1).trans h₀.2⟩

theorem component_index_shift (δ) : ((B.lift_zmod_equidistribution_approximation hN nat_succ_embedding).is_orthogonal_to_span_generalized δ).f 0 = (B.is_orthogonal_to_span_generalized δ).f 1 := by
  rw [hilbert_space_like_structure.commutes_with_basis_map_pairwise_distance_and_global_maps_3, reindex_f_eq]; rfl

include hγ in
theorem gamma_quantity_expansion : γ.integral_quadratic_expression B.m = (p + 1) ^ 2 * p_adic_norm_formula (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * f_zero_distance ((B.lift_zmod_equidistribution_approximation hN nat_succ_embedding).is_orthogonal_to_span_generalized γ) ((B.lift_zmod_equidistribution_approximation hN nat_succ_embedding).is_orthogonal_to_span_generalized γ.nat_ceil_bound_bounded_arithmetic_instances_3) +
      2 * p_adic_norm_formula (((B.lift_zmod_equidistribution_approximation hN nat_succ_embedding).is_orthogonal_to_span_generalized γ.nat_ceil_bound_bounded_arithmetic_instances_3).f 0) ^ 2 := by
  have hf : p_adic_norm_formula (((B.lift_zmod_equidistribution_approximation hN nat_succ_embedding).is_orthogonal_to_span_generalized γ).f 0) = p_adic_norm_formula (Y.f 0) := by
    rw [component_index_shift, F_d_equals_f0 _ (basis_ne_zero_x 1), hγ.1]
    exact inverse_isometry_preserves_norm d.tochain_transfer_class _
  have e : γ.integral_quadratic_expression B.m =
      2 * ∫ μ, (((p : ℝ) + 1) / 2 * γ.1 μ - 1 * γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ) ^ 2 ∂B.m := by
    rw [bounded_measurable_function.integral_quadratic_expression, ← integral_const_mul]
    exact B.integral_congr_on_Ico fun μ hμ => by rw [ceil_power_op_first_component_identity γ hμ]; ring
  have h := (B.lift_zmod_equidistribution_approximation hN nat_succ_embedding).inner_product_expansion_pairwise_distance_and_global_maps ((p + 1) / 2) 1 γ γ.nat_ceil_bound_bounded_arithmetic_instances_3
  rw [hilbert_space_like_structure.embedding_map_base_eq] at h; rw [e, h]; simp only [f_zero_distance, norm_sq_eq_sq_norm, hf]; ring

include hM hN hX hK hγ
theorem s_squared_equals_gamma : Y.S ^ 2 = γ.integral_quadratic_expression B.m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have bound_monotone_exponent : Y.S ^ 2 ≤ γ.integral_quadratic_expression B.m := by
    rw [← B.squared_operator_identity hN γ]
    exact pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (size_monotone_under_map hM hγ) 2
  have h₁ := (satisfaction_of_condition Φ hN hX B hK hγ).quadratic_form_lower_bound_at_galois_element hN γ
  have h₂ := bound_on_transformed_quantity Φ hM d (B.lift_zmod_equidistribution_approximation hN nat_succ_embedding) γ.nat_ceil_bound_bounded_arithmetic_instances_3
  have h₃ := mul_le_mul_of_nonneg_left (lower_bound_on_pairing_galois_descent_heights Φ hγ) (by positivity : (0 : ℝ) ≤ p + 1)
  have h₄ := gamma_quantity_expansion hN B hγ
  rw [component_index_shift hN B γ] at h₁
  have h₅ := le_of_mul_le_mul_left (h₁.trans h₂) hp
  exact le_antisymm bound_monotone_exponent (by linarith)

omit hγ in
theorem scaled_phi_let_p {l : ℝ≥0} (hl : nonneg_measure_condition p B.m l) (hγ : d.perm_preserves_agreement_sets Y (B.is_orthogonal_to_span_generalized (.const l))) :
    p_adic_norm_formula ((B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3).f 1) ^ 2 ≤
                        fin_sum_inclusion (d.to_module_map Φ.H₀) ((B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3).f 1) ∧
      p_adic_norm_formula ((B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3).f 1) ^ 2 =
        (p + 1) ^ 2 * p_adic_norm_formula (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hS := s_squared_equals_gamma Φ hM hN hX B hK hγ
  have hx := gamma_quantity_expansion hN B hγ
  have hI := lower_bound_on_pairing_galois_descent_heights Φ hγ
  rw [← component_index_shift hN B] at hI
  have hl' : nonneg_measure_condition p (B.lift_zmod_equidistribution_approximation hN nat_succ_embedding).m l := by rwa [hilbert_space_like_structure.embedding_map_base_eq]
  have hcap := bound_on_transformed_quantity Φ hM d (B.lift_zmod_equidistribution_approximation hN nat_succ_embedding) (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3
  have e := ((satisfaction_of_condition Φ hN hX B hK hγ).square_bound_and_error_zero hN hl'
    (E := (p + 1) * p_adic_norm_formula (Y.f 0) ^ 2 / 2 - Φ.g -
      f_zero_distance ((B.lift_zmod_equidistribution_approximation hN nat_succ_embedding).is_orthogonal_to_span_generalized (.const l)) ((B.lift_zmod_equidistribution_approximation hN nat_succ_embedding).is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3)) (by linarith)
    (hcap.trans_eq (by rw [hS, hx]; ring)))
  rw [component_index_shift hN B, pairing_agrees_on_f_elements Φ hγ (B.sub_right_in (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3 _) 0] at e
  rw [component_index_shift hN B] at hx
  exact ⟨e.1, by rw [hS, hx]; linear_combination (-(p : ℝ) - 1) * e.2⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
