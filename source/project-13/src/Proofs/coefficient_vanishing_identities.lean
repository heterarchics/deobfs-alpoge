module

public import Proofs.probabilistic_independence_bounds
public import Proofs.approximation_extension_compatibility
import Proofs.shifted_map_cross_ratio
import Proofs.orthogonal_norm_identities

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {a₂ : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data shifted_map_pairing_identities
namespace approximation_structure_probabilistic_independence_bounds
variable {X G : full_equivalence_data a} (Φ : approximation_structure_probabilistic_independence_bounds X 0)
theorem h0_squared_identity : norm_from_origin Φ.H₀ ^ 2 = X.scaled_width_nnreal := by
  rw [scaled_width_nnreal, sub_eq_zero.1 (abs_nonpos_iff.1 Φ.norm)]
private theorem bounded_pairwise_condition.coefficients_vanish_at_h0 (h : Φ.bounded_pairwise_condition G 0) {i : ℕ} (hi : i ≤ 2) : G.pairwise_condition_abbreviation i Φ.H₀ :=
  nonpositive_implies_condition (h i hi)
private theorem coefficients_vanish_at_h0 {i : ℕ} (hi : i ≤ 2) : X.pairwise_condition_abbreviation i Φ.H₀ := nonpositive_implies_condition (Φ.eval_with_bound i hi)
theorem bounded_pairwise_condition.coefficients_vanish_at_b (h : Φ.bounded_pairwise_condition G 0) :
    G.pairwise_condition_abbreviation 0 Φ.b ∧ ∀ v ψ, is_nonzero_vanishing_eventually p ψ → ψ v ≠ 0 → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (G.F (lmap_domain_finsupp nat_succ_embedding v)) (G.H (comap_domain_linear nat_succ_embedding ψ)) Φ.b ∧
      inner_product_form Φ.b (G.F (lmap_domain_finsupp nat_succ_embedding v)) = 0 ∧ inner_product_form Φ.b (G.H (comap_domain_linear nat_succ_embedding ψ)) = 0 :=
  ⟨G_preserves_b_from_H0 Φ (h.coefficients_vanish_at_h0 Φ (by norm_num)), fun _ _ hψ boolean_component_weight =>
    ⟨relation_G_F_G_H_b Φ (h.coefficients_vanish_at_h0 Φ le_rfl) hψ boolean_component_weight, pairing_b_with_GF_GH_vanishes Φ (h.coefficients_vanish_at_h0 Φ le_rfl) hψ boolean_component_weight⟩⟩
theorem vanishing_at_h0_from_inequality (h : recursive_weight (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : is_nonzero_vanishing_eventually p ψ) (h0 : ψ (e p 0) = 0)
    (boolean_component_weight : ψ v ≠ 0) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (G.F (lmap_domain_finsupp nat_succ_embedding v)) (G.H (comap_domain_linear nat_succ_embedding ψ)) Φ.H₀ ∧ inner_product_form Φ.H₀ (G.H (comap_domain_linear nat_succ_embedding ψ)) = 0 :=
  orthogonality_and_pairing_Hj_with_GH_zero Φ (nonpositive_implies_condition h) (basis_ne_zero_x 0) hψ h0 boolean_component_weight
theorem successor_coefficients_vanish {ε : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X ε) (hc : all_four_evals_vanish X G) (h : recursive_weight (G.f 2) (G.h 2) Φ.H₀ ≤ 0) (i : ℕ) :
    G.pairwise_condition_abbreviation (i + 1) Φ.b ∧ G.pairwise_condition_abbreviation (i + 1) Φ.interleaved_element_construction := by
  have hb := G_preserves_b_at_successor Φ (nonpositive_implies_condition h) i
  have ho := f_h_dependent G (i + 1)
  exact ⟨hb, ho.mirror_add hb (ho.mirror_smul_x (hc.orthogonality_X_h_distinct_indices G (Nat.succ_ne_zero i).symm) _)⟩
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem relation_at_H0_from {z : M.F} (h₀ : X.pairwise_condition_abbreviation 0 z) (h₁ : X.pairwise_condition_abbreviation 1 z) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate X.V X.V' z ∧ inner_product_form z X.V = inner_product_form z (X.f 0) + inner_product_form z (X.f 1) := by
  have hf := orthogonality_f_across_distinct_indices X (i := 1) (j := 0) one_ne_zero
  have hh := X.equiv_relation_reflexive.orthogonality_X_h_distinct_indices X (i := 1) (j := 0) zero_ne_one
  exact ⟨(f_h_dependent X 1).triple_relation_sum_preservation (f_h_dependent X 0) hf hh h₁ h₀, (f_h_dependent X 1).inner_add_le_right hf h₁⟩
private theorem h0_f0_f1_sum_identity : inner_product_form Φ.H₀ (X.f 0) + inner_product_form Φ.H₀ (X.f 1) = (p + 1) * norm_from_origin (X.f 0) ^ 2 :=
  sub_eq_zero.1 (abs_nonpos_iff.1 Φ.h_bound_4)
theorem complement_eventually : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate X.V X.V' Φ.H₀ ∧ inner_product_form Φ.H₀ X.V = (p + 1) * norm_from_origin (X.f 0) ^ 2 :=
  (relation_at_H0_from (Φ.coefficients_vanish_at_h0 zero_le_two) (Φ.coefficients_vanish_at_h0 one_le_two)).imp_right fun h => h.trans Φ.h0_f0_f1_sum_identity
theorem inner_product_H0_f1 : inner_product_form Φ.H₀ (X.f 1) = (p + 1) * norm_from_origin (X.f 0) ^ 2 / 2 - Φ.g := by
  rw [g]
  linarith [Φ.h0_f0_f1_sum_identity]
theorem inner_product_b_f0 : inner_product_form Φ.b (X.f 0) = (p + 1) * norm_from_origin (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [pairing_b_at_Gf0_equals_pairing_H0_at_Gf0 Φ (Φ.coefficients_vanish_at_h0 zero_le_two), g]
  ring
private theorem b_is_valid_vector : X.pairwise_condition_abbreviation 0 Φ.b := G_preserves_b_from_H0 Φ (Φ.coefficients_vanish_at_h0 zero_le_two)
private theorem inner_product_b_h0 : inner_product_form Φ.b (X.h 0) = -((p + 1) * norm_from_origin (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(f_h_dependent X 0).relation_implies_negation Φ.b_is_valid_vector, inner_product_b_f0]
theorem b_decomposition : Φ.interleaved_element_construction ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((f_h_dependent X 0).symm.smul _).add_right_inv ((f_h_dependent X 0).symm.mirror_smul_pair Φ.b_is_valid_vector.symm _)
theorem norm_squared_b_expansion : norm_from_origin Φ.b ^ 2 = (p + 1) ^ 2 * norm_from_origin (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + norm_from_origin Φ.interleaved_element_construction ^ 2 := by
  rw [interleaved_element_construction, norm_add_sq_x, norm_smul_normed_cone_structure, bregman_smul_right, inner_product_b_h0, (f_h_dependent X 0).F_variance_equals_norm]
  push_cast
  ring
theorem inner_product_sig : inner_product_form Φ.sig Φ.interleaved_element_construction = norm_from_origin Φ.interleaved_element_construction ^ 2 := by
  have l := f_h_dependent X 0
  have V := X.v_and_v_prime_orthogonal
  have hh := X.equiv_relation_reflexive.orthogonality_X_h_distinct_indices X (i := 1) (j := 0) zero_ne_one
  obtain ⟨step_sub_module, h_submodule_2⟩ := relation_at_H0_from Φ.b_is_valid_vector (G_preserves_b_at_successor Φ (Φ.coefficients_vanish_at_h0 le_rfl) 0)
  obtain ⟨iterated_sumset_valuation_filtration, h_relation_at_h0⟩ := relation_at_H0_from l.mirror_point_n_prime hh
  have pairwise_condition_2 : X.pairwise_condition_abbreviation 0 X.V' := l.mirror_add l.mirror_point_n_prime (X.equiv_relation_reflexive.orthogonality_X_h_distinct_indices X one_ne_zero)
  have pairwise_condition : X.pairwise_condition_abbreviation 0 Φ.sig := l.mirror_add (Φ.coefficients_vanish_at_h0 zero_le_two) (l.mirror_smul_x pairwise_condition_2 _)
  have h₁ : inner_product_form (X.h 0) (X.f 1) = 0 := by
    rw [dist_symm_normed_cone_structure, X.equiv_relation_reflexive.f_h_cross_invariant (dual_basis_finite_support 0) (basis_ne_zero_x 1)]
    simp
  have h₂ : inner_product_form (X.h 0) (X.f 0) = -norm_from_origin (X.f 0) ^ 2 := (dist_symm_normed_cone_structure _ _).trans (dist_zero_characterization l).2.1
  have h₃ : inner_product_form (X.h 0) Φ.H₀ = inner_product_form Φ.b (X.h 0) := by
    rw [dist_symm_normed_cone_structure, l.relation_implies_negation (Φ.coefficients_vanish_at_h0 zero_le_two), l.relation_implies_negation Φ.b_is_valid_vector, pairing_b_at_Gf0_equals_pairing_H0_at_Gf0 Φ (Φ.coefficients_vanish_at_h0 zero_le_two)]
  have inner_prod_form_eq : inner_product_form Φ.b Φ.sig = norm_from_origin Φ.b ^ 2 + ((p : ℝ) + 1) / 2 * inner_product_form Φ.b (X.h 0) := by
    rw [sig, V.symm.linear_additivity_under_row_update_invariant Φ.complement_eventually.1.symm step_sub_module.symm, V.relation_implies_negation step_sub_module, h_submodule_2, (pairing_b_with_Gf_Gh_vanishes Φ (Φ.coefficients_vanish_at_h0 le_rfl) 0).1,
      dist_symm_normed_cone_structure, pairing_Hj_with_b_equals_b_squared Φ (basis_ne_zero_x 0), l.relation_implies_negation Φ.b_is_valid_vector]
    push_cast
    ring
  have inner_product_identity : inner_product_form (X.h 0) Φ.sig = inner_product_form Φ.b (X.h 0) + ((p : ℝ) + 1) / 2 * norm_from_origin (X.f 0) ^ 2 := by
    rw [sig, V.symm.linear_additivity_under_row_update_invariant Φ.complement_eventually.1.symm iterated_sumset_valuation_filtration.symm, V.relation_implies_negation iterated_sumset_valuation_filtration, h_relation_at_h0, h₁, h₂, h₃]
    push_cast
    ring
  have norm_squared_expansion := Φ.norm_squared_b_expansion
  rw [interleaved_element_construction, l.symm.linear_additivity_under_row_update_invariant Φ.b_is_valid_vector.symm pairwise_condition.symm, dist_symm_normed_cone_structure, inner_prod_form_eq, dist_symm_normed_cone_structure Φ.sig, inner_product_identity, inner_product_b_h0, ← interleaved_element_construction]
  push_cast
  linarith
variable [IsAlgClosed K] (hM : M.top_val = 1)
include hM
theorem norm_squared_sig_equals_S_squared : norm_from_origin Φ.sig ^ 2 = X.S ^ 2 := by
  have hV : norm_from_origin X.V' ^ 2 = 2 * norm_from_origin (X.f 0) ^ 2 := by
    rw [X.v_and_v_prime_orthogonal.F_variance_equals_norm, full_equivalence_data.V, norm_add_sq_x, X.inner_product_zero, X.square_of_F_d (basis_ne_zero_x 1)]
    ring
  rw [sig, norm_add_sq_x, h0_squared_identity, S_squared_formula hM, norm_smul_normed_cone_structure, mul_pow, hV, bregman_smul_right, X.v_and_v_prime_orthogonal.relation_implies_negation Φ.complement_eventually.1,
    Φ.complement_eventually.2]
  push_cast
  ring
section witt_vector_filtration_condition_witt_filtration_ideal_properties
variable {a' : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} {c : equivariant_matroid_morphism (a.comp (reindex_hom_x p nat_succ_embedding)) a'} {b' : N.F}
  (hc : finite_strict_complete_distance.isometric_submodule_morphism c.tosubmodule_morphism Φ.b b')
include hc
private theorem quadratic_sum_lower_bound_quadratic_embedding_construction : (p ^ 2 + 1) * norm_from_origin (place_type_measure_minkowski_constructions Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * norm_from_origin Φ.interleaved_element_construction ^ 2) ≤
    norm_at_infty (fun s => place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp s)) ^ 2 := by
  have h₁ := Φ.half_module.trans_eq (add_zero _)
  have h₂ := squared_norm_inequality_alg_closed Φ hc hM (Φ.coefficients_vanish_at_h0 zero_le_two) ((p : ℝ≥0) / (p + 1))
  have hk : (p : ℝ) + 1 ≠ 0 := by positivity
  have h₃ : ((p : ℝ) + 1) ^ 2 * (norm_from_origin Φ.b ^ 2 + (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) ^ 2 * norm_from_origin (X.f 0) ^ 2 -
      2 * (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * inner_product_form Φ.b (X.f 0)) =
      (p + 1) ^ 2 * norm_from_origin Φ.b ^ 2 + p ^ 2 * norm_from_origin (X.f 0) ^ 2 - 2 * p * (p + 1) * inner_product_form Φ.b (X.f 0) := by
    push_cast
    field_simp
  rw [h₃, inner_product_b_f0, norm_squared_b_expansion] at h₂
  rw [S_squared_formula hM] at h₁
  rw [norm_squared_identity_shifted_map_pairing_identities_2 Φ hc (basis_ne_zero_x 0), h0_squared_identity, S_squared_formula hM, norm_squared_b_expansion]
  linarith
private theorem half_S_squared_upper_bound (hb' : ∀ g, a'.to_module_map g b' = b') :
    X.S ^ 2 / 2 ≤ norm_from_origin Φ.interleaved_element_construction ^ 2 + inner_product_form (place_type_measure_minkowski_constructions Φ c b' (e p 0)) (place_type_measure_minkowski_constructions Φ c b' (e p 1)) := by
  have h₁ := Φ.quadratic_sum_lower_bound_quadratic_embedding_construction hM hc
  have h₂ := squared_upper_bound_probabilistic_independence_bounds ((submodule_invariant_field c.tosubmodule_morphism).trans hM) (fun s => place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp s))
    (fun s => norm_squared_identity_shifted_map_pairing_identities_2 Φ hc (one_point_map_nonzero_probabilistic_independence_bounds s)) fun _ _ h => cross_ratio_constancy Φ hb' h
  rw [norm_squared_identity_shifted_map_pairing_identities_2 Φ hc (basis_ne_zero_x 0)] at h₁
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine le_of_mul_le_mul_left ?_ hp
  linarith
end witt_vector_filtration_condition_witt_filtration_ideal_properties
theorem half_S_squared_le_norm : X.S ^ 2 / 2 ≤ norm_from_origin Φ.interleaved_element_construction ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ := invariant_vector_transfer ⟨M, a.comp (reindex_hom_x p nat_succ_embedding), hM⟩ Φ.b Φ.group_action_fixes_b
  linarith [Φ.half_S_squared_upper_bound hM hc hb', pairing_bound_under_fixed_point Φ hc hb']
theorem exists_modular_inverse_of_two (hb : norm_from_origin Φ.interleaved_element_construction ^ 2 ≤ X.S ^ 2 / 2) {a' : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} (c : equivariant_matroid_morphism (a.comp (reindex_hom_x p nat_succ_embedding)) a')
    {b' : N.F} (hc : finite_strict_complete_distance.isometric_submodule_morphism c.tosubmodule_morphism Φ.b b') (hb' : ∀ g, a'.to_module_map g b' = b') :
    ∃ Q : single_map_equivalence_data a', (∀ v, Q.F v = c.to_module_map (Φ.H v) ⊞₂ b') ∧ Q.support_function_maximizer_membership ∧
      (p ^ 2 + 1) * norm_from_origin (Q.F (e p 0)) ^ 2 ≤ norm_at_infty (fun s => Q.F (one_point_to_finsupp s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.to_module_map (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : full_equivalence_data a, Φ.bounded_pairwise_condition G 0 → ∃ G' : full_equivalence_data a', c.perm_preserves_agreement_sets (G.project_x nat_succ_embedding) G' ∧ Q.bounded_pairwise_condition G' := by
  have hbl : norm_from_origin Φ.interleaved_element_construction ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (Φ.half_S_squared_le_norm hM)
  have greedy_orthogonal_outside : inner_product_form (place_type_measure_minkowski_constructions Φ c b' (e p 0)) (place_type_measure_minkowski_constructions Φ c b' (e p 1)) = 0 :=
    le_antisymm (pairing_bound_under_fixed_point Φ hc hb') (by linarith [Φ.half_S_squared_upper_bound hM hc hb'])
  have star : (p ^ 2 + 1) * norm_from_origin (place_type_measure_minkowski_constructions Φ c b' (e p 0)) ^ 2 ≤ norm_at_infty (fun s => place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp s)) ^ 2 := by
    have := Φ.quadratic_sum_lower_bound_quadratic_embedding_construction hM hc
    rw [hbl] at this
    linarith
  have flat : place_type_measure_minkowski_constructions Φ c b' (e p 0 + e p 1) ⊞₂ place_type_measure_minkowski_constructions Φ c b' (e p 1) = place_type_measure_minkowski_constructions Φ c b' (e p 0) ⊞₂ place_type_measure_minkowski_constructions Φ c b' (e p 1) := by
    have := orthogonal_vectors_coincide (fun s => place_type_measure_minkowski_constructions Φ c b' (one_point_to_finsupp s))
      (fun s => (norm_squared_identity_shifted_map_pairing_identities_2 Φ hc (one_point_map_nonzero_probabilistic_independence_bounds s)).trans (norm_squared_identity_shifted_map_pairing_identities_2 Φ hc (basis_ne_zero_x 0)).symm)
      (fun _ _ h => (cross_ratio_constancy Φ hb' h).trans greedy_orthogonal_outside) star (a := OnePoint.infty) (b := (1 : ZMod p))
      (s := (0 : ZMod p)) (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
    simp only [one_point_to_finsupp, _root_.one_smul, _root_.zero_smul, add_zero] at this
    rw [add2_comm, this, add2_comm]
  refine ⟨⟨place_type_measure_minkowski_constructions Φ c b', fun g _ => shifted_map_equivariance Φ hb' g, fun r v hr => by rw [place_type_measure_minkowski_constructions, Φ.H_nnreal_smul r v hr, place_type_measure_minkowski_constructions], shifted_map_at_zero_is_zero Φ hc, greedy_orthogonal_outside,
    flat⟩, fun _ => rfl, fun _ => cross_ratio_nonpositive_limit Φ hc hb', star, ?_, fun G hG => ?_⟩
  ·
    have tail_span : X.pairwise_condition_abbreviation 2 Φ.H₀ := Φ.coefficients_vanish_at_h0 le_rfl
    have h₁ := (transformed_pairing_decomposition Φ hc (f_h_dependent X 1) (G_preserves_b_at_successor Φ tail_span 0) (Φ.coefficients_vanish_at_h0 one_le_two)).2
    rw [(pairing_b_with_Gf_Gh_vanishes Φ tail_span 0).1, inner_product_H0_f1] at h₁
    change dist (place_type_measure_minkowski_constructions Φ c b' (e p 0)) _ ^ 2 = _
    rw [equivariant_matroid_morphism.to_module_map, dist_sq_formula_geodesic_square_embedding, norm_smul_normed_cone_structure, bregman_smul_right, h₁, norm_squared_identity_shifted_map_pairing_identities_2 Φ hc (basis_ne_zero_x 0), h0_squared_identity, S_squared_formula hM,
      norm_squared_b_expansion, hbl, map_preserves_norm_probabilistic_independence_bounds_3, X.square_of_F_d (basis_ne_zero_x 1)]
    push_cast
    ring
  ·
    have tail_span : G.pairwise_condition_abbreviation 2 Φ.H₀ := hG.coefficients_vanish_at_h0 Φ le_rfl
    have index_degree := G_preserves_b_at_successor Φ tail_span 0
    have scaled_k_pow8 : G.pairwise_condition_abbreviation 1 (Φ.H (e p 1)) := by
      simpa using (orthogonality_and_pairing_Hj_with_GH_zero Φ tail_span (v := e p 0) (basis_ne_zero_x 1) (dual_basis_finite_support 0) (by simp) (by simp)).1
    have hk : c.good_matrix_predicate (G.project_x nat_succ_embedding) := by
      rw [equivariant_matroid_morphism.good_matrix_predicate, reindex_f_eq, reindex_h_eq]
      exact (map_preserves_parallel_and_between hc (f_h_dependent G 1) index_degree).1
    have eval_shift_hom := map_is_related_to_image_under_distance_map c hk
    refine ⟨_, eval_shift_hom, ?_⟩
    rw [single_map_equivalence_data.bounded_pairwise_condition, pairwise_condition_abbreviation, pairwise_condition_abbreviation, eval_shift_hom.1, eval_shift_hom.2, reindex_f_eq, reindex_h_eq]
    exact ⟨(transformed_pairing_decomposition Φ hc (f_h_dependent G 1) index_degree (hG.coefficients_vanish_at_h0 Φ one_le_two)).1, (transformed_pairing_decomposition Φ hc (f_h_dependent G 1) index_degree scaled_k_pow8).1⟩
end approximation_structure_probabilistic_independence_bounds
theorem alg_closed_embedding_criterion [IsAlgClosed K] (hM : M.top_val = 1) {X P : full_equivalence_data a} (hc : all_four_evals_vanish X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * norm_from_origin (P.f 0) ^ 2 ≤ P.scaled_width_nnreal)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : good_pair_structure_bounded_linear_combination_extremality X P := by
  have hu := norm_bound_implies_property hM hs
  refine ⟨hc, hu, le_antisymm (S_le_distance hM X hu) ((sq_le_sq₀ dist_nonneg (norm_nonneg_normed_cone_structure_2 _)).1 ?_)⟩
  rw [dist_sq_formula_geodesic_square_embedding, norm_smul_normed_cone_structure, bregman_smul_right, dist_symm_normed_cone_structure] at hd
  push_cast at hd
  change distance_p1X_2L X P ^ 2 ≤ X.S ^ 2
  rw [distance_squared_formula_bounded_linear_combination_extremality_2 hc]
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
