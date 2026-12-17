module

public import Proofs.quadratic_embedding_construction
public import Proofs.probabilistic_extension_pairing
import Proofs.shifted_map_pairing_identity
import Proofs.orthogonal_norm_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {a₂ : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data shifted_map_pairing_identities
namespace approximation_structure_probabilistic_independence_bounds
variable {X G : full_equivalence_data a} (Φ : approximation_structure_probabilistic_independence_bounds X 0)
theorem H0_norm_squared_eq : p_adic_norm_formula Φ.H₀ ^ 2 = X.scaled_length := by
  have h := Φ.norm
  rw [abs_nonpos_iff, sub_eq_zero] at h
  rw [h, scaled_length]

private theorem bounded_pairwise_condition.x_mem_level_zero_if (h : Φ.bounded_pairwise_condition G 0) {i : ℕ} (hi : i ≤ 2) : G.pairwise_condition_abbreviation i Φ.H₀ :=
  nonpositive_implies_positive_cone (h i hi)

private theorem x_mem_level_zero_if {i : ℕ} (hi : i ≤ 2) : X.pairwise_condition_abbreviation i Φ.H₀ :=
  nonpositive_implies_positive_cone (Φ.phi_from_scaled i hi)

theorem bounded_pairwise_condition.g_level_zero_properties (h : Φ.bounded_pairwise_condition G 0) :
    G.pairwise_condition_abbreviation 0 Φ.b ∧ ∀ v ψ, is_nonzero_vanishing_eventually p ψ → ψ v ≠ 0 →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (G.F (lmap_domain_finsupp nat_succ_embedding v)) (G.H (comap_domain_linear nat_succ_embedding ψ)) Φ.b ∧
      fin_sum_inclusion Φ.b (G.F (lmap_domain_finsupp nat_succ_embedding v)) = 0 ∧ fin_sum_inclusion Φ.b (G.H (comap_domain_linear nat_succ_embedding ψ)) = 0 :=
  ⟨cone_membership_of_base Φ (bounded_pairwise_condition.x_mem_level_zero_if Φ h (by norm_num)), fun _ _ hψ boolean_component_weight =>
    ⟨relation_holds_for_basis_element Φ (bounded_pairwise_condition.x_mem_level_zero_if Φ h le_rfl) hψ boolean_component_weight, b_orthogonal_to_f_and_h Φ (bounded_pairwise_condition.x_mem_level_zero_if Φ h le_rfl) hψ boolean_component_weight⟩⟩

theorem bilinear_and_vanishing_at_h0 (h : codimension_irreducible_component_dimension_3 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : is_nonzero_vanishing_eventually p ψ) (h0 : ψ (e p 0) = 0)
    (boolean_component_weight : ψ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (G.F (lmap_domain_finsupp nat_succ_embedding v)) (G.H (comap_domain_linear nat_succ_embedding ψ)) Φ.H₀ ∧ fin_sum_inclusion Φ.H₀ (G.H (comap_domain_linear nat_succ_embedding ψ)) = 0 :=
  joint_vanishing_and_relation_at_nonzero_index Φ (nonpositive_implies_positive_cone h) (basis_ne_zero_x 0) hψ h0 boolean_component_weight

theorem g_mem_successor_levels {ε : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X ε) (hc : all_four_evals_vanish X G) (h : codimension_irreducible_component_dimension_3 (G.f 2) (G.h 2) Φ.H₀ ≤ 0)
    (i : ℕ) :
    G.pairwise_condition_abbreviation (i + 1) Φ.b ∧ G.pairwise_condition_abbreviation (i + 1) Φ.reindex_family_via_equiv_structure_transfer_via_reindexing := by
  have hb : G.pairwise_condition_abbreviation (i + 1) Φ.b := g_holds_for_all_successors Φ (nonpositive_implies_positive_cone (G := G) (i := 2) h) i
  have hl : G.pairwise_condition_abbreviation (i + 1) (X.h 0) := hc.support_disjointness G (i := i + 1) (j := 0) (by omega)
  refine ⟨hb, ?_⟩
  rw [approximation_structure_probabilistic_independence_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing]
  exact (dual_pair_predicate_holds G (i + 1)).between_add_closed hb ((dual_pair_predicate_holds G (i + 1)).mirror_smul_x hl _)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem relation_at_vertices {z : M.F} (h₀ : X.pairwise_condition_abbreviation 0 z) (h₁ : X.pairwise_condition_abbreviation 1 z) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate X.V X.V' z ∧ fin_sum_inclusion z X.V = fin_sum_inclusion z (X.f 0) + fin_sum_inclusion z (X.f 1) := by
  have o₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.f 1) (X.h 1) := dual_pair_predicate_holds X 1
  have k₀ : X.pairwise_condition_abbreviation 1 (X.f 0) := orthogonality_f_across_distinct_indices X (i := 1) (j := 0) (by norm_num)
  have k₀' : X.pairwise_condition_abbreviation 1 (X.h 0) := X.reflexive_bounded_linear_combination_extremality.support_disjointness X (i := 1) (j := 0) (by norm_num)
  have e := o₁.linear_additivity_under_row_update_invariant k₀ h₁ 1
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [full_equivalence_data.V, full_equivalence_data.V']
  exact ⟨o₁.relation_additive_row_update_invariants (dual_pair_predicate_holds X 0) k₀ k₀' h₁ h₀, e⟩

private theorem h0_functional_sum_formula : fin_sum_inclusion Φ.H₀ (X.f 0) + fin_sum_inclusion Φ.H₀ (X.f 1) = (p + 1) * p_adic_norm_formula (X.f 0) ^ 2 := by
  have h := Φ.h_bound_13
  rw [abs_nonpos_iff, sub_eq_zero] at h
  exact h

theorem eventually_valuation_on_complement : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate X.V X.V' Φ.H₀ ∧ fin_sum_inclusion Φ.H₀ X.V = (p + 1) * p_adic_norm_formula (X.f 0) ^ 2 := by
  obtain ⟨k, e⟩ := relation_at_vertices (x_mem_level_zero_if Φ (by norm_num)) (x_mem_level_zero_if Φ (by norm_num))
  exact ⟨k, e.trans (h0_functional_sum_formula Φ)⟩

theorem f1_decomposition : fin_sum_inclusion Φ.H₀ (X.f 1) = (p + 1) * p_adic_norm_formula (X.f 0) ^ 2 / 2 - Φ.g := by
  have := h0_functional_sum_formula Φ
  rw [g]
  linarith

theorem b_functional_f0_formula : fin_sum_inclusion Φ.b (X.f 0) = (p + 1) * p_adic_norm_formula (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [pairing_b_at_Gf0_equals_pairing_H0_at_Gf0 Φ (x_mem_level_zero_if Φ (by norm_num)), g]
  ring

private theorem pairwise_condition_holds_at_level_zero : X.pairwise_condition_abbreviation 0 Φ.b := cone_membership_of_base Φ (x_mem_level_zero_if Φ (by norm_num))

private theorem b_functional_h0_negation : fin_sum_inclusion Φ.b (X.h 0) = -((p + 1) * p_adic_norm_formula (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(dual_pair_predicate_holds X 0).pairing_antisymmetry_row_update_invariants (pairwise_condition_holds_at_level_zero Φ), b_functional_f0_formula]

theorem b_as_shifted : Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((dual_pair_predicate_holds X 0).symm.smul _).between_add_n_identity ((dual_pair_predicate_holds X 0).symm.mirror_smul_pair (pairwise_condition_holds_at_level_zero Φ).symm _)

theorem b_squared_expansion :
    p_adic_norm_formula Φ.b ^ 2 = (p + 1) ^ 2 * p_adic_norm_formula (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + p_adic_norm_formula Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ^ 2 := by
  rw [reindex_family_via_equiv_structure_transfer_via_reindexing, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, b_functional_h0_negation, (dual_pair_predicate_holds X 0).eq_norm_x]
  push_cast
  ring

theorem sig_functional : fin_sum_inclusion Φ.sig Φ.reindex_family_via_equiv_structure_transfer_via_reindexing = p_adic_norm_formula Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ^ 2 := by
  set T : ℝ≥0 := ((p : ℝ≥0) + 1) / 2
  have o := dual_pair_predicate_holds X 0
  have kappa_injective : X.pairwise_condition_abbreviation 0 Φ.H₀ := x_mem_level_zero_if Φ (by norm_num)
  have height_zero_one_bound_2 : X.pairwise_condition_abbreviation 1 (X.h 0) := X.reflexive_bounded_linear_combination_extremality.support_disjointness X (i := 1) (j := 0) (by norm_num)
  have bound_composed := relation_at_vertices (pairwise_condition_holds_at_level_zero Φ) (g_holds_for_all_successors Φ (x_mem_level_zero_if Φ le_rfl) 0)
  have uniform_zero_bound_2 := relation_at_vertices o.between_self height_zero_one_bound_2
  have global_lift_condition : X.pairwise_condition_abbreviation 0 Φ.sig := o.between_add_closed kappa_injective (o.mirror_smul_x
    (o.between_add_closed o.between_self (X.reflexive_bounded_linear_combination_extremality.support_disjointness X (i := 0) (j := 1) (by norm_num))) T)
  have A : fin_sum_inclusion Φ.sig Φ.reindex_family_via_equiv_structure_transfer_via_reindexing = _ := o.symm.linear_additivity_under_row_update_invariant (pairwise_condition_holds_at_level_zero Φ).symm global_lift_condition.symm T
  have B : fin_sum_inclusion Φ.b Φ.sig = _ := X.V_V_prime_orthogonal.symm.linear_additivity_under_row_update_invariant (eventually_valuation_on_complement Φ).1.symm bound_composed.1.symm T
  have C : fin_sum_inclusion (X.h 0) Φ.sig = _ := X.V_V_prime_orthogonal.symm.linear_additivity_under_row_update_invariant (eventually_valuation_on_complement Φ).1.symm uniform_zero_bound_2.1.symm T
  have D := (dual_pair_predicate_holds X 1).pairing_antisymmetry_row_update_invariants height_zero_one_bound_2
  have E := o.pairing_antisymmetry_row_update_invariants o.between_self
  rw [X.orthogonality_eq] at D
  rw [norm_sq_eq_sq_norm, o.eq_norm_x] at E
  have hg : fin_sum_inclusion Φ.H₀ (X.f 0) = Φ.g + (p + 1) * p_adic_norm_formula (X.f 0) ^ 2 / 2 := by unfold approximation_structure_probabilistic_independence_bounds.g; ring
  rw [A, hermitian_trace_form_symmetric Φ.sig, B, hermitian_trace_form_symmetric Φ.sig, C, hermitian_trace_form_symmetric Φ.b, quadratic_form_at_base_point Φ (basis_ne_zero_x 0),
    X.V_V_prime_orthogonal.pairing_antisymmetry_row_update_invariants bound_composed.1, bound_composed.2, X.V_V_prime_orthogonal.pairing_antisymmetry_row_update_invariants uniform_zero_bound_2.1, uniform_zero_bound_2.2, hermitian_trace_form_symmetric (X.h 0), o.pairing_antisymmetry_row_update_invariants kappa_injective,
    (b_orthogonal_to_f_and_h_successors Φ (x_mem_level_zero_if Φ le_rfl) 0).1,
    b_functional_f0_formula Φ, hg, b_squared_expansion Φ]
  simp only [T]
  push_cast
  linear_combination -((↑p + 1) ^ 2 / 4) * E - (↑p + 1) ^ 2 / 4 * D

variable [IsAlgClosed K] (hM : M.lift_sum_formula = 1)
include hM
theorem sig_norm_equals_s_norm : p_adic_norm_formula Φ.sig ^ 2 = X.S ^ 2 := by
  have e := (eventually_valuation_on_complement Φ).2
  rw [approximation_structure_probabilistic_independence_bounds.sig, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, X.V_V_prime_orthogonal.pairing_antisymmetry_row_update_invariants (eventually_valuation_on_complement Φ).1, e, H0_norm_squared_eq,
    full_equivalence_data.size_squared_decomposition hM X, X.V_V_prime_orthogonal.eq_norm_x]
  have hV : p_adic_norm_formula X.V ^ 2 = 2 * p_adic_norm_formula (X.f 0) ^ 2 := by
    rw [full_equivalence_data.V, norm_sq_expansion, X.inner_product_zero, X.F_d_equals_f0 (basis_ne_zero_x 1)]
    ring
  push_cast
  nlinarith [hV]

section fast_growing_structure
variable {a' : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} {c : equivariant_matroid_morphism (a.comp (reindex_hom_x p nat_succ_embedding)) a'} {b' : N.F}
  (hc : finite_strict_complete_distance.asymptotic_cone_structure c.tochain_transfer_class Φ.b b')
include hc
private theorem quadratic_bound_for_shifted_eval :
    (p ^ 2 + 1) * p_adic_norm_formula (transcendental_witness Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * p_adic_norm_formula Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ^ 2) ≤
    norm_at_infty (fun s => transcendental_witness Φ c b' (one_point_to_finsupp s)) ^ 2 := by
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have pl := Φ.lift_additivity_formula
  have scaled_ker_projection := spectral_norm_bound Φ hc hM (x_mem_level_zero_if Φ (by norm_num)) t
  have key : ((p : ℝ) + 1) ^ 2 * ((t : ℝ) ^ 2 * p_adic_norm_formula (X.f 0) ^ 2 - 2 * t * fin_sum_inclusion Φ.b (X.f 0)) =
      p ^ 2 * p_adic_norm_formula (X.f 0) ^ 2 - 2 * p * (p + 1) * fin_sum_inclusion Φ.b (X.f 0) := by
    have : (p : ℝ) + 1 ≠ 0 := by positivity
    simp only [t]
    push_cast
    field_simp
  rw [norm_squared_identity_shifted_map_pairing_identities_3 Φ hc (basis_ne_zero_x 0), H0_norm_squared_eq, size_squared_decomposition hM X, b_squared_expansion Φ]
  rw [size_squared_decomposition hM X, add_zero] at pl
  rw [b_squared_expansion Φ] at scaled_ker_projection
  rw [b_functional_f0_formula Φ] at key scaled_ker_projection
  linear_combination pl + scaled_ker_projection + key

private theorem half_square_le_eval_plus_distance (hb' : ∀ g, a'.to_module_map g b' = b') :
    X.S ^ 2 / 2 ≤ p_adic_norm_formula Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ^ 2 + fin_sum_inclusion (transcendental_witness Φ c b' (e p 0)) (transcendental_witness Φ c b' (e p 1)) := by
  have st := quadratic_bound_for_shifted_eval Φ hM hc
  have up := height_squared_upper_bound ((isometry_preserves_probabilistic_independence_bounds_2 c.tochain_transfer_class).trans hM) (fun s => transcendental_witness Φ c b' (one_point_to_finsupp s))
    (n := p_adic_norm_formula (transcendental_witness Φ c b' (e p 0)) ^ 2) (t := fin_sum_inclusion (transcendental_witness Φ c b' (e p 0)) (transcendental_witness Φ c b' (e p 1)))
    (fun s => by rw [norm_squared_identity_shifted_map_pairing_identities_3 Φ hc (one_point_embedding_nonzero s), norm_squared_identity_shifted_map_pairing_identities_3 Φ hc (basis_ne_zero_x 0)])
    (fun s s' h => pairing_independence Φ hb' h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith

end fast_growing_structure
theorem half_square_le_eval_sq : X.S ^ 2 / 2 ≤ p_adic_norm_formula Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ :=
    orbit_fixed_point_extension (⟨M, a.comp (reindex_hom_x p nat_succ_embedding), hM⟩ : equivariant_module K (eventually_basis_fixing_subgroup p)) Φ.b fun g => Φ.action_fixes_b g
  have h₁ := half_square_le_eval_plus_distance Φ hM hc hb'
  have h₂ := coboundary_pairing_two_points_nonpositive Φ hc hb'
  linarith

theorem exists_inverse_of_two_mod_p_pow (hb : p_adic_norm_formula Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ^ 2 ≤ X.S ^ 2 / 2) {a' : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
    (c : equivariant_matroid_morphism (a.comp (reindex_hom_x p nat_succ_embedding)) a')
    {b' : N.F} (hc : finite_strict_complete_distance.asymptotic_cone_structure c.tochain_transfer_class Φ.b b') (hb' : ∀ g, a'.to_module_map g b' = b') :
    ∃ Q : single_map_equivalence_data a', (∀ v, Q.F v = c.to_module_map (Φ.H v) ⊞₂ b') ∧ Q.support_function_maximizer_membership ∧
      (p ^ 2 + 1) * p_adic_norm_formula (Q.F (e p 0)) ^ 2 ≤ norm_at_infty (fun s => Q.F (one_point_to_finsupp s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.to_module_map (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : full_equivalence_data a, Φ.bounded_pairwise_condition G 0 →
        ∃ G' : full_equivalence_data a', c.perm_preserves_agreement_sets (G.lift_zmod_equidistribution_approximation nat_succ_embedding) G' ∧ Q.bounded_pairwise_condition G' := by
  have hbl : p_adic_norm_formula Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (half_square_le_eval_sq Φ hM)
  have height_zero_one_bound_2 : fin_sum_inclusion (transcendental_witness Φ c b' (e p 0)) (transcendental_witness Φ c b' (e p 1)) = 0 :=
    le_antisymm (coboundary_pairing_two_points_nonpositive Φ hc hb') (by linarith [half_square_le_eval_plus_distance Φ hM hc hb'])
  have star := quadratic_bound_for_shifted_eval Φ hM hc
  rw [hbl, show X.S ^ 2 - 2 * (X.S ^ 2 / 2) = 0 by ring, mul_zero, add_zero] at star
  have hn : ∀ s, p_adic_norm_formula (transcendental_witness Φ c b' (one_point_to_finsupp s)) ^ 2 = p_adic_norm_formula (transcendental_witness Φ c b' (e p 0)) ^ 2 := fun s => by
    rw [norm_squared_identity_shifted_map_pairing_identities_3 Φ hc (one_point_embedding_nonzero s), norm_squared_identity_shifted_map_pairing_identities_3 Φ hc (basis_ne_zero_x 0)]
  have flat := projection_equality_under_orthogonality (fun s => transcendental_witness Φ c b' (one_point_to_finsupp s)) hn
    (fun s s' h => (pairing_independence Φ hb' h).trans height_zero_one_bound_2) star (a := OnePoint.infty)
    (b := ((1 : ZMod p) : OnePoint (ZMod p))) (s := ((0 : ZMod p) : OnePoint (ZMod p)))
    (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
  simp only [one_point_to_finsupp, one_smul, zero_smul, add_zero] at flat
  let Q : single_map_equivalence_data a' :=
    { F := transcendental_witness Φ c b'
      module_map_equiv := fun g d hd => action_commutes_with_construction_shifted_map_pairing_identities Φ hb' g hd
      f_map_smul := fun r d hr => by simp only [transcendental_witness, Φ.h_map_smul r d hr]
      mean := coboundary_value_zero Φ hc
      inner_product_zero := height_zero_one_bound_2
      f_add_indep_swap := by rw [op_commutativity, flat, op_commutativity] }
  refine ⟨Q, fun v => rfl, fun ξ hξ => coboundary_pairing_nonpositive Φ hc hb' hξ, star, ?_, ?_⟩
  · have matrix_right_inverse : X.pairwise_condition_abbreviation 1 Φ.b := g_holds_for_all_successors Φ (x_mem_level_zero_if Φ le_rfl) 0
    have e1 := (coboundary_pairing_decomposition Φ hc (dual_pair_predicate_holds X 1) matrix_right_inverse (x_mem_level_zero_if Φ (i := 1) (by norm_num))).2
    have bound_iterated : fin_sum_inclusion Φ.b (X.f 1) = 0 := (b_orthogonal_to_f_and_h_successors Φ (x_mem_level_zero_if Φ le_rfl) 0).1
    change dist (transcendental_witness Φ c b' (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.tochain_transfer_class.to_module_map (X.f 1)) ^ 2 = _
    rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, inner_smul_right_normed_cone_structure, inverse_isometry_preserves_norm, X.F_d_equals_f0 (basis_ne_zero_x 1), e1, bound_iterated, f1_decomposition,
      norm_squared_identity_shifted_map_pairing_identities_3 Φ hc (basis_ne_zero_x 0), H0_norm_squared_eq, size_squared_decomposition hM X, b_squared_expansion Φ, hbl]
    push_cast
    ring
  · intro G hG
    have ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((G.lift_zmod_equidistribution_approximation nat_succ_embedding).f 0) ((G.lift_zmod_equidistribution_approximation nat_succ_embedding).h 0) := dual_pair_predicate_holds _ 0
    have diophantine_approximation_property_holds_integral_extension_automorphism : (G.lift_zmod_equidistribution_approximation nat_succ_embedding).pairwise_condition_abbreviation 0 Φ.b := by
      simpa [full_equivalence_data.pairwise_condition_abbreviation] using
        ((bounded_pairwise_condition.g_level_zero_properties Φ hG).2 (e p 0) (dual_eval_map p 0) (basis_vector_is_finite_support 0) (by simp)).1
    have hH : ∀ i ≤ 1, (G.lift_zmod_equidistribution_approximation nat_succ_embedding).pairwise_condition_abbreviation 0 (Φ.H (e p i)) := fun i hi => by
      interval_cases i
      · simpa [full_equivalence_data.pairwise_condition_abbreviation] using bounded_pairwise_condition.x_mem_level_zero_if Φ hG (i := 1) (by norm_num)
      · simpa [full_equivalence_data.pairwise_condition_abbreviation] using (joint_vanishing_and_relation_at_nonzero_index Φ (bounded_pairwise_condition.x_mem_level_zero_if Φ hG le_rfl) (basis_ne_zero_x 1)
          (basis_vector_is_finite_support 0) (v := e p 0) (by simp) (by simp)).1
    obtain ⟨o, -, -⟩ := morphism_preserves_relations hc ho diophantine_approximation_property_holds_integral_extension_automorphism
    exact ⟨_, map_is_related_to_image_under_distance_map c o, (coboundary_pairing_decomposition Φ hc ho diophantine_approximation_property_holds_integral_extension_automorphism (hH 0 (by norm_num))).1,
      (coboundary_pairing_decomposition Φ hc ho diophantine_approximation_property_holds_integral_extension_automorphism (hH 1 le_rfl)).1⟩
end approximation_structure_probabilistic_independence_bounds
theorem approximation_property_over_alg_closed [IsAlgClosed K] (hM : M.lift_sum_formula = 1) {X P : full_equivalence_data a} (hc : all_four_evals_vanish X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * p_adic_norm_formula (P.f 0) ^ 2 ≤ P.scaled_length)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : good_pair_structure_bounded_linear_combination_extremality X P := by
  classical
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have half_sum_def : p_adic_norm_formula (P.half_sum_def OnePoint.infty) ^ 2 = p_adic_norm_formula (P.f 0) ^ 2 / 2 := by
    rw [← norm_sq_eq_sq_norm, P.reflexive_bounded_linear_combination_extremality.equivalent_pair_inner_product_formula, ite_eq_left rfl, f_zero_distance, norm_sq_eq_sq_norm]
  have lift_to_non_T_sigma : P.is_extremal_condition := by
    apply size_squared_lower_bound_implies_special hM
    rw [half_sum_def]
    rw [size_squared_decomposition hM P] at hs
    nlinarith
  refine ⟨hc, lift_to_non_T_sigma, le_antisymm (size_le_distance_to_special hM X lift_to_non_T_sigma) ?_⟩
  have g2 := distance_squared_formula_bounded_linear_combination_extremality_3 hc
  have indicator_vec := dist_sq_expansion_normed_cone_structure (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0)
  rw [norm_smul_nnreal, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric] at indicator_vec
  rw [f_zero_distance] at g2
  push_cast at indicator_vec
  have g_at_base : 0 ≤ val_power_bound X P := dist_nonneg
  have s0 : 0 ≤ X.S := norm_nonneg_normed_cone_structure_3 _
  nlinarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
