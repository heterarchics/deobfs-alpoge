module

public import Proofs.dual_pair_orthogonality
public import Proofs.normed_cone_level_properties
public import Proofs.scaled_eval_closure
import Proofs.cone_height_quadratic_form
import Proofs.height_pairing_decomposition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_family_cross_orthogonality
open normed_smul_metric_space katet_metric_space full_equivalence_data shifted_map_pairing_identities
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} {d : equivariant_matroid_morphism a b}
  {X Y : full_equivalence_data a} {X' : full_equivalence_data b} (Φ : approximation_structure_probabilistic_independence_bounds Y 0) {B : hilbert_space_like_structure X'} {γ : bounded_measurable_function (p := p)}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem distribution_additive_scaling {x x' z : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map x) (d.to_module_map x'))
    (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x x' z) (t : ℝ≥0) : d.to_module_map (z ⊞₂ t • x) = d.to_module_map z ⊞₂ t • d.to_module_map x := by
  have k := (relation_triple_preserved_under_embedding d.tochain_transfer_class h hz).2.1
  simp only [equivariant_matroid_morphism.to_module_map] at k ⊢
  rw [inverse_isometry_additive_under_condition _ (le_of_eq (by rw [inverse_isometry_preserves_smul, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, k])), inverse_isometry_preserves_smul]
theorem distribution_of_map_formula {Y' : full_equivalence_data b} (hY : d.perm_preserves_agreement_sets Y Y') :
    d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing = d.to_module_map Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  rw [approximation_structure_probabilistic_independence_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing, distribution_additive_scaling hY.transitive_via.symm
    (cone_membership_of_base Φ (nonpositive_implies_positive_cone (Φ.phi_from_scaled 0 (by norm_num)))).symm, hY.2]
theorem sig_decomposition_with_Y_prime {Y' : full_equivalence_data b} (hY : d.perm_preserves_agreement_sets Y Y') :
    d.to_module_map Φ.sig = d.to_module_map Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  have hV := morphism_preserves_V_orthogonal_family_cross_orthogonality hY
  rw [approximation_structure_probabilistic_independence_bounds.sig, distribution_additive_scaling (hV.1 ▸ hV.2 ▸ Y'.V_V_prime_orthogonal.symm) Φ.eventually_valuation_on_complement.1.symm, hV.2]
variable [IsAlgClosed K] (hM : M.lift_sum_formula = 1) (hN : N.lift_sum_formula = 1)
include hN in
theorem basis_membership_shifted_index (hX : d.perm_preserves_agreement_sets X X') (hK : Φ.bounded_pairwise_condition X 0) (B : hilbert_space_like_structure X') (i : ℕ) :
    is_orthogonal_family B (i + 1) (d.to_module_map Φ.b) := by
  intro δ
  have step := fun t => (B.lift_zmod_equidistribution_approximation hN nat_succ_embedding).transitive_via hN ((d.to_module_map Φ.b).step t) (fun v φ hφ boolean_component_weight => by
    have hv' : lmap_domain_finsupp nat_succ_embedding v ≠ 0 := fun h => boolean_component_weight (by rw [← restrict_embed_inverse nat_succ_embedding, h, map_zero])
    have weight_inverse_exists := X'.F_H_compatibility (hφ.comap_domain_linear nat_succ_embedding) (d := lmap_domain_finsupp nat_succ_embedding v) (by rwa [restrict_embed_inverse])
    change step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X'.F (lmap_domain_finsupp nat_succ_embedding v)) (X'.H (comap_domain_linear nat_succ_embedding φ)) _
    rw [hX.F hv', hX.H (hφ.comap_domain_linear nat_succ_embedding)] at weight_inverse_exists ⊢
    exact (relation_triple_preserved_under_embedding d.tochain_transfer_class weight_inverse_exists ((hK.g_level_zero_properties Φ).2 v φ hφ boolean_component_weight).1).1 t) δ (e p i) (dual_eval_map p i)
    (basis_vector_is_finite_support i) (by simp)
  have hf := galois_descent_heights.pairing_vanishes_by_induction (fun t => (step t).1) (F_d_vanishes _ (basis_ne_zero_x i))
  have hh := galois_descent_heights.pairing_vanishes_by_induction (fun t => (step t).2) (H_phi_vanishes _ (basis_vector_is_finite_support i))
  rw [B.commutes_with_basis_map_pairwise_distance_and_global_maps_3, ← full_equivalence_data.f, reindex_f_eq] at hf
  rw [B.commutes_with_basis_map_pairwise_distance_and_global_maps_3, ← full_equivalence_data.h, reindex_h_commutes] at hh
  exact ⟨(dual_pair_predicate_holds _ (nat_succ_embedding i)).zeta_triple_ordering_one (by rw [hf, hh, add_zero]), hf⟩
include hM in
theorem H0_decomposition_and_orthogonality {P : N.F} (h0 : fin_sum_inclusion (d.to_module_map Φ.b) P = 0) (h₁ : p_adic_norm_formula P ^ 2 ≤ fin_sum_inclusion (d.to_module_map Φ.H₀) P)
    (h₂ : p_adic_norm_formula P ^ 2 = (p + 1) ^ 2 * p_adic_norm_formula (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    p_adic_norm_formula Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ^ 2 = Y.S ^ 2 / 2 ∧ d.to_module_map Φ.H₀ = d.to_module_map Φ.b ⊞₂ P ∧
      fin_sum_inclusion (d.to_module_map Φ.H₀) (d.to_module_map Φ.b) = fin_sum_inclusion Φ.H₀ Φ.b := by
  have bounded_of_succ : ∀ z, p_adic_norm_formula (d.to_module_map z) = p_adic_norm_formula z := inverse_isometry_preserves_norm _
  have hQ : p_adic_norm_formula (d.to_module_map Φ.b ⊞₂ P) ^ 2 = p_adic_norm_formula Φ.b ^ 2 + p_adic_norm_formula P ^ 2 := by rw [norm_sq_expansion, h0, bounded_of_succ]; ring
  have hx : p_adic_norm_formula (d.to_module_map Φ.H₀) ^ 2 = Y.scaled_length := by rw [bounded_of_succ, Φ.H0_norm_squared_eq]
  have lb : _ ≤ fin_sum_inclusion (d.to_module_map Φ.H₀) (d.to_module_map Φ.b) := inverse_isometry_distance_increases _ _ _; have := quadratic_form_at_base_point Φ (basis_ne_zero_x 0)
  have := size_squared_decomposition hM Y; have := Φ.b_squared_expansion; have := Φ.half_square_le_eval_sq hM
  have eq := op_characterization (w := d.to_module_map Φ.H₀) ((pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)
    two_ne_zero).1 (by linarith)) (by linarith)
  have up := additive_pairing (d.to_module_map Φ.H₀) (d.to_module_map Φ.b) P
  have n := congrArg (fun z => p_adic_norm_formula z ^ 2) eq
  rw [← eq, norm_sq_eq_sq_norm] at up
  exact ⟨by linarith, eq, by linarith⟩
omit [IsAlgClosed K] in
theorem butterfly_exchange_law {u : N.F} (h₁ : is_orthogonal_family B 1 u) :
    u ⊞₂ (B.is_orthogonal_to_span_generalized γ.nat_ceil_bound_bounded_arithmetic_instances_3).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.is_orthogonal_to_span_generalized γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.is_orthogonal_to_span_generalized γ).h 0 ⊞₂ B.tag_of γ.op_a γ.op_b 1 := by
  rw [← smul_p_component_bounds B γ 1, V', box_equivariant]
  generalize ((p : ℝ≥0) + 1) / 2 = t
  have o := dual_pair_predicate_holds (B.is_orthogonal_to_span_generalized γ) 1
  have o' := o.symm.smul t
  have k := fun {x} (hx : (B.is_orthogonal_to_span_generalized γ).pairwise_condition_abbreviation 1 x) => o.symm.mirror_smul_pair hx.symm t
  have c := dual_pair_Y_f (B.sub_right_in γ.nat_ceil_bound_bounded_arithmetic_instances_3 γ) 1 1
  have l := o.mirror_smul_x (dual_pair_Y_h (B.sub_right_in γ γ) 1 0) t
  rw [← o'.smooth_add_assoc (k (o.between_add_closed (h₁ γ).1 c)) (k l),
    ← o'.smooth_add_assoc (k (o.between_add_closed (h₁ γ).1 l)) (k c)]
  congr 1
  rw [op_commutativity, ← (dual_pair_predicate_holds _ 1).smooth_add_assoc
    ((dual_pair_predicate_holds _ 1).mirror_smul_x (dual_pair_Y_h (B.sub_right_in γ γ.nat_ceil_bound_bounded_arithmetic_instances_3) 1 0) t) (h₁ γ.nat_ceil_bound_bounded_arithmetic_instances_3).1, op_commutativity _ u]
include hM hN in
theorem exists_geodesic_segment (hX : d.perm_preserves_agreement_sets X X') (hK : Φ.bounded_pairwise_condition X 0) (hγ : d.perm_preserves_agreement_sets Y (B.is_orthogonal_to_span_generalized γ))
    (h₁ : p_adic_norm_formula ((B.is_orthogonal_to_span_generalized γ.nat_ceil_bound_bounded_arithmetic_instances_3).f 1) ^ 2 ≤ fin_sum_inclusion (d.to_module_map Φ.H₀) ((B.is_orthogonal_to_span_generalized γ.nat_ceil_bound_bounded_arithmetic_instances_3).f 1))
    (h₂ : p_adic_norm_formula ((B.is_orthogonal_to_span_generalized γ.nat_ceil_bound_bounded_arithmetic_instances_3).f 1) ^ 2 =
      (p + 1) ^ 2 * p_adic_norm_formula (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    p_adic_norm_formula Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ^ 2 = Y.S ^ 2 / 2 ∧ d.to_module_map Φ.H₀ = d.to_module_map Φ.b ⊞₂ (B.is_orthogonal_to_span_generalized γ.nat_ceil_bound_bounded_arithmetic_instances_3).f 1 ∧
      fin_sum_inclusion (d.to_module_map Φ.H₀) (d.to_module_map Φ.b) = fin_sum_inclusion Φ.H₀ Φ.b ∧
      d.to_module_map Φ.sig = d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ⊞₂ B.tag_of γ.op_a γ.op_b 1 ∧
      ∀ δ i, 1 ≤ i → (B.is_orthogonal_to_span_generalized δ).pairwise_condition_abbreviation i (d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing) ∧ fin_sum_inclusion (d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing) ((B.is_orthogonal_to_span_generalized δ).f i) = 0 := by
  have hb := basis_membership_shifted_index Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := H0_decomposition_and_orthogonality Φ hM ((hb 0 γ.nat_ceil_bound_bounded_arithmetic_instances_3).2) h₁ h₂
  refine ⟨e₁, e₂, e₃, by rw [sig_decomposition_with_Y_prime Φ hγ, e₂, butterfly_exchange_law (hb 0), ← distribution_of_map_formula Φ hγ], fun δ i hi => ?_⟩
  rcases i with _ | j; · omega
  rw [distribution_of_map_formula Φ hγ]
  exact ((hb j).box ((h_component_orthogonal_family B γ (Nat.succ_ne_zero j).symm).smul _)) δ
end entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_family_cross_orthogonality
