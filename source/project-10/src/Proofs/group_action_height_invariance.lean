module

public import Proofs.probabilistic_independence_bounds
public import Proofs.spectral_sum_isometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X G : full_equivalence_data a} {ε : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X ε)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem nonpositive_implies_condition {i : ℕ} {z : M.F} (h : negative_inner_sum (G.f i) (G.h i) z ≤ 0) : G.pairwise_condition_abbreviation i z :=
  (f_h_dependent G i).zeta_map_compl_le_sup (neg_nonpos.1 h)
theorem action_on_H0_equals_Hj {g : eventually_basis_fixing_subgroup p} {j : finsupp_zmod_p p} (hg : g.1 (e p 0) = j) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) Φ.H₀ = Φ.H j := by
  rw [Φ.module_map_eq _ _ (basis_ne_zero_x 0), hg]
theorem invariant_vector_equality {z : M.F} (hz : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) z = z) {j : finsupp_zmod_p p} (hj : j ≠ 0) :
    inner_product_form (Φ.H j) z = inner_product_form Φ.H₀ z := by
  obtain ⟨g, hg⟩ := weighted_commutes_with_renaming hj
  rw [← action_on_H0_equals_Hj Φ hg, ← action_preserves_distance_shifted_map_pairing_identities a (reindex_hom_x p nat_succ_embedding g) Φ.H₀ z, hz]
theorem h_phi_norm_eq_f_zero {j : finsupp_zmod_p p} (hj : j ≠ 0) : norm_from_origin (Φ.H j) = norm_from_origin Φ.H₀ := by
  obtain ⟨g, hg⟩ := weighted_commutes_with_renaming hj
  rw [← action_on_H0_equals_Hj Φ hg, norm_preserving_map_preserves_norm]
theorem pairing_Hj_with_b_equals_b_squared {j : finsupp_zmod_p p} (hj : j ≠ 0) : inner_product_form (Φ.H j) Φ.b = norm_from_origin Φ.b ^ 2 :=
  (invariant_vector_equality Φ Φ.group_action_fixes_b hj).trans (Φ.depends_on_union_smul.norm_limit_eq_norm_first_term 0)
theorem pairing_b_equals_pairing_H0_under_invariance {z z' : M.F} (hz : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) z = z) (hz' : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) z' = z')
    (le : inner_product_form Φ.b z + inner_product_form Φ.b z' ≤ 0) (h : inner_product_form Φ.H₀ z + inner_product_form Φ.H₀ z' = 0) : inner_product_form Φ.b z = inner_product_form Φ.H₀ z := by
  have h₁ : inner_product_form Φ.H₀ z ≤ inner_product_form Φ.b z :=
    Φ.depends_on_union_smul.limit_preserves_ball_bound (Eventually.of_forall fun n => (invariant_vector_equality Φ hz (basis_ne_zero_x n)).ge)
  have h₂ : inner_product_form Φ.H₀ z' ≤ inner_product_form Φ.b z' :=
    Φ.depends_on_union_smul.limit_preserves_ball_bound (Eventually.of_forall fun n => (invariant_vector_equality Φ hz' (basis_ne_zero_x n)).ge)
  linarith
theorem b_and_H0_share : Φ.b.step_mean = Φ.H₀.step_mean := by
  have h : ∀ n, (Φ.H (e p n)).step_mean = Φ.H₀.step_mean := fun n => by
    obtain ⟨g, hg⟩ := weighted_commutes_with_renaming (basis_ne_zero_x (p := p) n)
    rw [← action_on_H0_equals_Hj Φ hg, norm_preserving_map_preserves_shifted_map_pairing_identities_2]
  have key : ∀ c : ℝ, c * Φ.H₀.step_mean ≤ c * Φ.b.step_mean := fun c => by
    rw [← step_function_structure_entropy_decomposition_determinant.pairing_const_left c Φ.b, dist_symm_normed_cone_structure]
    exact Φ.depends_on_union_smul.limit_preserves_ball_bound (Eventually.of_forall fun n => by rw [dist_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.pairing_const_left, h n])
  linarith [key 1, key (-1)]

theorem G_preserves_Hj_from_H0 (h : G.pairwise_condition_abbreviation 0 Φ.H₀) {j : finsupp_zmod_p p} (hj : j ≠ 0) : G.pairwise_condition_abbreviation 0 (Φ.H j) := by
  obtain ⟨g, hg⟩ := weighted_commutes_with_renaming hj
  have := norm_preserving_map_preserves_shifted_map_pairing_identities_3 a (reindex_hom_x p nat_succ_embedding g) h
  rwa [action_f_zero_is_fixed, action_h_zero_is_fixed, action_on_H0_equals_Hj Φ hg] at this
theorem G_preserves_b_from_H0 (h : G.pairwise_condition_abbreviation 0 Φ.H₀) : G.pairwise_condition_abbreviation 0 Φ.b :=
  Φ.depends_on_union_smul.limit_in_closed_set (mirror_set_is_sublattice (f_h_dependent G 0)) (Eventually.of_forall fun n => G_preserves_Hj_from_H0 Φ h (basis_ne_zero_x n))
theorem pairing_b_at_Gf0_equals_pairing_H0_at_Gf0 (h : G.pairwise_condition_abbreviation 0 Φ.H₀) : inner_product_form Φ.b (G.f 0) = inner_product_form Φ.H₀ (G.f 0) :=
  pairing_b_equals_pairing_H0_under_invariance Φ (action_f_zero_is_fixed G) (action_h_zero_is_fixed G) ((f_h_dependent G 0).mirror_inner_product_nonpos _) ((f_h_dependent G 0).index_map_fin3_to_fin7 h)

section support_function_maximizer_membership
variable (h : G.pairwise_condition_abbreviation 2 Φ.H₀)
include h
theorem orthogonality_and_pairing_Hj_with_GH {j v : finsupp_zmod_p p} {ψ : monic_homogeneous_degree_condition p} (hj : j ≠ 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h0 : ψ j = 0) (boolean_component_weight : ψ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (G.F (lmap_domain_finsupp nat_succ_embedding v)) (G.H (comap_domain_linear nat_succ_embedding ψ)) (Φ.H j) ∧ inner_product_form (Φ.H j) (G.H (comap_domain_linear nat_succ_embedding ψ)) = inner_product_form Φ.H₀ (G.h 2) := by
  obtain ⟨g, hg₀, hg₁, hg₂⟩ := exists_frame_from_independent_pair (v := (ψ v)⁻¹ • v) hj hψ h0 (by simp [boolean_component_weight])
  have h₁ := norm_preserving_map_preserves_shifted_map_pairing_identities_3 a (reindex_hom_x p nat_succ_embedding g) h
  have h₂ := action_preserves_distance_shifted_map_pairing_identities a (reindex_hom_x p nat_succ_embedding g) Φ.H₀ (G.h 2)
  rw [action_h_successor_via_H G g 1, hg₂, action_on_H0_equals_Hj Φ hg₀] at h₁ h₂
  rw [action_f_successor_via_F G g 1, hg₁, F_invariant_under_scalar G boolean_component_weight] at h₁
  exact ⟨h₁, h₂⟩
theorem pairing_H0_at_Gh2_is_zero : inner_product_form Φ.H₀ (G.h 2) = 0 := by
  have key := fun i : ℕ => orthogonality_and_pairing_Hj_with_GH Φ h (v := e p (i + 1)) (basis_ne_zero_x 0) (dual_basis_finite_support (i + 1)) (by simp)
    (by simp)
  simp only [embed_shift_commutes, restrict_shift_commutes] at key
  exact constant_eval_implies_zero G (nat_succ_embedding.trans nat_succ_embedding) (fun i => (key i).1) fun i => (key i).2
theorem orthogonality_and_pairing_Hj_with_GH_zero {j v : finsupp_zmod_p p} {ψ : monic_homogeneous_degree_condition p} (hj : j ≠ 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h0 : ψ j = 0) (boolean_component_weight : ψ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (G.F (lmap_domain_finsupp nat_succ_embedding v)) (G.H (comap_domain_linear nat_succ_embedding ψ)) (Φ.H j) ∧ inner_product_form (Φ.H j) (G.H (comap_domain_linear nat_succ_embedding ψ)) = 0 :=
  (orthogonality_and_pairing_Hj_with_GH Φ h hj hψ h0 boolean_component_weight).imp_right fun h₁ => h₁.trans (pairing_H0_at_Gh2_is_zero Φ h)
theorem relation_G_F_G_H_b {v : finsupp_zmod_p p} {ψ : monic_homogeneous_degree_condition p} (hψ : is_nonzero_vanishing_eventually p ψ) (boolean_component_weight : ψ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (G.F (lmap_domain_finsupp nat_succ_embedding v)) (G.H (comap_domain_linear nat_succ_embedding ψ)) Φ.b := by
  refine Φ.depends_on_union_smul.limit_in_closed_set (mirror_set_is_sublattice (relation_F_H_nonvanishing G hψ boolean_component_weight)) ?_
  filter_upwards [hψ.2] with n hn
  exact (orthogonality_and_pairing_Hj_with_GH_zero Φ h (basis_ne_zero_x n) hψ hn boolean_component_weight).1
theorem G_preserves_b_at_successor (i : ℕ) : G.pairwise_condition_abbreviation (i + 1) Φ.b := by
  simpa using relation_G_F_G_H_b Φ h (v := e p i) (dual_basis_finite_support i) (by simp)
theorem pairing_b_with_GF_GH_vanishes {v : finsupp_zmod_p p} {ψ : monic_homogeneous_degree_condition p} (hψ : is_nonzero_vanishing_eventually p ψ) (boolean_component_weight : ψ v ≠ 0) :
    inner_product_form Φ.b (G.F (lmap_domain_finsupp nat_succ_embedding v)) = 0 ∧ inner_product_form Φ.b (G.H (comap_domain_linear nat_succ_embedding ψ)) = 0 := by
  have move : ∀ {v : finsupp_zmod_p p} {ψ : monic_homogeneous_degree_condition p}, is_nonzero_vanishing_eventually p ψ → ψ v ≠ 0 → inner_product_form Φ.b (G.H (comap_domain_linear nat_succ_embedding ψ)) = inner_product_form Φ.b (G.h 1) :=
    fun {v ψ} hψ boolean_component_weight => by
      obtain ⟨g, -, hg⟩ := exists_g_with_psi_at_zero (v := (ψ v)⁻¹ • v) hψ (by simp [boolean_component_weight])
      rw [← action_preserves_distance_shifted_map_pairing_identities a (reindex_hom_x p nat_succ_embedding g) Φ.b (G.h 1), Φ.group_action_fixes_b, action_h_successor_via_H G g 0, hg]
  have h₁ : inner_product_form Φ.b (G.h 1) = 0 := constant_eval_implies_zero G nat_succ_embedding (G_preserves_b_at_successor Φ h) fun i => by
    simpa using move (v := e p i) (dual_basis_finite_support i) (by simp)
  have h₂ := (relation_F_H_nonvanishing G hψ boolean_component_weight).relation_implies_negation (relation_G_F_G_H_b Φ h hψ boolean_component_weight)
  rw [move hψ boolean_component_weight, h₁] at h₂ ⊢
  exact ⟨neg_eq_zero.1 h₂.symm, rfl⟩
theorem pairing_b_with_Gf_Gh_vanishes (i : ℕ) : inner_product_form Φ.b (G.f (i + 1)) = 0 ∧ inner_product_form Φ.b (G.h (i + 1)) = 0 := by
  simpa using pairing_b_with_GF_GH_vanishes Φ h (v := e p i) (dual_basis_finite_support i) (by simp)
end support_function_maximizer_membership

end entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
