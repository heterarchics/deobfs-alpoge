module

public import Proofs.surjective_isometry_units
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.kernel_equivariance_local

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3}

theorem field_surj_onto.F_map_mean_zero {u : A.M.F} (h : field_surj_onto A u) : u.step_mean = 0 := by
  obtain ⟨x, hx, rfl⟩ := h
  exact (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hx).1

theorem field_surj_onto.smul {u : A.M.F} (h : field_surj_onto A u) (t : ℝ≥0) : field_surj_onto A (t • u) := by
  obtain ⟨x, hx, rfl⟩ := h
  by_cases ht : t = 0
  · subst ht
    refine ⟨path_x.zero_2, ⟨∅, path_x.monotone_on_empty⟩, ?_⟩
    rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    exact A.toadmissible_structure_entropy_decomposition_determinant.B_F_zero_is_zero
  · refine ⟨x.scaling t, ?_, A.toadmissible_structure_entropy_decomposition_determinant.scale t x ht hx⟩
    obtain ⟨I, h_fx⟩ := hx
    exact ⟨I, h_fx.scaling (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem to_is_integral {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) : field_surj_onto A (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant Z) := by
  exact ⟨_, kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩

theorem element_of_type_B_satisfies_property (B : partition_block) : field_surj_onto A (B.tag_negate A.toadmissible_structure_entropy_decomposition_determinant) := by
  have hg : is_renaming_perm B.g.1 := B.g.2
  exact ⟨(path_x.transcendence_degree ⊤ B.I).move B.g.1, (top_level_finset_satisfies_property B.I).move hg, (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_embedding_admissible_group_action B.g (top_level_finset_satisfies_property B.I)).symm⟩

theorem field_surj_onto.equiv_instance (hI : isometry_on_units A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : field_surj_onto A u) (h' : field_surj_onto A u') :
    dist ((A.pl ℓ).base_point u) ((A.pl ℓ).base_point u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨x', hx', rfl⟩ := h'
  rw [hI ℓ x x' hx hx', zero_component_implies_identity_additive_combinatorics_sieve (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hx).1, zero_component_implies_identity_additive_combinatorics_sieve (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hx').1]

theorem field_surj_onto.pl_scaled_distance_identity (hI : isometry_on_units A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : field_surj_onto A u)
    (h' : field_surj_onto A u') (t : ℝ≥0) :
    dist ((A.pl ℓ).base_point (t • u)) ((A.pl ℓ).base_point (t • u')) = t * dist u u' := by
  rw [(h.smul t).equiv_instance hI ℓ (h'.smul t), normed_smul_metric_space.dist_smul_nnreal]

end additive_combinatorics_sieve
