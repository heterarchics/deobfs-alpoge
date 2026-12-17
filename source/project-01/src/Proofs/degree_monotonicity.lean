import Proofs.bounded_degree_composition

set_option autoImplicit false
namespace transcendence_main_conjectures.degree_monotonicity_and_product_forms
open MvPolynomial IntermediateField Set

theorem tag_of {σ σ' : ℕ} (h : σ ≤ σ') {k K : Type} [Field k] [Field K] [Algebra k K] (l : bounded_by_iterate_transcendence_lift_instances σ k K) : bounded_by_iterate_transcendence_lift_instances σ' k K := by
  obtain ⟨n, z, D, m, g, a, b, c, d, e⟩ := l
  exact ⟨n, z, D, m, g, a, b, c, d.trans h, e⟩

theorem step_indicator_diff_orthogonal_pair_lattice_steps {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : derivation_approximation_framework.field_data.main_sieve_estimate δ X) : derivation_approximation_framework.field_data.main_sieve_estimate δ' X :=
  Exists.imp (fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩) c

theorem affine_set {k : Type} [Field k] {N δ : ℕ} (σ : ℕ) {X : Set (Fin N → k)} (c : transcendence_main_conjectures.valuation_dominance_condition_main_multivariable_approximation δ X) : transcendence_main_conjectures.valuation_dominance_condition_main_multivariable_approximation (δ + σ) X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := c
  have l := Nat.le_add_right δ σ
  refine ⟨L, inferInstance, inferInstance, ξ, Fin.append a fun _ => 0, b, W, h1, fun i => ?_, h3.trans l, h4.trans (le_antisymm ?_ ?_), h5, tag_of l reduction_coordinate_height_dichotomy⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (h2 j).trans l
    · rw [Fin.append_right, totalDegree_zero]
      exact Nat.zero_le _
  · exact adjoin.mono _ _ _ (range_subset_iff.2 fun j => ⟨Fin.castAdd σ j, by simp only [Fin.append_left]⟩)
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact subset_adjoin _ _ ⟨j, rfl⟩
    · rw [Fin.append_right, map_zero, zero_div]
      exact IntermediateField.zero_mem _

theorem main_implication_holds_degree_monotonicity_and_product_forms : transcendence_main_conjectures.main_implication_transcendence_main_conjectures := by
  rintro ⟨c, cc, bne⟩ ⟨G, cG, un⟩ phi_preserves_ring_hom_preserves_computable_realization
  obtain ⟨G', h_computable_9, embed_real_vector⟩ := phi_preserves_ring_hom_preserves_computable_realization c cc
  refine ⟨⟨fun σ => G (c σ + σ), cG.comp (Primrec.nat_add.to_comp.comp cc Computable.id), fun k _ _ _ σ N hN t ht K hK X hX on => ?_⟩,
    G', h_computable_9, fun k _ _ _ σ N hN t ht K hK X hX => ?_⟩
  · have l := Nat.le_add_left σ (c σ)
    exact un k (c σ + σ) N (hN.trans l) t ht K (hK.trans (Nat.cast_le.2 l)) X (step_indicator_diff_orthogonal_pair_lattice_steps l hX) (affine_set σ (bne σ k N hN X hX on))
  · obtain ⟨Z, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := embed_real_vector k σ N hN t ht K hK X hX
    refine ⟨Z, term_one_x, total_scale, fun Y hY => ?_⟩
    obtain ⟨i, e, l, l', u, n⟩ := power_p_minus_one_in_closure Y hY
    refine ⟨i, step_indicator_diff_orthogonal_pair_lattice_steps l u, fun o => ?_⟩
    obtain ⟨L, _, _, ξ, W, a, b, d, v⟩ := o
    exact n (bne e k N (hN.trans l') Y u ⟨L, inferInstance, inferInstance, ξ, W, a, b, d, tag_of l' v⟩)
end transcendence_main_conjectures.degree_monotonicity_and_product_forms
