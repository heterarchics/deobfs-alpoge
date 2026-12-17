import Proofs.clifford_anticommutator
set_option autoImplicit false

namespace derivation_frame_existence.spectral_sl2_analytic
open MvPolynomial
variable {ι S : Type} [Fintype ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}
theorem base_case_prop.G_sum {e e' a a' : ι → Module.End ℂ S} (he : ∀ i, auxiliary_data_transcendence_bounded_freeness (e i) (e' i)) (ha : ∀ i, auxiliary_data_transcendence_bounded_freeness (a i) (a' i)) (c : ∀ i, Commute (e' i) (a' i)) :
    auxiliary_data_transcendence_bounded_freeness (∑ i, e i * a i) (∑ i, e' i * a' i) := fun u v => by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(c i).eq, Module.End.mul_apply, Module.End.mul_apply, he i, ha i]
theorem base_case_prop.add (h : auxiliary_data_transcendence_bounded_freeness X X') (h' : auxiliary_data_transcendence_bounded_freeness Y Y') : auxiliary_data_transcendence_bounded_freeness (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h u v, h' u v]
theorem base_case_prop.sub_2 (h : auxiliary_data_transcendence_bounded_freeness X X') (h' : auxiliary_data_transcendence_bounded_freeness Y Y') : auxiliary_data_transcendence_bounded_freeness (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h u v, h' u v]

theorem implication_chain_fock_space_operator_algebra_3 : entropy_admissibility → all_models_satisfy_leibniz_rule → kahler_pair_anticommutation_holds_for_all_models := by
  intro l _ n S _ _ M F
  have l := l n S M
  obtain ⟨⟨a1, a2⟩, ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound⟩, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := subharmonic_constancy.all (subharmonic_constancy.range_x_subset_elim_x_y l F) (D := M.D F) (D' := M.D' F) (P := M.P F) (P' := M.P' F) rfl rfl rfl rfl rfl
  exact ⟨base_case_prop.sub_2 (base_case_prop.G_sum (fun i => M.eval_shift_hom.adj (.inl i)) (fun i => M.ring_hom_preserves_adjoin_membership (pderiv i F)) fun i => (l.em _ _).2.2.2)
      (base_case_prop.G_sum (fun i => M.eval_shift_hom.adj (.inr i)) (fun i => (l.weight_split_3 i).symm) fun i => (l.poly_range_in_domain _ _).2.2.1), box_power,
    base_case_prop.add (base_case_prop.G_sum (fun i => M.eval_shift_hom.adj (.inl i)) l.weight_split_3 fun i => (l.poly_range_in_domain _ _).2.2.2)
      (base_case_prop.G_sum (fun i => M.eval_shift_hom.adj (.inr i)) (fun i => (M.ring_hom_preserves_adjoin_membership (pderiv i F)).symm) fun i => (l.em _ _).2.2.1), box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, c1, c2, (add_comm _ _).trans matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, a2.trans a1.symm⟩
end derivation_frame_existence.spectral_sl2_analytic
