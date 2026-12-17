import Proofs.specialization_height_bounds_2
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B ideal_saturation_main_theorems.C ideal_saturation_main_theorems.K.field_data

namespace ideal_saturation_main_theorems.L

theorem computable_height_bound_from_gauge_data : structure_gauge_data → ideal_height_one_spectrum_bound → finite_set_of_ideals_over_base_field → F.poly_ring_map_commutes → G.valuation_ring_inclusion_valuation_subalgebra_implications → G.valuation_ring_inclusion_dim2 → G.ideal_property_implication → G.finite_ideal_selection →
    computable_height_bound.effective_bounded_finiteness := by
  rintro o ⟨f, hf, sz⟩ ⟨g, hg, bound_card_product_function_space⟩ nonarchimedean_valuation_sum_bound am coeff_map_sum ge conditional_select
  refine ⟨fun σ => f σ + g σ, ((o.closure_under_arithmetic_2 _ _).2 hf hg).1, ?_⟩
  rintro N n d K _ _ S _ rfl
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have c0 : 0 ≤ derivation_frame_existence.computable_ideal_enumeration.computable_cond S := add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun v _ =>
    Real.log_natCast_nonneg _)) ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)
  have up : ∀ c ≤ f (N + d) + g (N + d), (2 * finrank ℚ K : ℝ) ^ c * derivation_frame_existence.computable_ideal_enumeration.computable_cond S ≤
      ((2 * finrank ℚ K) ^ (f (N + d) + g (N + d)) : ℕ) * derivation_frame_existence.computable_ideal_enumeration.computable_cond S := fun c l =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right r1 l) c0
  have gt_implies_trivial_gt : ∀ I : Ideal (exponential_map_posdef N K), effective_ideal_finiteness.well_behaved_ideal_effective_ideal_finiteness n d I → effective_ideal_finiteness.generic_position_outside_finite_set n S I → bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S I :=
    fun I i h => ⟨i.1, i.2.1, i.2.2, nonarchimedean_valuation_sum_bound N n d K S I i.1 i.2.1 h⟩
  obtain ⟨T, c, h⟩ := bound_card_product_function_space _ N n d K S le_rfl
  have c' := c.trans (Real.exp_le_exp.2 (up _ (Nat.le_add_left _ _)))
  obtain ⟨gen, iso⟩ := G.ideal_equivalence_from_properties am coeff_map_sum ge (N := N) (n := n) (d := d) (K := K)
  obtain ⟨T', l, h'⟩ := conditional_select N K {I | valuation_ring_ideal_equivalence.is_special_submodule n d I ∧ effective_ideal_finiteness.generic_position_outside_finite_set n S I} T fun I k => h I (gt_implies_trivial_gt I (gen I k.1) k.2)
  refine ⟨fun I i k => finrank_bound_by.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (up _ (Nat.le_add_right _ _))
    (sz _ N n d K S le_rfl I (gt_implies_trivial_gt I i k)), ⟨T, c', fun I i k => h I (gt_implies_trivial_gt I i k)⟩, T', (Nat.cast_le.2 l).trans c', fun I a b => ?_⟩
  obtain ⟨J, m, k, R, _, _, x, x', e, e'⟩ := h' I ⟨a, b⟩
  exact ⟨J, m, R, _, _, x, x', e, e', iso I J R x x' a k.1 e e'⟩

end ideal_saturation_main_theorems.L
