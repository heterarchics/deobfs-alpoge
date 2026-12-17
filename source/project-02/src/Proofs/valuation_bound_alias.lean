import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem valuation_bound_implication_alias : valuation_bound_implication_valuation_residue_field_approximation := by
  intro hC hK L Ω F _ _ _ _ _ _ b S V hb hV β hβ C t g g' ht
  have k := hK L Ω F b S V hb hV
  have t0 : t ≠ 0 := by rintro rfl; exact ht.2 (by simp)
  obtain ⟨u, u0, hu, u1, primrec_snd_unpair⟩ : ∃ u : F, u ≠ 0 ∧ (∀ x, C x → x.to_fin_conversion u = 0) ∧ V.v β.1 u = 1 ∧ V.v (S.H_dominates_image β).1 u < 1 := by
    obtain ⟨c, hc⟩ := k.scale β.1 t t0
    have c0 : c ≠ 0 := by rintro rfl; simp at hc
    have h0 : c • t ≠ 0 := smul_ne_zero c0 t0
    have h1 : ∀ x, C x → x.to_fin_conversion (c • t) = 0 := fun x hx => by
      rw [Algebra.smul_def, x.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base c0, ht.1 x hx]
    have h2 : V.v (S.H_dominates_image β).1 (c • t) ≠ 1 := fun h => ht.2 (by
      rw [← hc, k.smul, k.smul] at h
      exact (mul_left_cancel₀ (by simpa using c0) h).symm)
    rcases h2.lt_or_gt with h | h
    · exact ⟨_, h0, h1, hc, h⟩
    · exact ⟨_, inv_ne_zero h0, fun x hx => by rw [x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio h0, h1 x hx, neg_zero], by simp [hc],
        by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  have kernel_intersection_below_degree : ∀ a ∈ V.Loc β C, V.v (S.H_dominates_image β).1 a < 1 → V.divisibility_at_point β a := fun a ha h =>
    (relation_iff_vanishing hC).2 ⟨ha.2.1, (g.value a ha).1, by
      rw [ev_agree_on_loc hb g g' ha]; exact ((relation_iff_vanishing hC).1 (integral_lt_one_implies_integral_point hV h)).2.2⟩
  have poly_f := (hV.red_ne_zero_iff_val_eq_one u1.le).1 u1
  have he := (β.2.iff_le_valuation poly_f).1 (kernel_intersection_below_degree u ⟨fun x hx => Or.inr (hu x hx).ge, u1.le, primrec_snd_unpair.le⟩ primrec_snd_unpair).2
  have p2 : 0 < V.v (S.H_dominates_image β).1 u := by simpa [pos_iff_ne_zero] using u0
  refine ⟨_, p2, fun a ha h1 => not_lt.1 fun h => ?_⟩
  obtain ⟨e, coroot_commutes_with_other_e⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans he)
  have valuation_subalgebra_aeval : V.red β.1 a ≠ 0 := fun h0 => by
    rw [h0, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at h1
    exact zero_ne_one h1
  have hp : V.v β.1 (a ^ e) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le ha.2.1
  have h2 : V.v (S.H_dominates_image β).1 (a ^ e / u) < 1 := by
    rw [map_div₀, div_lt_one₀ p2, map_pow]
    exact (pow_le_of_le_one zero_le ha.2.2 (by omega)).trans_lt h
  have h3 := (kernel_intersection_below_degree (a ^ e / u) ⟨fun x hx => ?_, by rwa [map_div₀, u1, div_one], h2.le⟩ h2).2
  · rw [hV.red_div hp u1, hV.red_pow_nat ha.2.1, β.2.iff_le_valuation (div_ne_zero (pow_ne_zero _ valuation_subalgebra_aeval) poly_f),
      β.2.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio (pow_ne_zero _ valuation_subalgebra_aeval) poly_f, β.2.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio valuation_subalgebra_aeval, h1, coroot_commutes_with_other_e] at h3
    omega
  · simpa [div_eq_mul_inv] using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (x.place_vanishes_at_power hC (ha.1 x hx) e) (x.integral_inv_of_unit_residue hC u0 (hu x hx))

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
