import Proofs.valuation_ball_index

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Matrix

theorem submatrix_subgroup_implies_index_lower_bound : submatrix_and_subgroup_implies_final := by
  intro h_intro_52 h_intro_var_28 F ι _ _ _ _ n M Φ G w o hG hinj det_bound_divisibility hint hbound
  obtain ⟨τ, hτ, -, h_set_eq_singleton⟩ := h_intro_52 F ι n M Φ w hinj det_bound_divisibility hint
  have h_third := h_intro_var_28 F n ((Φ w * M).submatrix τ id) w G (hG.trans h_set_eq_singleton) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := h_third

end bounded_height_framework_2.witt_vector_valuation_filtration
