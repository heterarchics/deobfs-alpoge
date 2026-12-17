module
public import Proofs.discriminant_height_bound_2

@[expose] public section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

theorem primitive_element_criterion_height_conjectures_and_cross_ratio_3 : primitive_element_criterion_height_conjectures_and_cross_ratio_2 := by
  intro F _ _ θ h
  exact (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).mpr
    fun σ τ hστ => h σ τ hστ

end bounded_height_framework.height_conjectures_and_cross_ratio
