import Proofs.gauge_data_framework
import Proofs.homogeneous_ideal_transfer_3
set_option autoImplicit false

namespace ideal_saturation_main_theorems.C
open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.B

theorem theorem_composition_implication : structure_gauge_data → global_computable_selection_property.height_spectrum_approximation_condition := by
  intro o N n d a b K _ _ S I a0 index_three M g
  refine ⟨((o.f_is_additive N n K I).1 d a b M).1, M.cut, fun R _ _ x f => ?_, fun v m => (g v m).imp fun _ q => ((o.f_is_additive N n _ _).1 d a b q).1⟩
  obtain ⟨J, _, G, h, rfl⟩ := finite_value_set_bound.homogeneous_ideal_generation M.cut
  obtain ⟨⟨l, coordinate_cell⟩, R₀, _, _, x₀, h_flat_case, gt⟩ := finite_value_set_bound.scaled_y0 o.toauxiliary_data_spectral_sl2_analytic o.existence_of_frame_main o.bounded_degree_growth a0 index_three h M
  have image_preserves_family : specializes_from_closed_point G x := ⟨⟨fun z => coordinate_cell ((f.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans (congrFun z l))), f.1⟩, f.2⟩
  obtain ⟨e⟩ := (o.valuation_divisibility_axioms N d K R₀ J G x₀ h h_flat_case).2.2.1 R x image_preserves_family
  exact finite_value_set_bound.sqrt_eight_lambda_eta o.sub e gt (o.valuation_divisibility_axioms N d K R J G x h image_preserves_family).2.1
end ideal_saturation_main_theorems.C
